using Plumb
using Test
import JSON

function cli(args...; status=0)
    binary = get(ENV, "PLUMB_BIN", "plumb")
    cmd = Cmd(String[binary, "--offline", "--json", args...])
    output, errors = IOBuffer(), IOBuffer()
    proc = run(pipeline(ignorestatus(cmd); stdout=output, stderr=errors))
    @test proc.exitcode == status
    text = String(take!(output))
    isempty(text) ? strip(String(take!(errors))) : JSON.parse(text; duplicate_keys=:error)
end

function failure(f)
    try
        f()
    catch err
        err isa PlumbError || rethrow()
        return err
    end
    error("Expected a PlumbError")
end

@testset "Malformed replies" begin
    for line in (
        """{"id":2,"exit_code":0,"result":{}}""",
        """{"id":true,"exit_code":0,"result":{}}""",
        """{"id":1,"exit_code":false,"result":{}}""",
        """{"id":1,"exit_code":0}""",
        """{"id":1,"exit_code":0,"result":{"x":1,"x":2}}""",
        """{"id":1,"exit_code":0,"result":{"x":NaN}}""",
        """{"id":1,"error":{}}""",
        """{"id":1,"exit_code":0,"result":{}} {}""",
    )
        @test_throws PlumbError Plumb.response(line, 1, "check")
    end
end

function notebook()
    study = mkdir(raw"--trial $(touch INJECTED) Ω")
    path = joinpath(study, "timing.plumb")
    cp(pkgdir(Plumb, "examples", "timing.plumb"), path)

    @testset "Arrival, simultaneous control and missing bridge" begin
        @test experiments(path) == cli("experiments", "--", path)
        serve() do session
            for (name, status) in (("delayed", "consistent"), ("simultaneous", "contradicted"),
                                   ("missing_path", "incomplete"))
                report = audit(session, path; case=name)
                @test report == cli("audit", "--case", name, "--", path)
                @test report.audit_summary.status == status
                if name == "missing_path"
                    @test only(values(report.findings)).disposition.reason == "missing_bridge"
                end
            end
            for method in ("goals", "axioms")
                @test request(session, method; target=path, case="missing_path") ==
                      cli(method, "--case", "missing_path", "--", path)
            end
            @test isnothing(request(session, "invalidate"))
        end
        scope = "std.gravity.gw_propagation"
        @test audit(path; theory="timing", scope) ==
              cli("audit", "--theory", "timing", "--scope", scope, "--", path)
        @test !isfile("INJECTED")
    end

    @testset "Data check, evidence and edited module" begin
        cli("init", "--template", "data", "readings")
        input = joinpath("readings", "main.plumb")
        report = check(input)
        @test report == cli("check", input)
        @test report.expectations.lengths_agree
        serve() do session
            out = "my evidence"
            receipt = check(session, input; out)
            @test receipt == cli("show", joinpath(out, "receipt.json"))
            @test isfile(joinpath(out, "report.md"))
            child = check(session, input; parent=joinpath(out, "receipt.json"))
            @test child.envelope.predecessor_attempt_id == receipt.envelope.attempt_id
            write(input, "claim broken: 1 m == 1 s\n  by exact_rational\n")
            err = failure(() -> check(session, input; out="invalid"))
            @test err.exit_code == 2
            @test err.result == cli("check", input; status=2)
            @test err.result == JSON.parsefile(joinpath("invalid", "diagnostics.json"))
            @test startswith(first(err.diagnostics).code, "P")
        end
    end

    @testset "Command and protocol errors leave the checker usable" begin
        serve() do session
            @test_throws ArgumentError audit(session, "other.plumb"; target=path, case="delayed")
            @test_throws ArgumentError check(session, "other.plumb"; target=path)
            @test_throws ArgumentError request(session, "show"; target=JSON.JSONText("42\n"))
            denied = failure(() -> audit(session, path; case="simultaneous", deny=["conflict"]))
            @test denied.exit_code == 1
            @test denied.result == cli("audit", "--deny", "conflict", "--case", "simultaneous",
                                       "--", path; status=1)
            for opts in ((; scope="other"), (; scopes="typo"))
                invalid = failure(() -> audit(session, path; case="delayed", opts...))
                @test invalid.code == "invalid_params"
                @test isnothing(invalid.exit_code)
            end
            io = failure(() -> audit(session, path; case="delayed", out=joinpath(path, "impossible")))
            @test io.exit_code == 3
            @test isnothing(io.result)
            unknown = failure(() -> request(session, "unknown_method"))
            @test unknown.code == "invalid_request"
            @test audit(session, path; case="simultaneous") == denied.result
        end
    end

    @testset "Locked validation and offline data" begin
        cli("lock", "--", study)
        @test validate(study) == cli("validate", "--", study)
        write(path, "import std.cosmology.lss.desi_dr2_bao\n")
        stale = failure(() -> validate(study))
        @test stale.exit_code == 2
        @test stale.message == cli("validate", "--", study; status=2)
        missing = failure(() -> check(path))
        @test occursin("offline", missing.message)
        @test occursin("plumb data fetch", missing.message)
    end
end

mktempdir() do root
    withenv("PLUMB_DATA_NO_LOCAL" => "1", "PLUMB_DATA_MIRROR" => "file://" * root,
            "PLUMB_CACHE_DIR" => joinpath(root, "empty-cache")) do
        cd(notebook, root)
    end
end
