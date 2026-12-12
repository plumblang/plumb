module Plumb

import JSON

export PlumbError, check, audit, experiments, validate, serve, request

"""Command failure (`exit_code`), server error (`code`), or invalid response."""
struct PlumbError <: Exception
    message::String
    exit_code::Union{Nothing,Int}
    code::Union{Nothing,String}
    result::Any
    diagnostics::Vector
end

function PlumbError(message; exit_code=nothing, code=nothing, result=nothing)
    diagnostics = result isa AbstractDict ? get(result, "diagnostics", Any[]) : Any[]
    PlumbError(message, exit_code, code, result, diagnostics)
end

Base.showerror(io::IO, err::PlumbError) = print(io, err.message)

function decode(data)
    isvalid(data) || throw(PlumbError("Invalid UTF-8 from Plumb"))
    try
        JSON.parse(data; duplicate_keys=:error)
    catch err
        err isa Union{ArgumentError,JSON.DuplicateKeyError} || rethrow()
        throw(PlumbError("Invalid JSON from Plumb: $(sprint(showerror, err))"))
    end
end

function checked(exit_code, result, message="")
    if exit_code != 0
        if result isa AbstractDict
            message = get(result, "message", message)
        end
        if isempty(message)
            message = exit_code == 1 ? "Plumb matched a denied status" : "Plumb exited with code $exit_code"
        end
        throw(PlumbError(message; exit_code, result))
    end
    result isa Union{AbstractDict,Vector} || throw(PlumbError("Missing or invalid Plumb result"))
    result
end

command(args...) = Cmd(String[get(ENV, "PLUMB_BIN", "plumb"), "--offline", args...])
exit_status(proc) = proc.termsignal == 0 ? proc.exitcode : -proc.termsignal

function cli(args...)
    output, errors = IOBuffer(), IOBuffer()
    cmd = command("--json", args...)
    proc = run(pipeline(ignorestatus(cmd); stdout=output, stderr=errors))
    text = String(take!(output))
    checked(exit_status(proc), isempty(text) ? nothing : decode(text), strip(String(take!(errors))))
end

"""Validate a locked directory, returning the CLI's list of summaries."""
function validate(path::AbstractString="."; no_cache::Bool=false)
    flags = no_cache ? ("--no-cache",) : ()
    cli("validate", flags..., "--", path)
end

"""List named audits without evaluating them."""
experiments(target::AbstractString) = cli("experiments", "--", target)

mutable struct Session
    process::Base.Process
    id::Int
    lock::ReentrantLock
end

"""Keep a checker warm for the duration of a `serve() do session ... end` block."""
function serve(f::Function)
    proc, result = open(ignorestatus(command("serve")), "r+") do process
        process, f(Session(process, 0, ReentrantLock()))
    end
    success(proc) || throw(PlumbError("plumb serve failed"; exit_code=exit_status(proc)))
    result
end

function response(line, request_id, method)
    answer = decode(line)
    answer isa AbstractDict && get(answer, "id", nothing) === request_id ||
        throw(PlumbError("Mismatched reply from plumb serve"))
    if haskey(answer, "error")
        err = answer["error"]
        err isa AbstractDict && all(k -> get(err, k, nothing) isa String, ("code", "message")) ||
            throw(PlumbError("Invalid error from plumb serve"))
        throw(PlumbError(err["message"]; code=err["code"]))
    end
    status = get(answer, "exit_code", nothing)
    status isa Int || throw(PlumbError("Missing or invalid exit code from plumb serve"))
    method == "invalidate" && status == 0 && return nothing
    checked(status, get(answer, "result", nothing), get(answer, "message", ""))
end

"""Send a serve method and its keyword parameters. Plumb validates the options."""
function request(session::Session, method::AbstractString; params...)
    lock(session.lock) do
        session.id += 1
        line = JSON.json((; id=session.id, method, params=(; params...)))
        # JSONText can emit raw line breaks. Each request must occupy one line.
        occursin('\n', line) && throw(ArgumentError("A request must fit on one JSON line"))
        proc = session.process
        reply = try
            write(proc, line * "\n")
            readline(proc; keep=true)
        catch err
            err isa Base.IOError || rethrow()
            ""
        end
        if !endswith(reply, '\n')
            close(proc.in)
            status = success(proc) ? nothing : exit_status(proc)
            throw(PlumbError("Incomplete reply from plumb serve"; exit_code=status))
        end
        response(reply, session.id, method)
    end
end

function for_target(session, method, target, options)
    haskey(options, :target) && throw(ArgumentError("target was already supplied positionally"))
    request(session, method; target, options...)
end

"""Check a module. Pass `out=directory` to write evidence and return a receipt."""
check(session::Session, target::AbstractString; options...) =
    for_target(session, "check", target, options)
check(target::AbstractString; options...) = serve(s -> check(s, target; options...))

"""Run `audit(path; case=name)` or `audit(path; theory, scope)`. Plumb owns the defaults."""
audit(session::Session, target::AbstractString; options...) =
    for_target(session, "audit", target, options)
audit(target::AbstractString; options...) = serve(s -> audit(s, target; options...))

end
