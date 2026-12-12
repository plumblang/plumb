"""Use the installed Plumb referee offline, returning its JSON unchanged."""

import json
import os
import subprocess
from collections.abc import Iterator
from contextlib import contextmanager, suppress
from threading import Lock
from typing import Any

__all__ = [
    "PlumbError",
    "Session",
    "audit",
    "check",
    "experiments",
    "serve",
    "validate",
]
_Path = str | os.PathLike[str]


class PlumbError(Exception):
    """Command failure (exit_code), server error (code), or invalid response."""

    def __init__(self, message, *, exit_code=None, code=None, result=None):
        super().__init__(message)
        self.exit_code = exit_code
        self.code = code
        self.result = result
        self.diagnostics = (
            result.get("diagnostics", []) if isinstance(result, dict) else []
        )


def _object(pairs):
    obj = dict(pairs)
    if len(obj) != len(pairs):
        raise PlumbError("Duplicate key in Plumb JSON")
    return obj


def _invalid_constant(value):
    raise PlumbError(f"Invalid number in Plumb JSON: {value}")


def _parse(data):
    try:
        return json.loads(
            data.decode("utf-8"),
            object_pairs_hook=_object,
            parse_constant=_invalid_constant,
        )
    except ValueError as exc:
        raise PlumbError(f"Invalid JSON from Plumb: {exc}") from exc


def _reply(line, request_id, method):
    answer = _parse(line)
    if (
        not isinstance(answer, dict)
        or type(answer.get("id")) is not int
        or answer["id"] != request_id
    ):
        raise PlumbError("Mismatched reply from plumb serve")
    if "error" in answer:
        error = answer["error"]
        if not isinstance(error, dict) or not all(
            isinstance(error.get(k), str) for k in ("code", "message")
        ):
            raise PlumbError("Invalid error from plumb serve")
        raise PlumbError(error["message"], code=error["code"])
    status = answer.get("exit_code")
    if type(status) is not int:
        raise PlumbError("Missing or invalid exit code from plumb serve")
    if method == "invalidate" and status == 0:
        return None
    return _result(status, answer.get("result"), answer.get("message"))


def _result(exit_code, result, message=None):
    if exit_code:
        if isinstance(result, dict):
            message = result.get("message", message)
        if exit_code == 1:
            message = message or "Plumb matched a denied status"
        raise PlumbError(
            message or f"Plumb exited with code {exit_code}",
            exit_code=exit_code,
            result=result,
        )
    if not isinstance(result, (dict, list)):
        raise PlumbError("Missing or invalid Plumb result")
    return result


def _command(*args):
    return [os.environ.get("PLUMB_BIN", "plumb"), "--offline", *args]


def _cli(*args):
    process = subprocess.run(_command("--json", *args), capture_output=True)
    result = _parse(process.stdout) if process.stdout else None
    return _result(
        process.returncode, result, process.stderr.decode("utf-8", "replace").strip()
    )


def validate(path: _Path = ".", *, no_cache: bool = False) -> list[dict]:
    """Validate a locked directory, returning the CLI's list of summaries."""
    if not isinstance(no_cache, bool):
        raise TypeError("no_cache must be a boolean")
    flags = ["--no-cache"] if no_cache else []
    return _cli("validate", *flags, "--", path)


def experiments(target: _Path) -> list[dict]:
    """List named audits without evaluating them."""
    return _cli("experiments", "--", target)


class Session:
    """A serial connection to one checker. Open with `with plumb.serve() as session:`."""

    def __init__(self, process):
        self._process = process
        self._lock = Lock()
        self._id = 0

    def request(self, method: str, /, **params) -> Any:
        """Send a serve method and its keyword parameters. Plumb validates the options."""
        with self._lock:
            self._id += 1
            packet = {"id": self._id, "method": method, "params": params}
            line = json.dumps(packet, default=os.fspath, allow_nan=False).encode(
                "utf-8"
            )
            proc = self._process
            try:
                proc.stdin.write(line + b"\n")
                proc.stdin.flush()
                reply = proc.stdout.readline()
            except (BrokenPipeError, ConnectionResetError):
                reply = b""
            if not reply.endswith(b"\n"):
                with suppress(BrokenPipeError):
                    proc.stdin.close()
                raise PlumbError(
                    "Incomplete reply from plumb serve", exit_code=proc.wait() or None
                )
            return _reply(reply, self._id, method)

    def check(self, target: _Path, **options) -> dict:
        """Check a module. Pass out=directory to write evidence and return a receipt."""
        return self.request("check", target=target, **options)

    def audit(self, target: _Path, **options) -> dict:
        """Audit a named case or a theory against a scope."""
        return self.request("audit", target=target, **options)


@contextmanager
def serve() -> Iterator[Session]:
    """Keep a Plumb checker warm across requests in the current directory."""
    with subprocess.Popen(
        _command("serve"), stdin=subprocess.PIPE, stdout=subprocess.PIPE
    ) as process:
        yield Session(process)
    if process.returncode:
        raise PlumbError("plumb serve failed", exit_code=process.returncode)


def check(target: _Path, **options) -> dict:
    """Check a module, returning the report or, with out= or parent=, the receipt."""
    with serve() as session:
        return session.check(target, **options)


def audit(
    target: _Path,
    *,
    case: str | None = None,
    theory: str | None = None,
    scope: str | None = None,
    **options,
) -> dict:
    """Run a named case, or select a theory and scope. Plumb owns the defaults."""
    with serve() as session:
        return session.audit(target, case=case, theory=theory, scope=scope, **options)
