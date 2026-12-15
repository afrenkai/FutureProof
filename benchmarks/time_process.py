import json
import resource
import subprocess
import sys
import time


def measure_command(command: list[str]) -> int:
    started = time.perf_counter()
    completed = subprocess.run(command, check=False)
    elapsed = time.perf_counter() - started
    usage = resource.getrusage(resource.RUSAGE_CHILDREN)
    measurement = {
        "wallSeconds": elapsed,
        "userSeconds": usage.ru_utime,
        "systemSeconds": usage.ru_stime,
        "peakRssKiB": usage.ru_maxrss,
        "exitCode": completed.returncode,
    }
    print("FUTUREPROOF_MEASUREMENT " + json.dumps(measurement), file=sys.stderr)
    return completed.returncode


def main() -> int:
    command = sys.argv[1:]
    if not command:
        raise ValueError("supply the command to measure")
    return measure_command(command)


if __name__ == "__main__":
    raise SystemExit(main())
