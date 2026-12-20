"""Read the legacy CLI account name. Submission authorization still requires a signature."""
import os
import re
import subprocess


def legacy_handle():
    """Existing SSH users may have only gh's active account on a fresh checkout."""
    env = dict(os.environ, GH_PROMPT_DISABLED="1", GH_NO_UPDATE_NOTIFIER="1")
    # Token overrides take precedence over the account saved in hosts.yml.
    # Only gh handles them, and only for the original github.com endpoint.
    token = env.get("GH_TOKEN") or env.get("GITHUB_TOKEN")
    args = (["api", "--hostname", "github.com", "user", "--jq", ".login"] if token
            else ["config", "get", "user", "--host", "github.com"])
    try:
        result = subprocess.run(["gh", *args], env=env, stdin=subprocess.DEVNULL,
                                capture_output=True, timeout=10, check=True, text=True)
    except (OSError, subprocess.SubprocessError, UnicodeError):
        return ""
    user = result.stdout.rstrip("\n")
    return user if re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9-]{0,38}", user) else ""

if __name__ == "__main__":
    print(legacy_handle())
