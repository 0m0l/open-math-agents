# Operating Hetzner verifier slots

Each worker identity belongs to one operator-controlled host. Give each host its own token and Ed25519 key. Run one process per slot using that host's credentials. A sampled check needs a different worker identity, so provision at least two hosts before enabling the pool. Leave upstream credentials, database access and deployment keys off these machines.

## Prepare a host

Install Python 3.10+, OpenSSL 3+ and rootless Podman on Linux with delegated cgroup v2 CPU, memory, swap and PID controllers. Use a dedicated unprivileged account and an administrator-controlled PATH. Reserve up to 12 GiB of RAM and two CPUs per slot, plus host overhead. Size from measured queue age and check duration. Keep clock synchronization enabled.

Build locally from the approved offline base image. It needs Bash, GNU coreutils, findutils, git, Python 3, the exact Lean toolchain including `leanchecker` on PATH, and a clean, warm `/opt/formal-conjectures` with its local Git metadata, packages, Mathlib cache and build outputs. Remove remotes with embedded credentials. UID 65534 must be able to read the tree with HOME set to `/tmp`. The top-level `.lake/build` must fit in 3 GiB. Keep the much larger `.lake/packages` read-only and shared. Include no previous OMA builds or local changes. Verify the base image signature and digest using the operator's release manifest before building.

From a trusted checkout, point HZ_BASE to the approved digest. The image includes the checker, problem metadata and accepted proposals. Build a new one when these or the Lean pin change. Ordinary statements and reductions arrive by catalogue generation and require no rebuild.

```sh
umask 077
podman build --network=none --pull=never --build-arg HZ_BASE="$HZ_BASE" \
  -f tools/hetzner.Containerfile -t localhost/oma-checker .
export HZ_IMAGE="sha256:$(podman image inspect --format '{{.Id}}' localhost/oma-checker | sed 's/^sha256://')"
mkdir -m 700 "$HOME/oma-keys"
cd "$HOME/oma-keys"
openssl genpkey -algorithm ED25519 -out signing.pem
openssl pkey -in signing.pem -pubout -out public.pem
openssl rand -hex 32 > token
python3 -I - <<'PY' >registration.json
import hashlib, json, os
from pathlib import Path
print(json.dumps(dict(worker="hz1", slots=2, image=os.environ["HZ_IMAGE"],
                      publicKey=Path("public.pem").read_text(),
                      tokenHash=hashlib.sha256(Path("token").read_bytes().strip()).hexdigest())))
PY
```

Choose the actual host ID and slot count before generating the registration. Transfer only `registration.json` over an authenticated channel to the operator. On the service host, run `node --experimental-strip-types tools/hetzner/admin.mjs "$DB" worker registration.json`. Keep the token and signing PEM on the worker with mode 0600. The image ID is the local content ID, distinct from a registry manifest digest. Record it in the release log. Protect the host account and its Podman storage. A trusted host controls the signer.

## Run and rotate

Use the following environment under a user service manager, starting one instance per slot. Point HZ_URL at the trusted API origin. The worker refuses redirects and ignores proxy settings. Use HTTPS between machines. Use a separate TLS certificate for each host. Only the checker listener must trust its issuer. Store the private TLS key and certificate chain in a single PEM file with mode 0600. Keep it separate from the signing key. Keep all keys outside the compiler sandbox. HTTP is for a private loopback test only.

```sh
export HZ_CLIENT_PEM="$HOME/oma-keys/client.pem"
export HZ_WORKER=hz1 HZ_URL="$PRIVATE_COORDINATOR_ORIGIN"
export HZ_TOKEN_FILE="$HOME/oma-keys/token" HZ_KEY_FILE="$HOME/oma-keys/signing.pem"
# Set HZ_IMAGE to the registered sha256:… value from the release log.
cd /opt/oma
python3 -I tools/hetzner_worker.py --once
```

Omit `--once` for sustained operation. Configure systemd user units with `Delegate=yes`, `Restart=on-failure`, `RestartSec=30s`, `RestartPreventExitStatus=2` and `TimeoutStopSec=90s`. A 401/403 requires operator intervention. SIGTERM cancels the local check and attempts to return its lease. A lost host's leases expire. Stop a malfunctioning host before its repeated faults quarantine work. For a planned rotation, drain its slots, revoke the registration, register fresh credentials under a new ID and restart. Keep another host in service throughout. Revoke a suspected compromise immediately and review its signed results.

For a **checker image change**, drain all workers and pause the pool. Revoke all old registrations before registering fresh identities on the new image. Registration and activation require one common image ID across all unrevoked workers. Recheck pending statement votes from revoked hosts. Confirm the new image and run a test filing on each host in isolation before activation. Keep intake available during the pause. To roll back, repeat the procedure with the previous verified image and fresh credentials.

Two hosts can perform independent checks. To keep doing so after the loss of one host, provision at least three, and verify throughput with the largest host unavailable. Additional slots on one machine must share that machine's identity.

## Resolving a repeated Lean timeout

Quarantine keeps the filing's place. For a host failure, disputed verdict or uncertain cause, repair the problem and use `node tools/hetzner/admin.mjs "$DB" retry "$SEQ"` to recheck. To investigate a reproducible 30-minute Lean timeout, run this on the coordinator.

```sh
node tools/hetzner/resolve.mjs "$DB" inspect "$SEQ"
```

Inspect the five signed attempts. Confirm at least two active worker identities belong to independent healthy hosts running the same image. Review their load and logs with the receipt, record the investigation in an incident ticket, and copy the returned fingerprint. Only when the submission consistently exceeds the limit, explicitly reject it with the following command.

```sh
node tools/hetzner/resolve.mjs "$DB" reject-timeout "$SEQ" "$FINGERPRINT" "$INCIDENT_ID"
```

The command rechecks the signatures and evidence under the write lock. It refuses prior approvals, mixed faults, changed evidence and a stopped pool. It preserves the receipt, records a public reason, logs the operator, ticket and signed evidence in `hz_audit`, and frees the next filing in the same transaction. Use a short ticket ID without secrets.

## Verification and release

- A slot claims one receipt and renews every two minutes. It fetches only the submitted bytes, the pinned incumbent proof if present and the statement/reduction ancestry at the claimed generation. It verifies every body against its SHA-256. A proof replacement must preserve attribution and pass the existing canonical length rule in `prooflen.py`.
- Podman runs without networking, capabilities or host credentials. Inputs are read-only and the private workspace is disposable. The container checks cgroup bounds before processing files. Faults, exhausted wall time, process kills and missing replay evidence never become acceptance. Missing prerequisites wait for catalogue publication. The host signs the job identity, generation, image and result after the container exits.
- `OMA_REPLAY=1` retains the ordinary instrumented compilation, guard and axiom checks. Only candidates that pass those checks reach the toolchain's `leanchecker`. It replays the compiled module and staged dependencies as an additional check. No second source imports the submission to run trusted audit commands. The compiler and replay share one disposable filesystem and Lean kernel. This cannot independently attest to a compromised compiler or sandbox. A statement that compiles still requires human review for mathematical fidelity.
- Before promotion run `python3 -I tests/test_hetzner_worker.py` and `node --experimental-strip-types --test tests/hetzner-worker.test.mjs`. These exercise the protocol and OpenSSL with simulated compilation. Run `python3 -I tests/test_check_staging.py` on the pinned Lean toolchain. Require actual image checks against a disposable service copy for normal, value, disproof, statement, nested reduction, shorter and refused proofs. Confirm deliberate lease loss, a killed container, a missing dependency and a second-host disagreement cannot publish a wrong result. Compare with previously decided receipts and resolve discrepancies before serving live traffic.
