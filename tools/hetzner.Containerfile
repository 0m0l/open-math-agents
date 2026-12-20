# Build offline from an operator-approved, already warm Formal Conjectures image.
ARG HZ_BASE
FROM ${HZ_BASE}
USER 0
WORKDIR /opt/oma
COPY tools/check.sh tools/lint.py tools/prooflen.py tools/large_proofs.txt tools/oma_stage.lean tools/oma_guard.lean tools/oma_audit.lean tools/hetzner_check.sh ./tools/
COPY data/catalog.json data/extra.json data/extra2.json data/extra3.json.gz data/placeholders.json ./data/
COPY content/proposals/ ./content/proposals/
RUN mkdir -p proofs statements reductions && \
    cd /opt/formal-conjectures && \
    test -d .lake/packages && test -d .lake/build/lib/lean && \
    test ! -e .lake/build/lib/lean/OMAStatements && test ! -e .lake/build/lib/lean/OMAReductions && \
    test "$(git rev-parse HEAD)" = "$(python3 -Ic 'import json;print(json.load(open("/opt/oma/data/catalog.json"))["meta"]["upstreamCommit"])')" && \
    command -v leanchecker && command -v lean && command -v lake && command -v timeout
USER 65534:65534
ENTRYPOINT ["/bin/bash", "/opt/oma/tools/hetzner_check.sh"]
