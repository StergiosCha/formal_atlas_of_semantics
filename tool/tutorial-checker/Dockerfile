FROM ubuntu:24.04
RUN apt-get update && apt-get install -y --no-install-recommends ca-certificates curl xz-utils zstd libgmp10 libffi8 && rm -rf /var/lib/apt/lists/*
ARG LEAN_VERSION
RUN set -eu; curl -fLsS --retry 3 "https://github.com/leanprover/lean4/releases/download/v${LEAN_VERSION}/lean-${LEAN_VERSION}-linux.tar.zst" -o /tmp/lean.zst; mkdir -p /opt/lean; tar --zstd -xf /tmp/lean.zst -C /opt/lean --strip-components=1; rm /tmp/lean.zst
RUN set -eu; curl -fLsS --retry 3 https://github.com/agda/agda/releases/download/v2.9.0/Agda-v2.9.0-linux.tar.xz -o /tmp/agda.tar.xz; echo "a9f9b19dc911b363e97f7f7938ae642d02e814f71d2e1eec5428825f1aede786  /tmp/agda.tar.xz" | sha256sum -c -; tar -xJf /tmp/agda.tar.xz -C /usr/local/bin agda; rm /tmp/agda.tar.xz
ENV PATH="/opt/lean/bin:${PATH}" LEAN_PATH=/atlas
RUN apt-get update && apt-get install -y --no-install-recommends python3 && rm -rf /var/lib/apt/lists/*
WORKDIR /atlas
COPY lean/ .
RUN mkdir -p /tmp/atlas-agda && agda --version && lake build && lake env lean Audit.lean && cp -r .lake/build/lib/lean/. /atlas/
COPY research/three-assistants/FirstInference.agda research/greek-double-ke/DoubleAdditive.agda /opt/examples/
RUN agda --safe --no-libraries -i /opt/examples /opt/examples/FirstInference.agda && agda --safe --no-libraries -i /opt/examples /opt/examples/DoubleAdditive.agda
WORKDIR /work
USER 65534:65534
