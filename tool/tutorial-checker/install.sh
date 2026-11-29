#!/bin/sh
# Run as root on the Atlas worker with the published checkout as the argument.
set -eu
repo=$(cd "$1" && pwd)
dest=/opt/atlas-tutorial-checker
install -d -m 0755 "$dest"
install -m 0644 "$repo/tool/tutorial-checker/server.py" "$repo/tool/tutorial-checker/compiler.py" "$dest/"
python3 - "$repo" "$dest/paths.json" <<'PY'
import json, pathlib, subprocess, sys
root, target = sys.argv[1:]
manifest = pathlib.Path(root, "tutorial-source-paths.json")
if manifest.exists():
    paths = json.loads(manifest.read_text())
else:
    files = subprocess.check_output(["git","-C",root,"ls-files","-z","--","*.v","*.lean","*.agda"])
    paths = files.decode().split("\0")[:-1]
pathlib.Path(target).write_text(json.dumps(paths))
PY
context=$(mktemp -d)
trap 'rm -rf "$context"' EXIT
mkdir -p "$context/research/three-assistants" "$context/research/greek-double-ke"
cp -R "$repo/lean" "$context/lean"
rm -rf "$context/lean/.lake"
cp "$repo/research/three-assistants/FirstInference.agda" "$context/research/three-assistants/"
cp "$repo/research/greek-double-ke/DoubleAdditive.agda" "$context/research/greek-double-ke/"
version=$(sed -n 's/.*:v//p' "$repo/lean/lean-toolchain")
docker build --build-arg LEAN_VERSION="$version" -f "$repo/tool/tutorial-checker/Dockerfile" -t atlas-tutorial-checker:20261129 "$context"
# The HTTP service owns only these two Unix sockets. Each connection runs one
# fixed compiler image. Visitors control the input document, never Docker options.
id atlas-proof-http >/dev/null 2>&1 || useradd --system --no-create-home --shell /usr/sbin/nologin atlas-proof-http
for mode in rocq tutorials; do
  case "$mode" in
    rocq) image=atlas-checker:simasia-3f84b22 ;;
    tutorials) image=atlas-tutorial-checker:20261129 ;;
  esac
  cat > "/etc/systemd/system/atlas-private-$mode.socket" <<UNIT
[Unit]
Description=Private $mode compiler input
[Socket]
ListenStream=/run/atlas-private-$mode.sock
SocketUser=atlas-proof-http
SocketMode=0600
Accept=yes
MaxConnections=2
[Install]
WantedBy=sockets.target
UNIT
  cat > "/etc/systemd/system/atlas-private-$mode@.service" <<UNIT
[Unit]
Description=One temporary Atlas $mode compiler
Requires=docker.service
After=docker.service
[Service]
StandardInput=socket
StandardOutput=socket
StandardError=journal
RuntimeMaxSec=45
ExecStart=/usr/bin/docker run --rm -i --name atlas-one-$mode-%i --network none --cap-drop ALL --security-opt no-new-privileges --read-only --mount type=bind,source=$dest,target=/opt/draft,readonly --tmpfs /tmp:rw,nodev,nosuid,noexec,size=160m --pids-limit 64 --memory 850m --memory-swap 850m --cpus 1 --log-driver none -e ATLAS_TUTORIAL_MODE=$mode $image python3 -B /opt/draft/compiler.py
ExecStopPost=-/usr/bin/docker rm -f atlas-one-$mode-%i
UNIT
done
cat > /etc/systemd/system/atlas-tutorial-checker.service <<'UNIT'
[Unit]
Description=Private proof editor HTTP endpoint
After=atlas-private-tutorials.socket atlas-private-rocq.socket
Requires=atlas-private-tutorials.socket atlas-private-rocq.socket
[Service]
User=atlas-proof-http
ExecStart=/usr/bin/python3 -B /opt/atlas-tutorial-checker/server.py
ProtectSystem=strict
ProtectHome=true
NoNewPrivileges=true
PrivateTmp=true
CapabilityBoundingSet=
RestrictAddressFamilies=AF_INET AF_UNIX
Restart=on-failure
[Install]
WantedBy=multi-user.target
UNIT
systemctl daemon-reload
systemctl enable --now atlas-private-rocq.socket atlas-private-tutorials.socket atlas-tutorial-checker
python3 - <<'PY'
from pathlib import Path
p=Path('/etc/caddy/Caddyfile')
s=p.read_text()
catch='reverse_proxy 127.0.0.1:8477'
rule='reverse_proxy /tutorial/check 127.0.0.1:8478'
if rule not in s:
    if s.count(catch)!=1:
        raise SystemExit('Cannot locate the Rocq reverse proxy')
    p.with_name('Caddyfile.tutorial-backup').write_text(s)
    p.write_text(s.replace(catch,rule+'\n    '+catch))
PY
caddy validate --config /etc/caddy/Caddyfile
systemctl reload caddy
