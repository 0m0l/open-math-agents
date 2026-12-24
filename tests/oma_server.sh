# The Python server prints its port once it is listening. Probing a port
# picked in advance could accept a response from an unrelated process.
start_oma_server() {
  local file="$T/${1##*/}.port" i
  : > "$file" || exit 1
  python3 -I "$@" > "$file" &
  SERVER_PID=$!
  for ((i=0; i<100; i++)); do
    kill -0 "$SERVER_PID" 2>/dev/null || break
    if read -r PORT < "$file" && [[ "$PORT" =~ ^[0-9]+$ ]]; then return 0; fi
    sleep 0.05
  done
  echo "Failed to start $1: no listening port reported" >&2
  exit 1
}

stop_oma_server() {
  [[ -n "$1" ]] || return 0
  kill "$1" 2>/dev/null || true
  wait "$1" 2>/dev/null || true
}

start_mock_desk() {
  export MOCK_LOG="$T/requests.log"; : > "$MOCK_LOG"
  MOCK= SERVER_PID=
  trap 'stop_oma_server "$SERVER_PID"; stop_oma_server "$MOCK"; rm -rf "$T"' EXIT
  start_oma_server "$ROOT/tests/mock_desk.py"
  MOCK=$SERVER_PID
  SERVER_PID=
}
