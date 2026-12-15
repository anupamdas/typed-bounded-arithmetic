#!/usr/bin/env bash
set -euo pipefail

ROOT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
WEB_DIR="$ROOT_DIR/web"
WASM_CRATE="$WEB_DIR/wasm"
DIST_DIR="$WEB_DIR/dist"

export RUSTFLAGS="${RUSTFLAGS:-} -D warnings -C link-arg=-zstack-size=67108864"

cargo build \
  --manifest-path "$WASM_CRATE/Cargo.toml" \
  --target wasm32-unknown-unknown \
  --release

rm -rf "$DIST_DIR"
mkdir -p "$DIST_DIR"

cp "$WEB_DIR/static/index.html" "$DIST_DIR/"
cp "$WEB_DIR/static/styles.css" "$DIST_DIR/"
cp "$WEB_DIR/static/app.js" "$DIST_DIR/"
cp "$WEB_DIR/static/layout.js" "$DIST_DIR/"
cp "$WEB_DIR/static/worker.js" "$DIST_DIR/"
cp "$WASM_CRATE/target/wasm32-unknown-unknown/release/polly_wasm.wasm" "$DIST_DIR/polly_wasm.wasm"
touch "$DIST_DIR/.nojekyll"

python3 "$WEB_DIR/gen_corpus.py"
echo "Built static browser studio in $DIST_DIR"
ls -lh "$DIST_DIR"
