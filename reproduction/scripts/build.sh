#!/usr/bin/env bash
set -eu -o pipefail
umask 077
cd "$(dirname "$0")/.."
mkdir -p .tmp output/pdf
export TMPDIR="$PWD/.tmp" TEXMFVAR="$PWD/.tmp/texmf-var" TEXMFCONFIG="$PWD/.tmp/texmf-config"
export TZ=UTC LC_ALL=C SOURCE_DATE_EPOCH=1798545600 FORCE_SOURCE_DATE=1
run="$(mktemp -d "$TMPDIR/build.XXXXXXXX")"
echo "LaTeX work directory: $run"
for pass in 1 2 3 4 5; do
    previous="$(sha256sum "$run"/main.aux "$run"/main.out 2>/dev/null || :)"
    pdflatex -no-shell-escape -interaction=nonstopmode -file-line-error -halt-on-error -recorder \
        -output-directory="$run" main.tex >"$run/pass-$pass.txt" || {
           tail -n 45 "$run/pass-$pass.txt"
           exit 1
        }
    current="$(sha256sum "$run"/main.aux "$run"/main.out 2>/dev/null || :)"
    if [[ "$previous" = "$current" ]]; then break; fi
done
test "$previous" = "$current" || { echo "Unstable references"; exit 1; }
if [[ "${1:-}" != "--draft" ]] && grep -E -A 2 '(^| )(Warning:|Overfull|undefined references|multiply defined)' "$run/main.log"; then
    echo "Resolve build diagnostics first"
    exit 1
fi
cp "$run/main.pdf" output/pdf/robust-wave-observability.pdf
cp "$run/main.log" .tmp/latest.log
cp "$run/main.aux" .tmp/latest.aux
cp "$run/main.fls" .tmp/latest.fls
grep -E -A 2 'Overfull|Underfull|Output written' "$run/main.log" || :
echo "Completed $pass passes."

