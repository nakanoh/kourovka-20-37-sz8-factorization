#!/usr/bin/env bash
# For a reviewed local checkout on Linux when nested private network
# namespaces are unavailable. Restrict the exposed filesystem to inputs
# and toolchain, with a private temporary directory and PID namespace.
set -euo pipefail
export LEAN_NUM_THREADS=1
ulimit -s 65536
prefix=$(lean --print-prefix)
packages=$(realpath .lake/packages)
echo 'Local Comparator run. Isolated PID namespace and restricted filesystem.'
echo 'The built-in network sandbox cannot start on this host.'
echo '$ lake comparator --inadvisably-no-sandbox'
bwrap --unshare-pid --die-with-parent --new-session \
  --ro-bind /usr /usr --ro-bind /etc /etc \
  --symlink usr/bin /bin --symlink usr/lib /lib --symlink usr/lib64 /lib64 \
  --tmpfs /tmp --dir /root --dir /home/agent --dir /run/user --dev /dev --proc /proc \
  --ro-bind "$prefix" "$prefix" --ro-bind "$PWD" "$PWD" --bind "$PWD/.lake" "$PWD/.lake" \
  --ro-bind "$packages" "$packages" \
  --clearenv --setenv PATH "$prefix/bin:/usr/bin:/bin" --setenv HOME /home/agent \
  --setenv LEAN_NUM_THREADS 1 --chdir "$PWD" -- lake comparator --inadvisably-no-sandbox
echo 'PASS Comparator, exit 0'
