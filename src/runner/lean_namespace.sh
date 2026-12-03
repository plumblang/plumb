# Invoked inside a private user, mount, PID, IPC and network namespace.
set -eu
prefix=$1
stage=$2
writable=$3
extra_ro=$4
shift 4
mount --make-rprivate /
mount -t tmpfs tmpfs /mnt
bind_readonly() {
  mkdir -p "/mnt$1"
  mount --bind "$1" "/mnt$1"
  mount -o remount,bind,ro "/mnt$1"
}
for path in /usr /lib /lib64 /bin; do
  if test -L "$path"; then
    ln -s "$(readlink "$path")" "/mnt$path"
  elif test -d "$path"; then
    bind_readonly "$path"
  fi
done
mkdir -p /mnt/tmp /mnt/dev /mnt/proc
for dev in null zero urandom; do
  touch "/mnt/dev/$dev"
  mount --bind "/dev/$dev" "/mnt/dev/$dev"
done
mount -t proc proc /mnt/proc
case "$prefix" in /usr|/usr/*) ;; *) bind_readonly "$prefix";; esac
bind_readonly "$stage"
if test -n "$writable"; then mount --bind "$writable" "/mnt$writable"; fi
while test "$extra_ro" -gt 0; do
  bind_readonly "$1"
  shift
  extra_ro=$((extra_ro - 1))
done
exec chroot /mnt /usr/bin/setpriv --bounding-set=-all --no-new-privs /bin/sh -c 'cd "$1"; shift; exec "$@"' plumb "$stage" "$@"
