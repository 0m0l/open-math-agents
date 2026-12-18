#!/usr/bin/env python3
"""lts_sandbox.py: run one command confined, inside an HF Jobs container (no user namespaces, root, no CAP_SYS_ADMIN,
no CAP_NET_ADMIN). See SANDBOX.md. Started as root by lts_batch_check.py; execs the command after:

  1. rlimits        RLIMIT_CORE 0, RLIMIT_NPROC (per uid), RLIMIT_NOFILE, RLIMIT_FSIZE;
  2. no_new_privs   PR_SET_NO_NEW_PRIVS (no setuid/file-capability gain, ever, for the whole tree);
  3. Landlock       (ABI >= 4 required, 6 used when present), a ruleset that handles every filesystem right of the ABI,
                    TCP bind/connect (ABI 4), abstract UNIX sockets and signals (ABI 6 scopes). Allowed: read+execute
                    beneath each --ro path, everything beneath each --rw path, read/write on a few /dev nodes.
                    No rule for TCP, so every TCP bind/connect is denied. Nothing else is reachable.
  4. uid/gid drop   setgroups([]), setresgid(g,g,g), setresuid(u,u,u): a fresh unprivileged uid per check, so
                    capabilities are cleared, /proc/<pid>/environ of root processes (the job's env) is unreadable, the
                    check can neither signal nor ptrace the harness, and leftover processes are found by uid;
  5. seccomp        an x86_64-only BPF filter: other ABIs are killed, x32 numbers denied, socket() denied for every
                    family, io_uring denied (it would bypass this filter), and ptrace / process_vm_* / pidfd_getfd /
                    bpf / perf_event_open / userfaultfd / keyctl / mount / unshare / setns / module calls denied;
  6. execve         with exactly the environment it was given (the harness passes a clean dict), fds > 2 closed.

Any failure before execve exits 125 with one line on stderr: the caller treats that as "no verdict" (a fault), never as
a pass. Nothing is silently weakened: there is no fallback mode.

Usage: python3 -I lts_sandbox.py --uid N [--rw DIR]... [--ro DIR]... [--nproc N] -- CMD [ARGS...]
       python3 -I lts_sandbox.py --probe        print what this kernel offers (JSON) and exit
"""
import ctypes, json, os, resource, struct, sys

libc = ctypes.CDLL(None, use_errno=True)

# x86_64 syscall numbers
NR_landlock_create_ruleset, NR_landlock_add_rule, NR_landlock_restrict_self = 444, 445, 446
PR_SET_NO_NEW_PRIVS, PR_SET_SECCOMP, SECCOMP_MODE_FILTER = 38, 22, 2

# Landlock filesystem rights (uapi/linux/landlock.h)
FS_EXECUTE, FS_WRITE_FILE, FS_READ_FILE, FS_READ_DIR = 1 << 0, 1 << 1, 1 << 2, 1 << 3
FS_REMOVE_DIR, FS_REMOVE_FILE, FS_MAKE_CHAR, FS_MAKE_DIR = 1 << 4, 1 << 5, 1 << 6, 1 << 7
FS_MAKE_REG, FS_MAKE_SOCK, FS_MAKE_FIFO, FS_MAKE_BLOCK, FS_MAKE_SYM = 1 << 8, 1 << 9, 1 << 10, 1 << 11, 1 << 12
FS_REFER, FS_TRUNCATE, FS_IOCTL_DEV = 1 << 13, 1 << 14, 1 << 15
NET_BIND_TCP, NET_CONNECT_TCP = 1 << 0, 1 << 1
SCOPE_ABSTRACT_UNIX_SOCKET, SCOPE_SIGNAL = 1 << 0, 1 << 1
RULE_PATH_BENEATH = 1

FILE_RIGHTS = FS_EXECUTE | FS_WRITE_FILE | FS_READ_FILE | FS_TRUNCATE | FS_IOCTL_DEV  # the rights a non-directory can carry
RO = FS_EXECUTE | FS_READ_FILE | FS_READ_DIR

# read-only system paths every check needs (python3 and the shell tools under /usr; /etc for ld.so.cache, passwd;
# /proc for the process's own /proc/self; DAC already hides other uids' environ/mem there)
SYSTEM_RO = ["/usr", "/bin", "/sbin", "/lib", "/lib64", "/etc", "/proc", "/sys/devices/system/cpu"]
DEV_RW = ["/dev/null", "/dev/zero", "/dev/full"]
DEV_RO = ["/dev/urandom", "/dev/random"]

# seccomp: denied with EPERM (x86_64 numbers)
DENY = {
    "socket": 41, "ptrace": 101, "syslog": 103, "vhangup": 153, "pivot_root": 155, "chroot": 161, "acct": 163,
    "mount": 165, "umount2": 166, "swapon": 167, "swapoff": 168, "reboot": 169, "init_module": 175,
    "delete_module": 176, "quotactl": 179, "lookup_dcookie": 212, "kexec_load": 246, "add_key": 248,
    "request_key": 249, "keyctl": 250, "unshare": 272, "perf_event_open": 298, "name_to_handle_at": 303,
    "open_by_handle_at": 304, "setns": 308, "process_vm_readv": 310, "process_vm_writev": 311, "finit_module": 313,
    "kexec_file_load": 320, "bpf": 321, "userfaultfd": 323, "io_uring_setup": 425, "io_uring_enter": 426,
    "io_uring_register": 427, "open_tree": 428, "move_mount": 429, "fsopen": 430, "fsconfig": 431, "fsmount": 432,
    "fspick": 433, "pidfd_getfd": 438, "mount_setattr": 442,
}
AUDIT_ARCH_X86_64 = 0xC000003E
EPERM = 1


def die(msg):
    sys.stderr.write("lts_sandbox: refusing to run: %s\n" % msg)
    sys.stderr.flush()
    os._exit(125)


def sys3(nr, *args):
    r = libc.syscall(nr, *args)
    if r < 0:
        e = ctypes.get_errno()
        raise OSError(e, os.strerror(e))
    return r


def landlock_abi():
    r = libc.syscall(NR_landlock_create_ruleset, None, ctypes.c_size_t(0), ctypes.c_uint32(1))
    return r if r >= 0 else -ctypes.get_errno()


class RulesetAttr(ctypes.Structure):
    _fields_ = [("handled_access_fs", ctypes.c_uint64), ("handled_access_net", ctypes.c_uint64), ("scoped", ctypes.c_uint64)]


class PathBeneath(ctypes.Structure):
    _pack_ = 1
    _fields_ = [("allowed_access", ctypes.c_uint64), ("parent_fd", ctypes.c_int32)]


def landlock(rw, ro, abi):
    fs = (1 << 13) - 1  # ABI 1
    if abi >= 2:
        fs |= FS_REFER
    if abi >= 3:
        fs |= FS_TRUNCATE
    if abi >= 5:
        fs |= FS_IOCTL_DEV
    attr = RulesetAttr(fs, NET_BIND_TCP | NET_CONNECT_TCP, (SCOPE_ABSTRACT_UNIX_SOCKET | SCOPE_SIGNAL) if abi >= 6 else 0)
    size = ctypes.sizeof(RulesetAttr) if abi >= 6 else 16
    fd = sys3(NR_landlock_create_ruleset, ctypes.byref(attr), ctypes.c_size_t(size), ctypes.c_uint32(0))
    rules = [(p, RO, False) for p in SYSTEM_RO + list(ro)] + [(p, fs, True) for p in rw] + \
            [(p, FS_READ_FILE | FS_WRITE_FILE | FS_TRUNCATE | FS_IOCTL_DEV, False) for p in DEV_RW] + \
            [(p, FS_READ_FILE, False) for p in DEV_RO]
    for path, access, must in rules:
        try:
            pfd = os.open(path, os.O_PATH | os.O_CLOEXEC)
        except FileNotFoundError:
            if must:
                die("missing --rw path %s" % path)
            continue
        try:
            st = os.fstat(pfd)
            a = access & fs
            if not (st.st_mode & 0o170000 == 0o040000):
                a &= FILE_RIGHTS
            rule = PathBeneath(a, pfd)
            sys3(NR_landlock_add_rule, fd, ctypes.c_int(RULE_PATH_BENEATH), ctypes.byref(rule), ctypes.c_uint32(0))
        finally:
            os.close(pfd)
    return fd


def seccomp_filter():
    def ins(code, jt, jf, k):
        return struct.pack("HBBI", code, jt, jf, k)
    LD_W_ABS, JEQ_K, JGE_K, RET_K = 0x20, 0x15, 0x35, 0x06
    ALLOW, KILL_PROCESS, ERRNO = 0x7FFF0000, 0x80000000, 0x00050000
    prog = [ins(LD_W_ABS, 0, 0, 4),                    # arch
            ins(JEQ_K, 1, 0, AUDIT_ARCH_X86_64),
            ins(RET_K, 0, 0, KILL_PROCESS),            # i386 / other ABI: kill (numbers differ there)
            ins(LD_W_ABS, 0, 0, 0),                    # nr
            ins(JGE_K, 0, 1, 0x40000000),
            ins(RET_K, 0, 0, ERRNO | EPERM)]           # x32 numbers
    for nr in sorted(DENY.values()):
        prog += [ins(JEQ_K, 0, 1, nr), ins(RET_K, 0, 0, ERRNO | EPERM)]
    prog.append(ins(RET_K, 0, 0, ALLOW))
    blob = b"".join(prog)
    buf = ctypes.create_string_buffer(blob, len(blob))

    class Fprog(ctypes.Structure):
        _fields_ = [("len", ctypes.c_ushort), ("filter", ctypes.c_void_p)]
    fp = Fprog(len(prog), ctypes.cast(buf, ctypes.c_void_p))
    if libc.prctl(PR_SET_SECCOMP, SECCOMP_MODE_FILTER, ctypes.byref(fp), 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "seccomp")


def confine(uid, rw, ro, nproc):
    if os.geteuid() != 0:
        die("must start as root (it drops to --uid itself)")
    if uid < 10000:
        die("uid %d is below 10000" % uid)
    abi = landlock_abi()
    if abi < 4:
        die("Landlock ABI %d (need >= 4 for TCP rules)" % abi)
    for k, v in ((resource.RLIMIT_CORE, 0), (resource.RLIMIT_NPROC, nproc), (resource.RLIMIT_NOFILE, 65536),
                 (resource.RLIMIT_FSIZE, 8 << 30)):
        hard = resource.getrlimit(k)[1]
        v = v if hard == resource.RLIM_INFINITY else min(v, hard)  # no CAP_SYS_RESOURCE on HF: only lower
        resource.setrlimit(k, (v, v))
    os.umask(0o077)
    if libc.prctl(PR_SET_NO_NEW_PRIVS, 1, 0, 0, 0) != 0:
        die("no_new_privs")
    fd = landlock(rw, ro, abi)
    sys3(NR_landlock_restrict_self, fd, ctypes.c_uint32(0))
    os.close(fd)
    os.setgroups([])
    os.setresgid(uid, uid, uid)
    os.setresuid(uid, uid, uid)
    try:
        os.setresuid(0, 0, 0)
        die("could regain root")
    except PermissionError:
        pass
    seccomp_filter()
    status = dict(l.split(":", 1) for l in open("/proc/self/status").read().splitlines() if ":" in l)
    want = {"CapEff": "0000000000000000", "CapPrm": "0000000000000000", "NoNewPrivs": "1", "Seccomp": "2"}
    bad = {k: status.get(k, "").strip() for k in want if status.get(k, "").strip() != want[k]}
    if bad or os.getuid() != uid or os.getgid() != uid or os.getgroups():
        die("post-confinement state wrong: %s" % bad)
    return abi


def probe():
    out = {"landlock_abi": landlock_abi(), "uid": os.getuid()}
    print(json.dumps(out))


def main(argv):
    if argv[:1] == ["--probe"]:
        return probe()
    if "--" not in argv:
        die("usage: --uid N [--rw D]... [--ro D]... [--nproc N] -- CMD...")
    i = argv.index("--")
    opts, cmd = argv[:i], argv[i + 1:]
    uid, rw, ro, nproc = None, [], [], 4096
    it = iter(opts)
    for o in it:
        v = next(it, None)
        if v is None:
            die("missing value for %s" % o)
        if o == "--uid":
            uid = int(v)
        elif o == "--rw":
            rw.append(v)
        elif o == "--ro":
            ro.append(v)
        elif o == "--nproc":
            nproc = int(v)
        else:
            die("unknown option %s" % o)
    if uid is None or not cmd:
        die("need --uid and a command")
    try:
        confine(uid, rw, ro, nproc)
    except SystemExit:
        raise
    except Exception as e:  # fail closed
        die("%s: %s" % (type(e).__name__, e))
    os.closerange(3, 65536)
    env = dict(os.environ)
    try:
        os.execvpe(cmd[0], cmd, env)
    except OSError as e:
        die("exec %s: %s" % (cmd[0], e))


if __name__ == "__main__":
    main(sys.argv[1:])
