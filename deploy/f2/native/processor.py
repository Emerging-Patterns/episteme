"""f2pass.cu made into C++ for the library that needs no card (processor.h):
the card's headers are replaced by that one, a kernel becomes a function that
is given its block, the block's dimensions and its thread, and a launch,
name<<<grid, block, shared>>>(arguments), a call of launch(), told whether the
kernel's threads wait for each other, or of a function of that header's own
(OWN). Every other line is left as it is.

    processor.py f2pass.cu f2pass.cpp"""
import re, sys

HEADERS = re.compile(r"#include <(cublas_v2|cuda_fp16|cuda_runtime)\.h>\n")
OWN = {"coef_k": "bins", "rows_k": "finished"}  # kernels processor.h does its own way: launched as this function of its, given the grid and the kernel's arguments
PLACE = "dim3 blockIdx, dim3 blockDim, dim3 threadIdx"  # what a kernel reads without naming it among its parameters


def closed(s, i):
    """where the parenthesis that is open before i ends"""
    depth = 1
    while depth:
        depth += {"(": 1, ")": -1}.get(s[i], 0)
        i += 1
    return i


def parts(s):
    """s at its commas outside parentheses"""
    out, depth = [""], 0
    for c in s:
        depth += {"(": 1, ")": -1}.get(c, 0)
        if c == "," and not depth:
            out.append("")
        else:
            out[-1] += c
    return [p.strip() for p in out]


def processor(s):
    s, n = HEADERS.subn("", s)
    assert n == 3, "f2pass.cu no longer includes the three headers processor.h stands for"
    s = s.replace('#include "f2pass.h"\n', '#include "f2pass.h"\n#include "processor.h"\n', 1)
    # the sums over a block's threads are processor.h's own
    s, n = re.subn(r"static __device__ __forceinline__ float (bsum|bmax)\(float v, float \*sh\) \{\n.*?\n\}\n", "", s, flags=re.S)
    assert n == 2, "f2pass.cu no longer has bsum and bmax as processor.py knows them"
    # a call may give way to a question (processor.h)
    s, n = re.subn(r"if \(call\(\)\) return 0;", "if (tried(call)) return 0;", s)
    assert n == 2, "f2pass.cu no longer makes its calls in again() as processor.py knows it"
    waits = {m[1] for m in re.finditer(r"^__global__ void (\w+)\(.*?^\}\n", s, re.S | re.M) if re.search(r"\b(__syncthreads|bsum|bmax)\(", m[0])}
    s = re.sub(r"extern __shared__ (\w+) (\w+)\[\];", r"\1 *const \2 = (\1 *)BLOCK.bytes;", s)
    s = re.sub(r"^__global__ void (\w+)\(", r"static __forceinline__ void \1(%s, " % PLACE, s, flags=re.M)
    out, at = [], 0
    for m in re.finditer(r"\b(\w+)<<<(.*?)>>>\(", s, re.S):
        end, (grid, dim, *shared) = closed(s, m.end()), parts(m[2])
        if m[1] in OWN:
            out += [s[at:m.start()], "%s(%s, " % (OWN[m[1]], grid)]
            at = m.end()
            continue
        out += [s[at:m.start()], "launch<%s>(%s, %s, %s, [&](dim3 at_, dim3 thread_) { %s(at_, dim3(%s), thread_, %s; })" % (
            "true" if m[1] in waits else "false", grid, dim, shared[0] if shared else 0, m[1], dim, s[m.end():end])]
        at = end
    return "".join(out) + s[at:]


if __name__ == "__main__":
    source, target = sys.argv[1:]
    with open(source) as f:
        text = processor(f.read())
    with open(target, "w") as f:
        f.write(text)
