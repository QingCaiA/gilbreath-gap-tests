# How late can a Gilbreath triangle fail?

**A sharp observation depth, its equality cases and optimal prefix tests in Lean 4.**
Research note · 12 December 2026 · [中文说明](CHINESE.md) · [Proof guide](PROOF.md) · [Prior work](PRIORITY.md) · [Kernel log](verification.txt)

This is a partial answer to the **gap-condition question** in Hugh Montgomery's [Problem 68, p. 208](https://www.scribd.com/document/469250878/Hugh-L-Montgomery-Ten-Lectures-on-the-Interface-between-Analytic-Number-Theory-and-Harmonic-Analysis-pdf), CBMS 84 (1994). The prime case remains open. The two optimization questions below refine that question. No claim of worldwide priority is made.

## Setup

Start at $u_0=2,\ u_1=3$ and choose any infinite word $a$ of nonnegative integers. Set

$$u_{i+2}=u_{i+1}+2(a_i+1),\qquad (Dx)_i=|x_i-x_{i+1}|.$$

This parametrizes exactly the strictly increasing sequences starting with 2 and 3 and having only odd terms after 2. Call $a$ the normalized gaps. Depth zero is the original row $u$.

- **Full** means $(D^j u)_0=1$ at every depth $j\ge1$.
- **Through $d$** checks exactly the first $d$ positive depths.
- **Settles** allows finitely many initial exceptions.

## A sharp finite test

Suppose $a_{i+p}=a_i$ for all $i$, with $p\ge2$ and $0\le a_i\le3$. Equivalently the gaps after 3 belong to $\{2,4,6,8\}$ and repeat from the outset. Then

$$\mathrm{Full}(a)\quad\Longleftrightarrow\quad\mathrm{Through}(a,2p-1).$$

**Exactly one family needs the final check.** For $p\ge4$, passing through $2p-2$ but failing later is equivalent to both of these conditions.

1. $p$ is a power of two.
2. The normalized word repeats the length-$p$ block of $p-2$ zeros followed by $1,3$, in that order and at that phase.

For this input the first failure is a **3** at depth $2p-1$, and $p$ is the least positive period. Thus for every power of two $p\ge4$ the observation cutoff is best possible. The optimization concerns an initial segment of the left edge, with the start fixed. An algorithm that inspects the gap word directly is a different model.

See [sharp_screen, equality_cases and minimal_depth](Results.lean#L56), [the late family](Delay.lean#L126) and [the converse](Extremal.lean#L191).

## A complete three-gap rule

Suppose the first gap after 3 is 2 and every gap after 3 belongs to $\{2,4,6\}$. **Full holds exactly when every 6 has an earlier 4.** The all-2 word passes. Infinitely many 6s are allowed and no period is required. This answers the survival questions recorded in [the August 2026 notes](PRIORITY.md#small-alphabet-and-later-ternary-rows). See [physical_gaps and first_exception](FirstGap.lean#L63).

## Beyond the four-letter alphabet

For $a_i\le m+1$ with $m\ge1$, the sufficient periodic cutoff is $p+1+(m-1)(p-2)$. An older Ducci argument underlies this budget. No general sharpness is asserted.

More generally let every block of length $t+1$ occurring anywhere in $a$ recur with a start in every interval $[j,j+R(t)]$. Put $t_0=0$ and $t_{i+1}=t_i+R(t_i)$. If $a_i\le m+1$, **Full is equivalent to Through $t_m+2$**. The size bound need only be checked from index 0 to $R(0)$. This is a conditional finite test given the recurrence guarantee. It does not certify that guarantee from a sample. See [recurrence_test through period_screen](Results.lean#L37).

## Which prefixes must be tested?

Fix any infinite tail $a$ and $k\ge1$. For a list $v$ of $k$ normalized gaps, build a new sequence from $2,3$ using the concatenation $va$. Write **Robust** if every such $v$ gives Settles. The stabilization time may depend on $v$.

[Robustness](Testing.lean#L12) holds exactly when both conditions below hold.

- $(D^n a)_0\le1$ for all sufficiently large $n$.
- The parity word of $a$ has **no** period $2^r$ starting at index zero, for any $r\ge0$.

This criterion is independent of the positive length $k$. For uniformly recurrent inputs the first condition in this conjunction can be replaced by a finite row window, as in [recurrent_robust](Results.lean#L97).

On tails satisfying the parity condition, a fixed family of length-$k$ prefix tests works universally **if and only if** it represents every coordinatewise parity vector. The minimum number is $2^k$, attained by the binary lists. For any one omitted class there is a single tail on which exactly that class fails, including every choice of magnitudes with those parities. See [isolate and optimal_tests](Testing.lean#L84) and [test_lower_bound and test_attainment](Size.lean#L77). Each test asks an infinite-time question. This is a count of prescribed tests, with no finite running-time claim.

## Reproduce

Use [Lean 4.36.0](lean-toolchain) (including `leanchecker`) and Python 3.10+ on PATH. Lean's bundled `Std` is the only library. There is no Mathlib or package download during verification.

```sh
python verify.py
```

[The script](verify.py) copies only sources and the version pin into a fresh directory, checks the compiler version, compiles all modules, matches [every axiom query](Audit.lean) to a declaration, checks the import graph and runs `leanchecker --fresh --verbose Results`. The [recorded run](verification.txt) includes source hashes, exit codes, **138 named theorems and 42 definitions or abbreviations**, and the full dependency audit. The axiom union was `propext`, `Quot.sound` and `Classical.choice`. The replay uses the same Lean kernel implementation shipped with that release.

[Proof and statement index](PROOF.md) · [Literature, overlap and search limits](PRIORITY.md)
