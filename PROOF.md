# Proof guide and statement index

All names below live in `Gilbreath`. The Lean statements are authoritative. [CoreG](CoreG.lean) implements unsigned absolute difference as the sum of the two truncated subtractions. Both time and space are indexed from zero. [Ordinary](Ordinary.lean) defines `numbers`, `Full` and `Settles` on normalized words. [Results](Results.lean) imports the entire proof and defines `Through` on the original triangle.

## 1. Moving between the two triangles

Write $E_n=(D^{n+1}u)_0$. The first two values are $1$ and $2a_0+1$. For $n\ge1$,

$$E_{n+1}=|E_n-2(D^n a)_0|.$$

Every $E_n$ is odd. From $E_n=1$ the next value is 1 exactly when the normalized cell is binary. Thus the finite screen through normalized depth $t$ checks $a_0=0$ and $(D^n a)_0\le1$ for $0\le n\le t$. It is equivalent to checking original depths 1 through $t+2$. The separate $a_0=0$ condition is essential for the first step.

| Claim | Checked declaration |
|---|---|
| Increasing odd sequence and exact gaps | [numbers_increasing, numbers_odd, ordinary_gaps](Ordinary.lean) |
| Every such input, uniquely | [normalize_unique](Freeze.lean#L73) |
| Recurrence, parity and infinite screen | [interior, edge_next, edge_odd, edge_pair, full_iff](Ordinary.lean) |
| Exact finite depth conversion | [screen_iff](Results.lean#L12) |
| Eventual success implies eventual binary values. Infinitely many nonzeros give the reverse implication under eventual binary values | [good_of_settles, settles_of_good](Ordinary.lean) |

### A row bounded by 2

If a left-edge value is 2 in a triangle bounded by 2, the entire block above that cell uses only 0 and 2, and some entry is 2. Conversely a first 2 with only zeros to its left reaches the edge unchanged. Hence the edge is always binary exactly when every 2 has an earlier 1. This also covers the constant zero word. Apply this at any depth after checking all previous normalized depths and the initial gap condition. At depth zero this gives the physical 2, 4, 6 rule.

| Claim | Checked declaration |
|---|---|
| Arbitrary ternary row and earlier screen | [binary_edge_iff, ternary_row](FirstGap.lean#L9) |
| Physical gap rule and the first exceptional normalized entry | [physical_gaps, first_exception](FirstGap.lean#L63) |

## 2. A finite certificate from recurrence

In a row bounded by $d$, a cell at depth $s$ attaining $d$ forces all $s+1$ entries above it to be 0 or $d$. One parent pair attaining $d$ fixes both its endpoints. Each adjacent difference of 0 or $d$ then forces its next endpoint. Iterating this argument gives [scaled_parents and scaled_cone](Collapse.lean). The shared endpoint matters, since an isolated zero can have two equal interior parents.

A cell at depth $t$ depends only on its length-$(t+1)$ block. If an interior value strictly between 0 and $d$ occurs in row $t$, the recurrence assumption puts a copy in each window of $R(t)+1$ cells. No cell at depth $t+R(t)$ can retain $d$. If row $t$ already uses only 0 and $d$, this alphabet is preserved. Hence [collapse_sharp](Collapse.lean#L150) gives a scaled binary row at $t_m$ even without a successful screen.

For the actual test, a scaled row of scale $d\ge2$ cannot hide behind a successful screen through $t+R(t)$. Its left edge over that window would have to be zero. A zero edge forces the whole corresponding triangle to be zero. Every row-$t$ entry has a copy in that initial window, so the row vanishes. This handles the case where maximum descent alone gives no improvement.

| Claim | Checked declaration |
|---|---|
| Uniform returns, extreme cones, scaled row | [Repeats, block_eq, collapse_drop, collapse_sharp](Collapse.lean) |
| Successful screen forces the whole terminal row binary | [screen_zero_triangle, screen_scaled_zero, screen_drop, screen_binary](Finite.lean) |
| Exact test and local size hypothesis | [recurrence_test, recurrence_local](Results.lean#L37) |
| Periodic word as a recurrent input | [periodic_repeats, budget_const](Collapse.lean) |

For a period $p$ the first drop costs at most $p-1$ steps. Later rows have a cyclic predecessor. If $p-1$ consecutive differences are 0 or $d$, their parents are congruent modulo $d$ around the entire ring. The missing difference is also 0 or $d$ under the bound. Likewise $p-1$ consecutive zero differences force the entire ring to vanish. Thus each further drop costs at most $p-2$ steps. The age of this argument is discussed in [Prior work](PRIORITY.md).

| Claim | Checked declaration |
|---|---|
| Predecessor restriction and shorter descent | [ring_gap_mod, ring_extreme, ring_drop, ring_screen_drop](Ring.lean) |
| All-row bound, normalized and original cutoffs | [ring_binary, ring_test](Ring.lean), [period_screen](Results.lean#L50) |
| Alphabet from 0 to 3 | [three_test](Finite.lean), [sharp_screen](Results.lean#L56) |

## 3. Attainment and rigidity of the last possible failure

Set $p=2^r\ge4$. The word `late p` is zero except at indices $p-2,p-1$ in each period, where it is $1,3$. Modulo two this is the first difference of a single 1 at the last position of each period. In characteristic two the $2^r$-th difference reads only the endpoints. Consequently after $p-1$ differences the single-1 word is constant modulo two. Its first entry is 1 by propagation past zeros.

At depth $p-2$ the late word therefore has only odd entries. Every cone except the one starting at $p-1$ contains the interior value 1, excluding 3. The last position stays 3 because its neighbor across the join remains zero until the final update to that depth. The row is thus $1,\ldots,1,3$. At depth $p-1$ its first $p-2$ entries are zero followed by a 2. The zeros postpone the first nonbinary left entry until normalized depth $2p-3$.

Conversely suppose $p\ge4$ and the screen passes through $2p-4$ but Full fails. The upper bound forces a violation at normalized depth $2p-3$. Row $p-1$ is already bounded by 2. The extreme cone forces its first $p-1$ cells into $\{0,2\}$. The partial screen forces all but the last of these to vanish. The last must be 2. In row $p-2$, the first $p-1$ entries must now be constant and at most 1. They cannot be zero, since the row has a cyclic predecessor and would vanish entirely. The remaining entry must be 3.

Tracing that 3 back to the initial word puts every cell except position $p-2$ in $\{0,3\}$. Successive uses of the early screen force the leading $p-2$ entries to vanish. Positions $p-2,p-1$ must be 1 and 3. Finally the single-1 word has odd $(p-1)$-st row and even $p$-th row. Applying the power-of-two identity at depth $2^p$ gives $p\mid2^p$, so $p$ is a power of two.

| Claim | Checked declaration |
|---|---|
| Endpoint identity | [row_pow_parity](ParityG.lean) |
| Extremal construction through the original failure value 3 | [late_period, late_bound, point_odd, late_mid, late_last, delayed_failure, late_ordinary](Delay.lean) |
| Forced rows, original block, arithmetic obstruction | [extreme_wall, extreme_input, extreme_period, last_iff](Extremal.lean) |
| Exact equality class, saving one step away from powers of two, least cutoff for powers of two, least period | [equality_cases, outside_powers, minimal_depth, late_least_period](Results.lean) |

## 4. Arbitrary finite prefixes

Let $y_n=(D^n a)_0$. Prepending one letter makes a new column satisfying $x_{n+1}=|x_n-y_n|$. If $y$ is eventually binary and nonzero infinitely often, any $x$ eventually enters the binary interval and remains active. Iterate for each inserted letter, then apply the odd-edge recurrence from Section 1. No uniform time bound over all prefixes is needed.

For the converse, two adjacent initial values against the same drive keep opposite parities. When both responses are eventually binary, one is always zero at each sufficiently late time, so the drive itself must be eventually binary. Strip off inserted letters in pairs of tests. If the drive ever freezes at zero forever, an initial value larger than the total earlier drive plus one defeats convergence. This is why positive insertion length matters.

An eventually zero left column forces all columns to its right to vanish from the same time on. The endpoint identity gives a pure power-of-two period for the original parity word. Conversely such a period makes all sufficiently deep rows even, hence the eventually binary left column dies. On a recurrent input, the earlier scaled-row conclusion and persistent activity force the surviving scale to be 1. The recurrence window then suffices to inspect that row.

| Claim | Checked declaration |
|---|---|
| Driven column, descent, persistence and parity | [put_runs, run_bound, extend_good, parity_lock, pull_pair](Streams.lean) |
| Eventual inactivity obstruction | [frozen_bad, all_put_good, active_of_all](Freeze.lean) |
| Spatial parity criterion | [zero_from_left, dyadic_of_inactive, even_of_dyadic, active_iff](ParityG.lean) |
| Characterization, length independence and recurrent form | [robust_iff, robust_lengths](Testing.lean), [recurrent_robust](Results.lean#L97) |

## 5. Optimal test families

For every target parity vector choose a representative. At a given time the parity update on the finite prefix is triangular with ones on its diagonal. One can arrange for all $k$ prefix cells to be even by choosing their original bits from right to left. For that representative, binary left output over the following $k+1$ times forces the tail's left cell to be binary at the given time. [cover_descent](Cover.lean) combines the thresholds in pairs. This avoids assuming a common stabilization time across an infinite test set.

To see that no parity vector can be dropped, prescribe a time sequence $z$ whose first $k$ binary values encode the target vector as the initial entries of $z,Dz,\ldots,D^{k-1}z$. Later, place infinitely many pulses of 2, each preceded by at least $k$ zeros and followed by a 1. Taking one difference shifts the pulses left and uses up one guard zero. For each of these first $k$ steps, $z$ itself is a response to its difference stream. Realize $D^kz$ as the left column of a tail by recursively adding adjacent entries of the preceding column. Its repeated ones exclude a power-of-two parity period.

Work back toward the left. For an eventually matching drive with the right parity at every time, the response eventually falls to at most 2. A drive of 1 just after a pulse transition puts it in the binary interval. Matching initial parity synchronizes it with the target from then on. Opposite parity keeps it binary because a drive of 2 can occur only when the target is zero. After a mismatch all remaining columns inherit binary activity. Thus exactly the target parity class fails, regardless of the magnitudes chosen within it.

| Claim | Checked declaration |
|---|---|
| Sufficient parity coverage | [cover_triangle, cover_descent, good_of_cover](Cover.lean), [robust_tests](Testing.lean#L33) |
| Encoded pulses and arbitrary prescribed columns | [coded_spikes](Spikes.lean), [realize](Realize.lean) |
| Pulse propagation and synchronization | [spike_runs, spike_step, tracks_live, spike_lift](Pulse.lean) |
| Isolation of one class and necessity for arbitrary test predicates | [pulse_chain, isolate, optimal_tests](Testing.lean) |
| Minimum cardinality, binary suite and its scope | [cover_size, suite_mem, test_lower_bound, test_attainment](Size.lean), [binary_robust](Results.lean#L91) |

The cardinality bound is for a fixed collection of length-$k$ prefix tests with eventual success as the individual test. The isolation construction places no boundedness or recurrence promise on the tail.
