import Streams
import Ordinary

namespace Gilbreath

def mass (y : Seq) : Nat → Nat
  | 0 => 0
  | n+1 => mass y n + y n

theorem run_loss {x y : Seq} (r : Runs x y) (n : Nat) :
    x 0 ≤ x n + mass y n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [r n, mass]
    unfold gap
    omega

/-- With no further forcing from time N, one explicit first entry defeats convergence. -/
theorem frozen_bad (a : Seq) (N : Nat) (hz : ∀ n, N ≤ n → col a n = 0) :
    ¬ Good (put (2 + mass (col a) N) a) := by
  let b := 2 + mass (col a) N
  have r := put_runs b a
  have big : ∀ i, N ≤ i → 2 ≤ col (put b a) i := by
    intro i hi
    induction hi with
    | refl =>
      have h := run_loss r N
      change 2 + mass (col a) N ≤ col (put b a) N + mass (col a) N at h
      omega
    | @step i hi ih =>
      rw [r i, hz i hi]
      simpa [gap] using ih
  rintro ⟨M, hM⟩
  have hm : col (put b a) (N+M) ≤ 1 := hM (N+M) (by omega)
  have hn := big (N+M) (by omega)
  omega

theorem all_put_good (a : Seq) (k : Nat)
    (h : ∀ xs : List Nat, xs.length = k+1 → Good (extend a xs)) :
    ∀ b, Good (put b a) := by
  induction k with
  | zero => exact fun b => h [b] rfl
  | succ k ih =>
    apply ih
    intro xs hx
    exact good_of_pair (extend a xs)
      (h (0 :: xs) (by rw [List.length_cons, hx]))
      (h (1 :: xs) (by rw [List.length_cons, hx]))

theorem active_of_all (a : Seq) (k : Nat) (hk : 0 < k)
    (h : ∀ xs : List Nat, xs.length = k → Good (extend a xs)) : Active a := by
  cases k with
  | zero => omega
  | succ k =>
    intro N
    apply Classical.byContradiction
    intro hnone
    have hz : ∀ n, N ≤ n → col a n = 0 := by
      intro n hn
      exact Classical.byContradiction fun hne => hnone ⟨n, hn, hne⟩
    exact frozen_bad a N hz (all_put_good a k h _)

theorem numbers_injective (a b : Seq) (h : numbers a = numbers b) : a = b := by
  funext i
  have ha := ordinary_gaps a i
  have hb := ordinary_gaps b i
  rw [h] at ha
  omega

/-- The normalization parametrizes all increasing sequences starting at 2, 3
whose terms from index 1 onward are odd. -/
theorem normalize_unique (u : Seq) (h0 : u 0 = 2) (h1 : u 1 = 3)
    (inc : ∀ i, u i < u (i+1)) (odd : ∀ i, u (i+1) % 2 = 1) :
    ∃ a : Seq, numbers a = u ∧ ∀ b : Seq, numbers b = u → b = a := by
  let a : Seq := fun i => (u (i+1+1) - u (i+1)) / 2 - 1
  have he : numbers a = u := by
    funext n
    cases n with
    | zero => exact h0.symm
    | succ n =>
      induction n with
      | zero => exact h1.symm
      | succ n ih =>
        rw [numbers.eq_3, ih]
        have hinc := inc (n+1)
        have ho := odd n
        have ho' := odd (n+1)
        unfold a
        change u (n+1) + 2*((u (n+1+1) - u (n+1)) / 2 - 1 + 1) = u (n+1+1)
        omega
  exact ⟨a, he, fun b hb => numbers_injective b a (hb.trans he.symm)⟩

end Gilbreath
