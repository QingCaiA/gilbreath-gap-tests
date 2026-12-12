import Extremal
import FirstGap
import Ring
import Size

namespace Gilbreath

/-- Raw, unnormalized observation of the first d positive depths. -/
def Through (a : Seq) (d : Nat) : Prop :=
  ∀ j, 1 ≤ j → j ≤ d → row (numbers a) j 0 = 1

theorem screen_iff (a : Seq) (t : Nat) : Screen a t ↔ Through a (t+2) := by
  constructor
  · rintro ⟨h0,hs⟩ j hj hj'
    have h : ∀ n, n ≤ t+1 → ordinaryEdge a n = 1 := by
      intro n hn
      induction n with
      | zero => exact edge_zero _
      | succ n ih =>
        by_cases he : n = 0
        · rw [he, edge_one, h0]
        · exact (edge_pair _ n (by omega) (ih (by omega))).mpr (hs n (by omega))
    rw [show j = j-1+1 by omega]
    exact h (j-1) (by omega)
  · intro h
    have he : ∀ n, n ≤ t+1 → ordinaryEdge a n = 1 :=
      fun n hn => h (n+1) (by omega) (by omega)
    have h0 := he 1 (by omega)
    rw [edge_one] at h0
    refine ⟨by omega, fun n hn => ?_⟩
    cases n with
    | zero => rw [row_zero]; omega
    | succ n =>
      exact (edge_pair _ (n+1) (by omega) (he (n+1) (by omega))).mp
        (he (n+2) (by omega))

theorem recurrence_test (a : Seq) (R : Nat → Nat) (m : Nat) (hr : Repeats a R)
    (hb : ∀ i, a i ≤ m+1) : Full a ↔ Through a (budget R m 0 + 2) :=
  (finite_test a R m hr hb).trans (screen_iff a _)

theorem recurrence_local (a : Seq) (R : Nat → Nat) (m : Nat) (hr : Repeats a R)
    (hb : ∀ i, i ≤ R 0 → a i ≤ m+1) : Full a ↔ Through a (budget R m 0 + 2) := by
  apply recurrence_test a R m hr
  intro i
  obtain ⟨s,hs,he⟩ := hr 0 i 0
  have h := he 0 (Nat.le_refl _)
  simp only [Nat.add_zero, Nat.zero_add] at h
  exact h.symm ▸ hb s hs

theorem period_screen (a : Seq) (p m : Nat) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (h : Period a p) (hb : ∀ i, a i ≤ m+1) :
    Full a ↔ Through a (p+1+(m-1)*(p-2)) := by
  rw [ring_test a p m hp hm h hb, screen_iff,
    show p-1+(m-1)*(p-2)+2 = p+1+(m-1)*(p-2) by omega]

theorem sharp_screen (a : Seq) (p : Nat) (hp : 2 ≤ p) (h : Period a p)
    (hb : ∀ i, a i ≤ 3) : Full a ↔ Through a (2*p-1) := by
  rw [three_test a p hp h hb, screen_iff, show 2*p-3+2=2*p-1 by omega]

theorem equality_cases (a : Seq) (p : Nat) (hp : 4 ≤ p) (h : Period a p)
    (hb : ∀ i, a i ≤ 3) :
    Through a (2*p-2) ∧ ¬ Full a ↔ (∃ r : Nat, p = 2^r) ∧ a = late p := by
  rw [← last_iff a p hp h hb, LastCase, screen_iff, show 2*p-4+2=2*p-2 by omega]

theorem outside_powers (a : Seq) (p : Nat) (hp : 4 ≤ p) (h : Period a p)
    (hb : ∀ i, a i ≤ 3) (hne : ¬ ∃ r : Nat, p = 2^r) :
    Full a ↔ Through a (2*p-2) := by
  constructor
  · intro hf j hj _
    rw [show j = j-1+1 by omega]
    exact hf _
  · intro ht
    exact Classical.byContradiction fun hn =>
      hne ((equality_cases a p hp h hb).mp ⟨ht,hn⟩).1

theorem minimal_depth (p r d : Nat) (hp : 4 ≤ p) (hr : p = 2^r) :
    (∀ a : Seq, Period a p → (∀ i, a i ≤ 3) → Through a d → Full a) ↔ 2*p-1 ≤ d := by
  constructor
  · intro h
    have hl := late_ordinary p r hp hr
    by_cases he : 2*p-1 ≤ d
    · exact he
    have hf := h (late p) (late_period p) (late_bound p)
      (fun j hj hj' => hl.1 j hj (by omega))
    have hh := hf (2*p-2)
    rw [show 2*p-2+1 = 2*p-1 by omega, hl.2] at hh
    contradiction
  · intro hd a h hb ht
    exact (sharp_screen a p (by omega) h hb).mpr (fun j hj hj' => ht j hj (by omega))

theorem binary_robust (a : Seq) (k : Nat) (hk : 0 < k) :
    Robust a k ↔ ¬ Dyadic a ∧ Passes a k (fun v => v ∈ suite k) :=
  robust_tests a k hk _ (suite_covers k)

/-- For recurrent inputs the dynamical part of the robustness criterion
reduces to a single finite window. The parity condition is separate. -/
theorem recurrent_robust (a : Seq) (R : Nat → Nat) (m k : Nat) (hk : 0 < k)
    (hr : Repeats a R) (hb : ∀ i, a i ≤ m+1) :
    Robust a k ↔ ¬ Dyadic a ∧
      ∀ i, i ≤ R (budget R m 0) → row a (budget R m 0) i ≤ 1 := by
  let t := budget R m 0
  rw [robust_iff a k hk]
  constructor
  · rintro ⟨hg,hd⟩
    have ha := (active_iff a hg).mpr hd
    obtain ⟨d,hs⟩ := collapse_sharp a R m hr hb
    obtain ⟨N,hN⟩ := hg
    obtain ⟨n,hn,he⟩ := ha (t+N)
    change row a n 0 ≠ 0 at he
    have hl : row a n 0 ≤ 1 := hN n (by omega)
    obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le (show t ≤ n by omega)
    have hd' : row a n 0 = 0 ∨ row a n 0 = d := by
      rw [hj, add_row]
      exact scaled_rows _ _ hs j 0
    refine ⟨hd, fun i _ => ?_⟩
    have hi := hs i
    omega
  · rintro ⟨hd,hs⟩
    have hbin : Binary (row a t) := by
      intro i
      obtain ⟨s,hr',he⟩ := hr t i 0
      rw [block_eq a t i (0+s) he, Nat.zero_add]
      exact hs s hr'
    refine ⟨⟨t, ?_⟩,hd⟩
    intro n hn
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
    change row a (t+j) 0 ≤ 1
    rw [add_row]
    exact collapse_bound _ 1 hbin j 0

theorem late_least_period (p q : Nat) (hp : 4 ≤ p) (hq : 0 < q)
    (h : Period (late p) q) : p ≤ q := by
  by_cases he : p ≤ q
  · exact he
  have e := h (p-1-q)
  rw [show p-1-q+q = p-1 by omega] at e
  have h3 : late p (p-1) = 3 := by
    simp [late, Nat.mod_eq_of_lt (show p-1 < p by omega)]
  rw [h3] at e
  unfold late at e
  rw [Nat.mod_eq_of_lt (show p-1-q < p by omega)] at e
  split at e
  · omega
  · split at e <;> omega

end Gilbreath
