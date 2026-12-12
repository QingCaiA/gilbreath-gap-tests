import CoreG

namespace Gilbreath

/-- Increasing input with first terms 2 and 3 and normalized gaps a. -/
def numbers (a : Seq) : Nat → Nat
  | 0 => 2
  | 1 => 3
  | n+2 => numbers a (n+1) + 2*(a n+1)

def Full (a : Seq) : Prop := ∀ n, row (numbers a) (n+1) 0 = 1

def Settles (a : Seq) : Prop :=
  Eventually (fun n => row (numbers a) (n+1) 0 = 1)

theorem numbers_next (a : Seq) (i : Nat) : numbers a i < numbers a (i+1) := by
  cases i with
  | zero => exact Nat.lt_succ_self 2
  | succ i =>
    rw [numbers.eq_3 a i]
    omega

theorem numbers_increasing (a : Seq) (i j : Nat) (h : i < j) : numbers a i < numbers a j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j
    · subst i
      exact numbers_next a j
    · exact Nat.lt_trans (ih (by omega)) (numbers_next a j)

theorem numbers_odd (a : Seq) (i : Nat) : numbers a (i+1) % 2 = 1 := by
  induction i with
  | zero => rw [numbers.eq_2]
  | succ i ih =>
    rw [numbers.eq_3 a i]
    omega

theorem ordinary_gaps (a : Seq) (i : Nat) :
    row (numbers a) 1 (i+1) = 2*(a i+1) := by
  rw [step, row_zero, numbers.eq_3 a i]
  unfold gap
  omega

theorem interior (a : Seq) (n i : Nat) :
    row (numbers a) (n+2) (i+1) = 2*row a (n+1) i := by
  induction n generalizing i with
  | zero =>
    rw [step, ordinary_gaps, ordinary_gaps, step, row_zero]
    unfold gap
    omega
  | succ n ih =>
    rw [step, ih i, ih (i+1), step a (n+1) i]
    unfold gap
    omega

def ordinaryEdge (a : Seq) (n : Nat) : Nat := row (numbers a) (n+1) 0

theorem edge_zero (a : Seq) : ordinaryEdge a 0 = 1 := rfl

theorem edge_one (a : Seq) : ordinaryEdge a 1 = 2*a 0 + 1 := by
  change gap (ordinaryEdge a 0) (row (numbers a) 1 (0+1)) = _
  rw [ordinary_gaps, edge_zero]
  unfold gap
  omega

theorem edge_next (a : Seq) (n : Nat) (hn : 1 ≤ n) :
    ordinaryEdge a (n+1) = gap (ordinaryEdge a n) (2*row a n 0) := by
  cases n with
  | zero => omega
  | succ n =>
    unfold ordinaryEdge
    rw [step, interior]

theorem edge_odd (a : Seq) (n : Nat) : ordinaryEdge a n % 2 = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    by_cases h : n = 0
    · rw [h, edge_one]
      omega
    · rw [edge_next a n (by omega)]
      unfold gap
      omega

theorem edge_pair (a : Seq) (n : Nat) (hn : 1 ≤ n) (h : ordinaryEdge a n = 1) :
    ordinaryEdge a (n+1) = 1 ↔ row a n 0 ≤ 1 := by
  rw [edge_next a n hn, h]
  unfold gap
  omega

theorem full_iff (a : Seq) : Full a ↔ a 0 = 0 ∧ ∀ n, row a n 0 ≤ 1 := by
  change (∀ n, ordinaryEdge a n = 1) ↔ _
  constructor
  · intro h
    have h0 : a 0 = 0 := by
      have h1 := h 1
      rw [edge_one] at h1
      omega
    refine ⟨h0, fun n => ?_⟩
    cases n with
    | zero => rw [row_zero, h0]; omega
    | succ n => exact (edge_pair a (n+1) (by omega) (h (n+1))).mp (h (n+2))
  · rintro ⟨h0, hb⟩ n
    induction n with
    | zero => exact edge_zero a
    | succ n ih =>
      by_cases he : n = 0
      · rw [he, edge_one, h0]
      · exact (edge_pair a n (by omega) ih).mpr (hb n)

theorem good_of_settles (a : Seq) (h : Settles a) : Good a := by
  obtain ⟨N, hN⟩ := h
  exact ⟨N+1, fun n hn => (edge_pair a n (by omega) (hN n (by omega))).mp (hN (n+1) (by omega))⟩

theorem edge_nonincrease (a : Seq) (N : Nat) (hN : 1 ≤ N)
    (h : ∀ n, N ≤ n → row a n 0 ≤ 1) (i j : Nat) (hi : N ≤ i) (hij : i ≤ j) :
    ordinaryEdge a j ≤ ordinaryEdge a i := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
      exact Nat.le_refl _
    · have hstep := ih (by omega)
      have hb := h j (by omega)
      have ho := edge_odd a j
      rw [edge_next a j (by omega)]
      unfold gap
      omega

theorem settles_of_good (a : Seq) (h : Good a) (ha : Active a) : Settles a := by
  obtain ⟨L, hL⟩ := h
  let N := L+1
  have hn : 1 ≤ N := Nat.succ_pos _
  have hb : ∀ n, N ≤ n → row a n 0 ≤ 1 := fun n h => hL n (by omega)
  have descent : ∀ k i, N ≤ i → ordinaryEdge a i ≤ k → Settles a := by
    intro k
    induction k with
    | zero =>
      intro i _ hi
      have := edge_odd a i
      omega
    | succ k ih =>
      intro i hi hk
      have bound := fun j hj => edge_nonincrease a N hn hb i j hi hj
      by_cases h1 : ordinaryEdge a i ≤ 1
      · refine ⟨i, fun j hj => ?_⟩
        change ordinaryEdge a j = 1
        have := bound j hj
        have ho := edge_odd a j
        omega
      · obtain ⟨j, hj, hy⟩ := ha i
        change row a j 0 ≠ 0 at hy
        have htop := bound j hj
        have hval := hb j (by omega)
        have ho := edge_odd a j
        apply ih (j+1) (by omega)
        rw [edge_next a j (by omega)]
        unfold gap
        omega
  exact descent (ordinaryEdge a N) N (Nat.le_refl _) (Nat.le_refl _)

end Gilbreath
