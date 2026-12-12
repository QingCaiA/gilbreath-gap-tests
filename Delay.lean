import Collapse
import ParityG
import Ordinary

namespace Gilbreath

/-- One period ends in 1,3. All earlier entries are zero. -/
def late (p : Nat) (i : Nat) : Nat :=
  if i % p = p-1 then 3 else if i % p = p-2 then 1 else 0

def point (p : Nat) (i : Nat) : Nat := if i % p = p-1 then 1 else 0

theorem late_period (p : Nat) : Period (late p) p := by
  intro i
  simp [late]

theorem late_bound (p i : Nat) : late p i ≤ 3 := by
  unfold late
  split <;> first | decide | split <;> decide

theorem early_zeros (a : Seq) (L : Nat) (h : ∀ i, i < L → a i = 0)
    (n i : Nat) (hn : i+n ≤ L) : row a n i = a (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [step, ih i (by omega), ih (i+1) (by omega), h (i+n) (by omega),
      Nat.add_right_comm i 1 n]
    simp [gap, Nat.add_assoc]

theorem parity_match (a b : Seq) (he : ∀ i, a i % 2 = b i % 2) (n i : Nat) :
    row a n i % 2 = row b n i % 2 := by
  induction n generalizing i with
  | zero => exact he i
  | succ n ih =>
    rw [step, step, gap_parity, gap_parity]
    have h := ih i
    have h' := ih (i+1)
    omega

theorem late_mod (p : Nat) (hp : 2 ≤ p) (i : Nat) :
    late p i % 2 = row (point p) 1 i % 2 := by
  change late p i % 2 = gap (point p i) (point p (i+1)) % 2
  rw [gap_parity]
  unfold late point
  rw [Nat.add_mod i 1 p, Nat.mod_eq_of_lt (show 1 < p by omega)]
  have hm := Nat.mod_lt i (show 0 < p by omega)
  by_cases h : i % p = p-1
  · rw [show i % p + 1 = p by omega, Nat.mod_self]
    split <;> split <;> omega
  · rw [Nat.mod_eq_of_lt (show i % p + 1 < p by omega)]
    repeat split <;> try omega

theorem point_odd (p r : Nat) (hp : 2 ≤ p) (hr : p = 2^r) (i : Nat) :
    row (point p) (p-1) i % 2 = 1 := by
  induction i with
  | zero =>
    have h : ∀ j, j < p-1 → point p j = 0 := by
      intro j hj
      simp [point, Nat.mod_eq_of_lt (show j < p by omega), Nat.ne_of_lt hj]
    rw [early_zeros _ _ h _ _ (by omega), Nat.zero_add]
    simp [point, Nat.mod_eq_of_lt (show p-1 < p by omega)]
  | succ i ih =>
    have he : row (point p) p i % 2 = 0 := by
      have hh := row_pow_parity (point p) r i
      rw [← hr, show point p (i+p) = point p i by simp [point]] at hh
      omega
    have he' : row (point p) (p-1+1) i % 2 = 0 := by
      rw [show p-1+1 = p by omega, he]
    rw [step, gap_parity] at he'
    omega

theorem late_zero (p i : Nat) (h : i < p-2) : late p i = 0 := by
  simp [late, Nat.mod_eq_of_lt (show i < p by omega),
    show i ≠ p-1 by omega, Nat.ne_of_lt h]

theorem late_mid (p r : Nat) (hp : 2 ≤ p) (hr : p = 2^r) (i : Nat) (hi : i ≤ p-2) :
    row (late p) (p-2) i = 1 := by
  have parity := parity_match _ _ (late_mod p hp) (p-2) i
  rw [← add_row, show 1 + (p-2) = p-1 by omega, point_odd p r hp hr] at parity
  have hb := collapse_bound _ 3 (late_bound p) (p-2) i
  have hs : row (late p) (p-2) i ≠ 3 := by
    intro he
    have hc := scaled_cone _ 3 (late_bound p) (p-2) i he (p-2-i) (by omega)
    rw [show i+(p-2-i) = p-2 by omega] at hc
    simp [late, Nat.mod_eq_of_lt (show p-2 < p by omega), show p-2 ≠ p-1 by omega] at hc
  omega

theorem late_last (p : Nat) (hp : 2 ≤ p) (n : Nat) (hn : n ≤ p-2) :
    row (late p) n (p-1) = 3 := by
  induction n with
  | zero =>
    simp [row_zero, late, Nat.mod_eq_of_lt (show p-1 < p by omega)]
  | succ n ih =>
    have he : row (late p) n p = row (late p) n 0 := by
      apply block_eq
      intro i _
      rw [Nat.zero_add, Nat.add_comm, late_period p i]
    rw [step, ih (by omega), show p-1+1=p by omega, he,
      early_zeros _ _ (late_zero p) _ _ (by omega), late_zero _ _ (by omega)]
    rfl

theorem delayed_failure (p r : Nat) (hp : 4 ≤ p) (hr : p = 2^r) :
    (∀ n, n < 2*p-3 → row (late p) n 0 ≤ 1) ∧ row (late p) (2*p-3) 0 = 2 := by
  have h := late_mid p r (by omega) hr
  have h0 : ∀ i, i < p-2 → row (late p) (p-1) i = 0 := by
    intro i hi
    rw [show p-1=p-2+1 by omega, step, h i (by omega), h (i+1) (by omega)]
    rfl
  have he : row (late p) (p-1) (p-2) = 2 := by
    rw [show p-1=p-2+1 by omega, step, h _ (by omega), show p-2+1=p-1 by omega,
      late_last p (by omega) _ (by omega)]
    rfl
  constructor
  · intro n hn
    by_cases h' : n < p-2
    · rw [early_zeros _ _ (late_zero p) _ _ (by omega), late_zero _ _ (by omega)]
      omega
    by_cases eq : n = p-2
    · rw [eq, h 0 (by omega)]; omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show p-1 ≤ n by omega)
    rw [add_row, early_zeros _ _ h0 _ _ (by omega), h0 _ (by omega)]
    omega
  · rw [show 2*p-3=p-1+(p-2) by omega, add_row, early_zeros _ _ h0 _ _ (by omega),
      Nat.zero_add, he]

theorem late_ordinary (p r : Nat) (hp : 4 ≤ p) (hr : p = 2^r) :
    (∀ j, 1 ≤ j → j < 2*p-1 → row (numbers (late p)) j 0 = 1) ∧
    row (numbers (late p)) (2*p-1) 0 = 3 := by
  obtain ⟨hs,he⟩ := delayed_failure p r hp hr
  have h : ∀ n, n ≤ 2*p-3 → ordinaryEdge (late p) n = 1 := by
    intro n hn
    induction n with
    | zero => exact edge_zero _
    | succ n ih =>
      by_cases h0 : n = 0
      · rw [h0, edge_one, late_zero p 0 (by omega)]
      · exact (edge_pair _ n (by omega) (ih (by omega))).mpr (hs n (by omega))
  constructor
  · intro j hj hj'
    rw [show j = j-1+1 by omega]
    exact h (j-1) (by omega)
  · rw [show 2*p-1 = 2*p-3+1+1 by omega]
    change ordinaryEdge (late p) (2*p-3+1) = 3
    rw [edge_next _ _ (by omega), h _ (by omega), he]
    rfl

end Gilbreath
