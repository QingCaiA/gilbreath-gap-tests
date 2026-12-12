import CoreG

namespace Gilbreath

theorem gap_parity (x y : Nat) : gap x y % 2 = (x + y) % 2 := by
  unfold gap
  omega

/-- Iterated absolute differences at a power of two depend modulo two
only on the two endpoints. -/
theorem row_pow_parity (a : Seq) (r i : Nat) :
    row a (2^r) i % 2 = (a i + a (i + 2^r)) % 2 := by
  induction r generalizing a i with
  | zero => exact gap_parity (a i) (a (i+1))
  | succ r ih =>
    rw [Nat.pow_succ, Nat.mul_two, add_row, ih (row a (2^r)) i]
    have h₁ := ih a i
    have h₂ := ih a (i + 2^r)
    rw [Nat.add_assoc i] at h₂
    omega

/-- A zero column from a fixed depth forces all columns to its right
to vanish from the same depth. -/
theorem zero_from_left (a : Seq) (N : Nat) (h : ∀ n, N ≤ n → row a n 0 = 0) :
    ∀ i n, N ≤ n → row a n i = 0 := by
  intro i
  induction i with
  | zero => exact h
  | succ i ih =>
    intro n hn
    have hs := ih (n+1) (Nat.le.step hn)
    rw [step, ih n hn] at hs
    simpa [gap] using hs

theorem dyadic_of_inactive (a : Seq) (h : ¬ Active a) : Dyadic a := by
  unfold Active Live at h
  obtain ⟨N, hN⟩ := Classical.not_forall.mp h
  have hz : ∀ n, N ≤ n → row a n 0 = 0 := by
    intro n hn
    exact Classical.byContradiction fun hne => hN ⟨n, hn, hne⟩
  refine ⟨N, fun i => ?_⟩
  have hp := row_pow_parity a N i
  rw [zero_from_left a N hz i (2^N) (Nat.le_of_lt Nat.lt_two_pow_self)] at hp
  omega

theorem even_of_dyadic (a : Seq) (r : Nat) (h : ∀ i, a (i + 2^r) % 2 = a i % 2) :
    ∀ n, 2^r ≤ n → ∀ i, row a n i % 2 = 0 := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  induction d with
  | zero =>
    intro i
    rw [Nat.add_zero, row_pow_parity]
    have := h i
    omega
  | succ d ih =>
    intro i
    rw [← Nat.add_assoc, step, gap_parity]
    have h₁ := ih (by omega) i
    have h₂ := ih (by omega) (i+1)
    omega

theorem active_iff (a : Seq) (h : Good a) : Active a ↔ ¬ Dyadic a := by
  constructor
  · rintro ha ⟨r, hr⟩
    obtain ⟨N, hN⟩ := h
    obtain ⟨n, hn, hne⟩ := ha (max N (2^r))
    have hb : row a n 0 ≤ 1 := hN n (by omega)
    have he := even_of_dyadic a r hr n (by omega) 0
    exact hne (show row a n 0 = 0 by omega)
  · exact fun hd => Classical.byContradiction fun ha => hd (dyadic_of_inactive a ha)

end Gilbreath
