import Delay
import Finite

namespace Gilbreath

/-- Every 2 has a strictly earlier 1. The all-zero word is allowed. -/
def Shield (b : Seq) : Prop := ∀ i, b i = 2 → ∃ j, j < i ∧ b j = 1

theorem binary_edge_iff (b : Seq) (hb : ∀ i, b i ≤ 2) :
    (∀ n, row b n 0 ≤ 1) ↔ Shield b := by
  constructor
  · intro he i hi
    apply Classical.byContradiction
    intro hn
    have hz : ∀ j, j ≤ i → b j = 0 := by
      intro j hj
      induction j using Nat.strongRecOn with
      | ind j ih =>
        have e := early_zeros b j (fun s hs => ih s hs (by omega)) j 0 (by omega)
        rw [Nat.zero_add] at e
        have h := he j
        have h1 : b j ≠ 1 := by
          intro hh
          by_cases hj' : j = i
          · rw [hj', hi] at hh
            contradiction
          · exact hn ⟨j, by omega, hh⟩
        omega
    have := hz i (Nat.le_refl _)
    omega
  · intro h n
    have top := collapse_bound b 2 hb n 0
    by_cases he : row b n 0 = 2
    · have hc : ∀ i, i ≤ n → b i = 0 ∨ b i = 2 := by
        intro i hi
        simpa using scaled_cone b 2 hb n 0 he i hi
      have hz : ∀ i, i ≤ n → b i = 0 := by
        intro i hi
        rcases hc i hi with hh | hh
        · exact hh
        · obtain ⟨j,hj,hj'⟩ := h i hh
          have := hc j (by omega)
          omega
      have e := early_zeros b n (fun i hi => hz i (by omega)) n 0 (by omega)
      rw [Nat.zero_add, hz n (Nat.le_refl _)] at e
      omega
    · omega

theorem ternary_row (a : Seq) (t : Nat) (hb : ∀ i, row a t i ≤ 2) :
    Full a ↔ a 0 = 0 ∧ (∀ n, n < t → row a n 0 ≤ 1) ∧ Shield (row a t) := by
  rw [full_iff, ← binary_edge_iff _ hb]
  constructor
  · rintro ⟨h0,h⟩
    exact ⟨h0,fun n _ => h n,fun n => by rw [← add_row]; exact h _⟩
  · rintro ⟨h0,hs,h⟩
    refine ⟨h0, fun n => ?_⟩
    by_cases hn : n < t
    · exact hs n hn
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ n by omega)
    rw [add_row]
    exact h s

theorem physical_gaps (a : Seq) (h0 : row (numbers a) 1 1 = 2)
    (hb : ∀ i, row (numbers a) 1 (i+1) ≤ 6) :
    Full a ↔ ∀ i, row (numbers a) 1 (i+1) = 6 →
      ∃ j, j < i ∧ row (numbers a) 1 (j+1) = 4 := by
  have h₀ := ordinary_gaps a 0
  change row (numbers a) 1 1 = 2*(a 0+1) at h₀
  have bound : ∀ i, a i ≤ 2 := by
    intro i
    have := hb i
    rw [ordinary_gaps] at this
    omega
  rw [full_iff, binary_edge_iff a bound]
  constructor
  · rintro ⟨_,h⟩ i hi
    rw [ordinary_gaps] at hi
    obtain ⟨j,hj,he⟩ := h i (by omega)
    exact ⟨j,hj,by rw [ordinary_gaps,he]⟩
  · intro h
    refine ⟨by omega, fun i hi => ?_⟩
    obtain ⟨j,hj,he⟩ := h i (by rw [ordinary_gaps,hi])
    rw [ordinary_gaps] at he
    exact ⟨j,hj,by omega⟩

theorem first_exception (a : Seq) (h0 : a 0 = 0) (hb : ∀ i, a i ≤ 2)
    (i : Nat) (hz : ∀ j, j < i → a j = 0) (hi : a i ≠ 0) :
    Full a ↔ a i = 1 := by
  rw [full_iff, binary_edge_iff a hb]
  constructor
  · rintro ⟨_,h⟩
    have := hb i
    by_cases he : a i = 2
    · obtain ⟨j,hj,hh⟩ := h i he
      rw [hz j hj] at hh
      contradiction
    · omega
  · intro he
    refine ⟨h0, fun j hj => ⟨i, ?_, he⟩⟩
    by_cases h : j < i
    · rw [hz j h] at hj
      contradiction
    · by_cases e : j = i
      · rw [e,he] at hj
        contradiction
      · omega

end Gilbreath
