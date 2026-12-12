import Finite

namespace Gilbreath

theorem ring_gap_mod (x y d : Nat) (hb : gap x y ≤ d) :
    (gap x y = 0 ∨ gap x y = d) ↔ x % d = y % d := by
  constructor
  · intro he
    unfold gap at he
    have cases' : x = y ∨ x = y+d ∨ y = x+d := by omega
    rcases cases' with rfl | h | h
    · rfl
    · rw [h, Nat.add_mod_right]
    · rw [h, Nat.add_mod_right]
  · intro he
    by_cases h : gap x y = d
    · exact Or.inr h
    left
    have hz : gap x y % d = 0 := by
      rw [gap, Nat.add_mod, Nat.sub_mod_eq_zero_of_mod_eq he,
        Nat.sub_mod_eq_zero_of_mod_eq he.symm]
      simp
    rwa [Nat.mod_eq_of_lt (show gap x y < d by omega)] at hz

/-- A positive-depth period cannot contain exactly one interior
symbol. The other p-1 edges make all parent entries congruent mod d. -/
theorem ring_extreme (a : Seq) (p t d j : Nat) (hp : 2 ≤ p) (ht : 0 < t)
    (h : Period a p) (hb : ∀ i, row a t i ≤ d)
    (he : ∀ k, k ≤ p-2 → row a t (j+k) = 0 ∨ row a t (j+k) = d) :
    Scaled (row a t) d := by
  cases t with
  | zero => omega
  | succ t =>
    have hper : Period (row a t) p := by
      intro i
      apply block_eq
      intro k _
      rw [Nat.add_right_comm i p k, h]
    have chain : ∀ k, k < p → row a t (j+k) % d = row a t j % d := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        have hl := (ring_gap_mod _ _ d (hb (j+k))).mp (he k (by omega))
        exact hl.symm.trans (ih (by omega))
    have next : ∀ i, row a t (j+i) % d = row a t j % d := by
      intro i
      rw [Nat.add_comm j i, period_mod_offset (row a t) p hper i j,
        Nat.add_comm (i%p) j]
      exact chain (i%p) (Nat.mod_lt i (by omega))
    have hall : ∀ i, row a t i % d = row a t j % d := by
      intro i
      have hj : j ≤ p*j + i :=
        Nat.le_trans (Nat.le_mul_of_pos_left j (by omega)) (Nat.le_add_right _ i)
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hj
      have hh := next s
      rw [← hs, period_mod_offset (row a t) p hper (p*j) i,
        Nat.mul_mod_right, Nat.zero_add] at hh
      exact hh
    intro i
    exact (ring_gap_mod _ _ d (hb i)).mpr ((hall i).trans (hall (i+1)).symm)

theorem ring_drop (a : Seq) (p t m : Nat) (hp : 2 ≤ p) (ht : 0 < t)
    (h : Period a p) (hb : ∀ i, row a t i ≤ m+1)
    (hi : ¬ Scaled (row a t) (m+1)) :
    ∀ i, row a (t + (p-2)) i ≤ m := by
  rw [add_row]
  intro i
  have bound := collapse_bound (row a t) (m+1) hb (p-2) i
  suffices hn : row (row a t) (p-2) i ≠ m+1 by omega
  intro he
  exact hi (ring_extreme a p t (m+1) i hp ht h hb
    (scaled_cone (row a t) (m+1) hb (p-2) i he))

theorem ring_screen_drop (a : Seq) (p t m : Nat) (hp : 2 ≤ p) (ht : 0 < t)
    (hm : 1 ≤ m) (h : Period a p) (hb : ∀ i, row a t i ≤ m+1)
    (hs : Screen a (t + (p-2))) : ∀ i, row a (t + (p-2)) i ≤ m := by
  by_cases he : Scaled (row a t) (m+1)
  · have hz := screen_scaled_zero a (m+1) t (p-2) (by omega) he hs
    have hall := screen_ring_zero a p t hp ht h hz
    rw [add_row]
    exact collapse_bound (row a t) m (fun i => by rw [hall i]; omega) (p-2)
  · exact ring_drop a p t m hp ht h hb he

theorem ring_descent (a : Seq) (p k t : Nat) (hp : 2 ≤ p) (ht : 0 < t)
    (h : Period a p) (hb : ∀ i, row a t i ≤ k+1)
    (hs : Screen a (t + k*(p-2))) : Binary (row a (t + k*(p-2))) := by
  induction k generalizing t with
  | zero =>
    rw [Nat.zero_mul, Nat.add_zero]
    exact hb
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm (k*(p-2)), ← Nat.add_assoc] at hs ⊢
    have hs' := screen_shorten a (t+(p-2)) _ (by omega) hs
    exact ih (t+(p-2)) (by omega) (ring_screen_drop a p t (k+1) hp ht
      (by omega) h hb hs') hs

theorem ring_binary (a : Seq) (p m : Nat) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (h : Period a p) (hb : ∀ i, a i ≤ m+1)
    (hs : Screen a ((p-1) + (m-1)*(p-2))) :
    Binary (row a ((p-1) + (m-1)*(p-2))) := by
  have hr := periodic_repeats a p (by omega) h
  have hs' := screen_shorten a (0+(p-1)) _ (by omega) hs
  have hfirst := screen_drop a (fun _ => p-1) m 0 hr hm hb hs'
  change ∀ i, row a (0+(p-1)) i ≤ m at hfirst
  rw [Nat.zero_add] at hfirst
  apply ring_descent a p (m-1) (p-1) hp (by omega) h _ hs
  rw [Nat.sub_add_cancel hm]
  exact hfirst

theorem ring_test (a : Seq) (p m : Nat) (hp : 2 ≤ p) (hm : 1 ≤ m)
    (h : Period a p) (hb : ∀ i, a i ≤ m+1) :
    Full a ↔ Screen a ((p-1) + (m-1)*(p-2)) := by
  refine ⟨screen_of_full a _, fun hs => ?_⟩
  exact full_of_screen_binary a _ _ (Nat.le_succ _) hs (ring_binary a p m hp hm h hb hs)

end Gilbreath
