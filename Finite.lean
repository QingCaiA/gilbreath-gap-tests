import Collapse
import Ordinary

namespace Gilbreath

def Screen (a : Seq) (t : Nat) : Prop :=
  a 0 = 0 ∧ ∀ n, n ≤ t → row a n 0 ≤ 1

theorem screen_shorten (a : Seq) (s t : Nat) (hst : s ≤ t) (h : Screen a t) :
    Screen a s :=
  ⟨h.1, fun n hn => h.2 n (Nat.le_trans hn hst)⟩

theorem screen_of_full (a : Seq) (t : Nat) (h : Full a) : Screen a t := by
  obtain ⟨hz, hb⟩ := (full_iff a).mp h
  exact ⟨hz, fun n _ => hb n⟩

theorem full_of_screen_binary (a : Seq) (s t : Nat) (hst : t ≤ s+1)
    (h : Screen a s) (hb : Binary (row a t)) : Full a := by
  apply (full_iff a).mpr
  refine ⟨h.1, fun n => ?_⟩
  by_cases hn : n ≤ s
  · exact h.2 n hn
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show t ≤ n by omega)
    rw [hk, add_row]
    exact collapse_bound (row a t) 1 hb k 0

/-- A finite zero segment down the left edge fills its entire triangle. -/
theorem screen_zero_triangle (a : Seq) (r : Nat) (h : ∀ n, n ≤ r → row a n 0 = 0) :
    ∀ i n, i+n ≤ r → row a n i = 0 := by
  intro i
  induction i with
  | zero => exact fun n hn => h n (by omega)
  | succ i ih =>
    intro n hn
    have hd := ih (n+1) (by omega)
    rw [step, ih n (by omega)] at hd
    simpa [gap] using hd

theorem screen_scaled_zero (a : Seq) (d t r : Nat) (hd : 2 ≤ d)
    (hs : Scaled (row a t) d) (h : Screen a (t+r)) :
    ∀ i, i ≤ r → row a t i = 0 := by
  have hz : ∀ n, n ≤ r → row (row a t) n 0 = 0 := by
    intro n hn
    have hb := h.2 (t+n) (by omega)
    rw [add_row] at hb
    have he := scaled_rows (row a t) d hs n 0
    omega
  exact fun i hi => screen_zero_triangle (row a t) r hz i 0 hi

/-- A successful screen through one return window rules out getting
stuck at a scale above one, even when no interior symbol occurs. -/
theorem screen_drop (a : Seq) (R : Nat → Nat) (m t : Nat) (hr : Repeats a R)
    (hm : 1 ≤ m) (hb : ∀ i, row a t i ≤ m+1) (h : Screen a (t + R t)) :
    ∀ i, row a (t + R t) i ≤ m := by
  by_cases hs : Scaled (row a t) (m+1)
  · have hz := screen_scaled_zero a (m+1) t (R t) (by omega) hs h
    have bound : ∀ i, row a t i ≤ m := by
      intro i
      obtain ⟨s, hsr, he⟩ := hr t i 0
      rw [block_eq a t i (0+s) he, Nat.zero_add, hz s hsr]
      exact Nat.zero_le _
    rw [add_row]
    exact collapse_bound (row a t) m bound (R t)
  · exact collapse_drop a R m t hr hb hs

theorem screen_descent (a : Seq) (R : Nat → Nat) (m k t : Nat) (hr : Repeats a R)
    (hm : 1 ≤ m) (hb : ∀ i, row a t i ≤ m+k) (h : Screen a (budget R k t)) :
    ∀ i, row a (budget R k t) i ≤ m := by
  induction k generalizing t with
  | zero => exact hb
  | succ k ih =>
    rw [budget_shift] at h ⊢
    have h₀ := screen_shorten a _ _ (budget_ge R k (t + R t)) h
    exact ih (t + R t) (screen_drop a R (m+k) t hr (by omega) hb h₀) h

theorem screen_binary (a : Seq) (R : Nat → Nat) (m : Nat) (hr : Repeats a R)
    (hb : ∀ i, a i ≤ m+1) (h : Screen a (budget R m 0)) :
    Binary (row a (budget R m 0)) := by
  apply screen_descent a R 1 m 0 hr (Nat.le_refl 1) _ h
  rw [row_zero, Nat.add_comm 1]
  exact hb

theorem finite_test (a : Seq) (R : Nat → Nat) (m : Nat) (hr : Repeats a R)
    (hb : ∀ i, a i ≤ m+1) : Full a ↔ Screen a (budget R m 0) := by
  refine ⟨screen_of_full a _, fun h => ?_⟩
  exact full_of_screen_binary a _ _ (Nat.le_succ _) h (screen_binary a R m hr hb h)

theorem periodic_test (a : Seq) (p m : Nat) (hp : 0 < p) (h : Period a p)
    (hb : ∀ i, a i ≤ m+1) : Full a ↔ Screen a (m*(p-1)) := by
  rw [← budget_const]
  exact finite_test a _ m (periodic_repeats a p hp h) hb

/-- A cyclic row of positive depth cannot have just one nonzero entry
in a period. If its first p-1 differences vanish, the parent is constant. -/
theorem screen_ring_zero (a : Seq) (p t : Nat) (hp : 2 ≤ p) (ht : 0 < t)
    (h : Period a p) (hz : ∀ i, i ≤ p-2 → row a t i = 0) :
    ∀ i, row a t i = 0 := by
  cases t with
  | zero => omega
  | succ t =>
    have hper : Period (row a t) p := by
      intro i
      apply block_eq
      intro k _
      rw [Nat.add_right_comm i p k, h]
    have hfirst : ∀ i, i < p → row a t i = row a t 0 := by
      intro i hi
      induction i with
      | zero => rfl
      | succ i ih =>
        have hd := hz i (by omega)
        rw [step] at hd
        unfold gap at hd
        have := ih (by omega)
        omega
    have hc : ∀ i, row a t i = row a t 0 := by
      intro i
      exact (period_mod_offset (row a t) p hper i 0).trans
        (hfirst (i%p) (Nat.mod_lt i (by omega)))
    intro i
    rw [step, hc i, hc (i+1)]
    simp [gap]

/-- When at least two drops are budgeted, the final observation can
be omitted. The last scale-two check occurs at positive depth. -/
theorem periodic_trim (a : Seq) (p m : Nat) (hp : 2 ≤ p) (hm : 2 ≤ m)
    (h : Period a p) (hb : ∀ i, a i ≤ m+1) :
    Full a ↔ Screen a (m*(p-1)-1) := by
  refine ⟨screen_of_full a _, fun hs => ?_⟩
  have hr := periodic_repeats a p (by omega) h
  let t := (m-1)*(p-1)
  have ht : 0 < t := Nat.mul_pos (by omega) (by omega)
  have he : m*(p-1) = t+(p-1) := by
    calc
      m*(p-1) = (m-1+1)*(p-1) := congrArg (fun x => x*(p-1)) (by omega)
      _ = t+(p-1) := Nat.succ_mul _ _
  have hs' : Screen a (t+(p-2)) := screen_shorten a _ _ (by omega) hs
  have bound : ∀ i, row a t i ≤ 2 := by
    unfold t
    rw [← budget_const]
    apply screen_descent a _ 2 (m-1) 0 hr (by omega)
    · intro i
      rw [row_zero]
      have := hb i
      omega
    · rw [budget_const]
      exact screen_shorten a t _ (by omega) hs
  by_cases hsc : Scaled (row a t) 2
  · have hz := screen_scaled_zero a 2 t (p-2) (by omega) hsc hs'
    have hall := screen_ring_zero a p t hp ht h hz
    apply full_of_screen_binary a _ t (by omega) hs
    intro i
    rw [hall i]
    omega
  · apply full_of_screen_binary a _ (t+(p-1)) (by omega) hs
    exact collapse_drop a (fun _ => p-1) 1 t hr bound hsc

theorem three_test (a : Seq) (p : Nat) (hp : 2 ≤ p) (h : Period a p)
    (hb : ∀ i, a i ≤ 3) : Full a ↔ Screen a (2*p-3) := by
  rw [show 2*p-3 = 2*(p-1)-1 by omega]
  exact periodic_trim a p 2 hp (Nat.le_refl 2) h hb

end Gilbreath
