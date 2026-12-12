import CoreG

namespace Gilbreath

/-- Every length-(n+1) factor repeats with starting position in [j, j+R n]. -/
def Repeats (a : Seq) (R : Nat → Nat) : Prop :=
  ∀ n i j : Nat, ∃ s, s ≤ R n ∧ ∀ k, k ≤ n → a (i+k) = a (j+s+k)

def Scaled (a : Seq) (d : Nat) : Prop := ∀ i, a i = 0 ∨ a i = d

def budget (R : Nat → Nat) (m n : Nat) : Nat :=
  Nat.rec n (fun _ t => t + R t) m

theorem block_eq (a : Seq) (n i j : Nat)
    (h : ∀ k, k ≤ n → a (i+k) = a (j+k)) : row a n i = row a n j := by
  induction n generalizing i j with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ n ih =>
    rw [step, step, ih i j (fun k hk => h k (by omega))]
    have he : row a n (i+1) = row a n (j+1) := by
      apply ih
      intro k hk
      rw [Nat.add_right_comm i 1, Nat.add_right_comm j 1]
      exact h (k+1) (by omega)
    rw [he]

theorem scaled_rows (a : Seq) (d : Nat) (h : Scaled a d) (n : Nat) :
    Scaled (row a n) d := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro i
    have hl := ih i
    have hr := ih (i+1)
    rw [step]
    unfold gap
    omega

theorem collapse_bound (a : Seq) (M : Nat) (b : ∀ i, a i ≤ M) (n i : Nat) :
    row a n i ≤ M := by
  induction n generalizing i with
  | zero => exact b i
  | succ n ih =>
    have hl := ih i
    have hr := ih (i+1)
    rw [step]
    unfold gap
    omega

/-- A consecutive block of extreme gaps containing a maximal gap
forces all of its parents to be extreme, including a maximal one. -/
theorem scaled_parents (a : Seq) (M i n : Nat) (b : ∀ j, a j ≤ M)
    (hs : ∀ k, k ≤ n → gap (a (i+k)) (a (i+k+1)) = 0 ∨
      gap (a (i+k)) (a (i+k+1)) = M)
    (hm : ∃ k, k ≤ n ∧ gap (a (i+k)) (a (i+k+1)) = M) :
    (∀ k, k ≤ n+1 → a (i+k) = 0 ∨ a (i+k) = M) ∧
    (∃ k, k ≤ n+1 ∧ a (i+k) = M) := by
  let P := fun k => a (i+k) = 0 ∨ a (i+k) = M
  have link : ∀ k, k ≤ n → (P k ↔ P (k+1)) := by
    intro k hk
    have hl := b (i+k)
    have hr := b (i+k+1)
    have hd := hs k hk
    unfold gap at hd
    change a (i+k) = 0 ∨ a (i+k) = M ↔ a (i+k+1) = 0 ∨ a (i+k+1) = M
    omega
  have chain : ∀ k, k ≤ n+1 → (P k ↔ P 0) := by
    intro k hk
    induction k with
    | zero => exact Iff.rfl
    | succ k ih => exact (link k (by omega)).symm.trans (ih (by omega))
  obtain ⟨w, hw, hd⟩ := hm
  have hl := b (i+w)
  have hr := b (i+w+1)
  unfold gap at hd
  have hp : P w := by unfold P; omega
  refine ⟨fun k hk => (chain k hk).mpr ((chain w (by omega)).mp hp), ?_⟩
  by_cases he : a (i+w) = M
  · exact ⟨w, by omega, he⟩
  · exact ⟨w+1, by omega, show a (i+w+1) = M by omega⟩

theorem scaled_cone (a : Seq) (M : Nat) (b : ∀ j, a j ≤ M) (t i : Nat)
    (hm : row a t i = M) : ∀ k, k ≤ t → a (i+k) = 0 ∨ a (i+k) = M := by
  have descend : ∀ u n : Nat,
      (∀ k, k ≤ n → row a u (i+k) = 0 ∨ row a u (i+k) = M) →
      (∃ k, k ≤ n ∧ row a u (i+k) = M) →
      ∀ k, k ≤ n+u → a (i+k) = 0 ∨ a (i+k) = M := by
    intro u
    induction u with
    | zero => exact fun _ hs _ => hs
    | succ u ih =>
      intro n hs hw k hk
      have hp := scaled_parents (row a u) M i n (collapse_bound a M b u) hs hw
      exact ih (n+1) hp.1 hp.2 k (by omega)
  intro k hk
  apply descend t 0 _ ⟨0, Nat.zero_le _, hm⟩ k (by omega)
  intro z hz
  have : z = 0 := by omega
  subst z
  exact Or.inr hm

/-- If a bounded row contains an interior value, its bound drops
everywhere after at most one return window. -/
theorem collapse_drop (a : Seq) (R : Nat → Nat) (m t : Nat) (h : Repeats a R)
    (b : ∀ i, row a t i ≤ m+1) (hi : ¬ Scaled (row a t) (m+1)) :
    ∀ j, row a (t + R t) j ≤ m := by
  unfold Scaled at hi
  obtain ⟨i, hi⟩ := Classical.not_forall.mp hi
  intro j
  rw [add_row]
  have hb := collapse_bound (row a t) (m+1) b (R t) j
  suffices hn : row (row a t) (R t) j ≠ m+1 by omega
  intro he
  obtain ⟨s, hs, heq⟩ := h t i j
  apply hi
  rw [block_eq a t i (j+s) heq]
  exact scaled_cone (row a t) (m+1) b (R t) j he s hs

theorem budget_ge (R : Nat → Nat) (m n : Nat) : n ≤ budget R m n := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ m ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem budget_shift (R : Nat → Nat) (m n : Nat) :
    budget R (m+1) n = budget R m (n + R n) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change budget R (m+1) n + R (budget R (m+1) n) =
      budget R m (n + R n) + R (budget R m (n + R n))
    rw [ih]

theorem collapse_from (a : Seq) (R : Nat → Nat) (M t : Nat) (h : Repeats a R)
    (b : ∀ i, row a t i ≤ M) : ∃ d, Scaled (row a (budget R M t)) d := by
  induction M generalizing t with
  | zero => exact ⟨0, fun i => Or.inl (Nat.eq_zero_of_le_zero (b i))⟩
  | succ m ih =>
    by_cases hs : Scaled (row a t) (m+1)
    · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (budget_ge R (m+1) t)
      rw [hk, add_row]
      exact ⟨m+1, scaled_rows (row a t) (m+1) hs k⟩
    · rw [budget_shift]
      exact ih (t + R t) (collapse_drop a R m t h b hs)

theorem collapse (a : Seq) (R : Nat → Nat) (M : Nat) (h : Repeats a R)
    (b : ∀ i, a i ≤ M) : ∃ d, Scaled (row a (budget R M 0)) d :=
  collapse_from a R M 0 h b

/-- Stop the descent at bound one, where the row is already binary. -/
theorem collapse_sharp (a : Seq) (R : Nat → Nat) (m : Nat) (h : Repeats a R)
    (b : ∀ i, a i ≤ m+1) : ∃ d, Scaled (row a (budget R m 0)) d := by
  have aux : ∀ u t : Nat, (∀ i, row a t i ≤ u+1) →
      ∃ d, Scaled (row a (budget R u t)) d := by
    intro u
    induction u with
    | zero =>
      intro t hb
      refine ⟨1, fun i => ?_⟩
      change row a t i = 0 ∨ row a t i = 1
      have := hb i
      omega
    | succ u ih =>
      intro t hb
      by_cases hs : Scaled (row a t) (u+1+1)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (budget_ge R (u+1) t)
        rw [hk, add_row]
        exact ⟨u+1+1, scaled_rows (row a t) (u+1+1) hs k⟩
      · rw [budget_shift]
        exact ih (t + R t) (collapse_drop a R (u+1) t h hb hs)
  exact aux m 0 b

def Period (a : Seq) (p : Nat) : Prop := ∀ i, a (i+p) = a i

theorem period_mod_offset (a : Seq) (p : Nat) (h : Period a p) (i k : Nat) :
    a (i+k) = a (i%p+k) := by
  have aux : ∀ t, a (i%p + p*t + k) = a (i%p+k) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_right_comm _ p k, h, ih]
  simpa only [Nat.mod_add_div] using aux (i/p)

theorem periodic_repeats (a : Seq) (p : Nat) (hp : 0 < p) (h : Period a p) :
    Repeats a (fun _ => p-1) := by
  intro _ i j
  have hi := Nat.mod_lt i hp
  have hj := Nat.mod_lt j hp
  by_cases hle : j%p ≤ i%p
  · refine ⟨i%p - j%p, show i%p - j%p ≤ p-1 by omega, fun k _ => ?_⟩
    rw [period_mod_offset a p h i k, Nat.add_assoc j, period_mod_offset a p h j]
    congr 1
    omega
  · refine ⟨i%p + p - j%p, show i%p + p - j%p ≤ p-1 by omega, fun k _ => ?_⟩
    rw [period_mod_offset a p h i k, Nat.add_assoc j, period_mod_offset a p h j]
    rw [show j%p + (i%p + p - j%p + k) = i%p + k + p by omega, h]

theorem budget_const (r m : Nat) : budget (fun _ => r) m 0 = m*r := by
  induction m with
  | zero => exact (Nat.zero_mul r).symm
  | succ m ih =>
    change budget (fun _ => r) m 0 + r = (m+1)*r
    rw [ih, Nat.succ_mul]

end Gilbreath
