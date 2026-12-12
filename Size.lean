import Testing

namespace Gilbreath

/-- Tests grouped by the parity of the first letter, with that letter removed. -/
def branch (ts : List (List Nat)) (b : Nat) : List (List Nat) :=
  (ts.filter (fun v => v.headD 0 % 2 == b)).map List.tail

theorem branch_count (ts : List (List Nat)) :
    (branch ts 0).length + (branch ts 1).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons v vs ih =>
    have hp : v.head?.getD 0 % 2 = 0 ∨ v.head?.getD 0 % 2 = 1 := by omega
    unfold branch at *
    rcases hp with hp | hp <;> simp [hp] at * <;> omega

theorem branch_covers (ts : List (List Nat)) (k b : Nat) (hb : b ≤ 1)
    (h : Covers (k+1) (fun w => w ∈ ts)) :
    Covers k (fun w => w ∈ branch ts b) := by
  intro w hw
  obtain ⟨v, hv, hm, he⟩ := h (b::w) (by simp [hw])
  cases v with
  | nil => simp at hv
  | cons x xs =>
    have hh : x % 2 = b % 2 ∧ bits xs = bits w := by simpa [bits] using he
    refine ⟨xs, by simpa using hv, ?_, hh.2⟩
    apply List.mem_map.mpr
    refine ⟨x::xs, List.mem_filter.mpr ⟨hm, ?_⟩, rfl⟩
    change (x % 2 == b) = true
    exact beq_iff_eq.mpr (hh.1.trans (Nat.mod_eq_of_lt (by omega)))

theorem cover_size (k : Nat) (ts : List (List Nat))
    (h : Covers k (fun w => w ∈ ts)) : 2^k ≤ ts.length := by
  induction k generalizing ts with
  | zero =>
    obtain ⟨v, _, hm, _⟩ := h [] rfl
    cases ts with
    | nil => simp at hm
    | cons x xs => simp
  | succ k ih =>
    have h₀ := ih _ (branch_covers ts k 0 (by decide) h)
    have h₁ := ih _ (branch_covers ts k 1 (by decide) h)
    rw [Nat.pow_succ, Nat.mul_two, ← branch_count ts]
    exact Nat.add_le_add h₀ h₁

/-- The complete binary suite in lexicographic order. -/
def suite : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (suite k).map (List.cons 0) ++ (suite k).map (List.cons 1)

theorem suite_size (k : Nat) : (suite k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [suite, ih, Nat.pow_succ, Nat.mul_two]

theorem suite_mem (k : Nat) (v : List Nat) :
    v ∈ suite k ↔ v.length = k ∧ ∀ x ∈ v, x ≤ 1 := by
  induction k generalizing v with
  | zero => cases v <;> simp [suite]
  | succ k ih =>
    cases v with
    | nil => simp [suite]
    | cons x xs =>
      simp [suite, ih]
      grind

theorem suite_covers (k : Nat) : Covers k (fun w => w ∈ suite k) := by
  intro w hw
  have hl : (bits w).length = k := by simp [bits, hw]
  refine ⟨bits w, hl, (suite_mem k _).mpr ⟨hl,?_⟩, ?_⟩
  · intro x hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    omega
  · simp [bits, List.map_map, Function.comp_def]

theorem test_lower_bound (k : Nat) (hk : 0 < k) (ts : List (List Nat))
    (h : ∀ a : Seq, ¬ Dyadic a → Passes a k (fun w => w ∈ ts) → Robust a k) :
    2^k ≤ ts.length :=
  cover_size k ts ((optimal_tests k hk _).mp h)

theorem test_attainment (k : Nat) (hk : 0 < k) :
    (suite k).length = 2^k ∧
    ∀ a : Seq, ¬ Dyadic a → Passes a k (fun w => w ∈ suite k) → Robust a k :=
  ⟨suite_size k, (optimal_tests k hk _).mpr (suite_covers k)⟩

end Gilbreath
