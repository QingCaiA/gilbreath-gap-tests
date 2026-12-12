import ParityG
namespace Gilbreath

def col (a : Seq) : Seq := fun n => row a n 0
def Runs (x y : Seq) : Prop := ∀ n, x (n+1) = gap (x n) (y n)
def Small (x : Seq) : Prop := Eventually fun n => x n ≤ 1

def extend (a : Seq) : List Nat → Seq
  | [] => a
  | b :: bs => put b (extend a bs)

theorem put_shift (b : Nat) (a : Seq) (n i : Nat) :
    row (put b a) n (i+1) = row a n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [step, ih, ih, step]

theorem put_runs (b : Nat) (a : Seq) : Runs (col (put b a)) (col a) := by
  intro n
  unfold col
  rw [step, put_shift]

theorem live_left {x y : Seq} (r : Runs x y) (h : Live y) : Live x := by
  intro N
  obtain ⟨n, hn, hy⟩ := h N
  by_cases hx : x n = 0
  · refine ⟨n+1, by omega, ?_⟩
    rw [r n, hx]
    simpa [gap] using hy
  · exact ⟨n, hn, hx⟩

theorem run_bound {x y : Seq} (r : Runs x y) (m N : Nat)
    (h : ∀ n, N ≤ n → y n ≤ m) (hy : Live y) : Eventually (fun n => x n ≤ m) := by
  suffices drop : ∀ d t : Nat, N ≤ t → x t ≤ d →
      ∃ T, N ≤ T ∧ x T ≤ m by
    obtain ⟨T, ht, hb⟩ := drop (x N) N (Nat.le_refl _) (Nat.le_refl _)
    refine ⟨T, fun n hn => ?_⟩
    induction hn with
    | refl => exact hb
    | @step n hn ih =>
      have hh := h n (Nat.le_trans ht hn)
      change x (n+1) ≤ m
      rw [r n]
      unfold gap
      omega
  intro d
  induction d with
  | zero => exact fun t ht hb => ⟨t, ht, by omega⟩
  | succ d ih =>
    intro t ht hb
    by_cases hd : d < m
    · exact ⟨t, ht, by omega⟩
    obtain ⟨n, hn, hy'⟩ := hy t
    have h' : x n ≤ d+1 := by
      clear hy'
      induction hn with
      | refl => exact hb
      | @step n hn ih' =>
        have hh := h n (Nat.le_trans ht hn)
        rw [r n]
        unfold gap
        omega
    apply ih (n+1) (by omega)
    have hh := h n (by omega)
    rw [r n]
    unfold gap
    omega

theorem put_good (a : Seq) (b : Nat) (h : Good a) (hh : Active a) :
    Good (put b a) ∧ Active (put b a) := by
  obtain ⟨N, hN⟩ := h
  exact ⟨run_bound (put_runs b a) 1 N hN hh, live_left (put_runs b a) hh⟩

theorem extend_good (a : Seq) (h : Good a) (hh : Active a) (xs : List Nat) :
    Good (extend a xs) ∧ Active (extend a xs) := by
  induction xs with
  | nil => exact ⟨h, hh⟩
  | cons b bs ih => exact put_good _ b ih.1 ih.2

theorem parity_lock {x z y : Seq} (r : Runs x y) (s : Runs z y) (n : Nat) :
    (x n % 2 = z n % 2) ↔ (x 0 % 2 = z 0 % 2) := by
  induction n with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [r n, s n, gap_parity, gap_parity, ← ih]
    omega

theorem pull_pair {x z y : Seq} (r : Runs x y) (s : Runs z y)
    (h : x 0 % 2 ≠ z 0 % 2) (hx : Small x) (hz : Small z) : Small y := by
  obtain ⟨N,hN⟩ := hx
  obtain ⟨M,hM⟩ := hz
  refine ⟨N+M, fun n hn => ?_⟩
  have he : x n % 2 ≠ z n % 2 := fun hh => h ((parity_lock r s n).mp hh)
  have h₁ := hN n (by omega)
  have h₂ := hM n (by omega)
  have h₃ := hN (n+1) (by omega)
  have h₄ := hM (n+1) (by omega)
  change x (n+1) ≤ 1 at h₃
  change z (n+1) ≤ 1 at h₄
  rw [r n] at h₃
  rw [s n] at h₄
  unfold gap at h₃ h₄
  omega

theorem good_of_pair (a : Seq) (h : Good (put 0 a)) (g : Good (put 1 a)) : Good a :=
  pull_pair (put_runs 0 a) (put_runs 1 a) (by change 0 % 2 ≠ 1 % 2; decide) h g

end Gilbreath
