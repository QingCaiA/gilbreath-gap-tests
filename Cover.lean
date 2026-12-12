import Streams

namespace Gilbreath

def bits (xs : List Nat) : List Nat := xs.map (fun x => x % 2)

def Covers (k : Nat) (P : List Nat → Prop) : Prop :=
  ∀ w : List Nat, w.length = k →
    ∃ v : List Nat, v.length = k ∧ P v ∧ bits v = bits w

theorem cover_shift (a : Seq) (w : List Nat) (n : Nat) :
    row (extend a w) n w.length = row a n 0 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    change row (put b (extend a bs)) n (bs.length+1) = row a n 0
    rw [put_shift, ih]

theorem cover_parity (a : Seq) (v w : List Nat) (e : bits v = bits w) (t i : Nat) :
    row (extend a v) t i % 2 = row (extend a w) t i % 2 := by
  induction t generalizing i with
  | zero =>
    induction v generalizing w i with
    | nil =>
      cases w with
      | nil => rfl
      | cons => simp [bits] at e
    | cons b bs ih =>
      cases w with
      | nil => simp [bits] at e
      | cons c cs =>
        have he : b % 2 = c % 2 ∧ bits bs = bits cs := by simpa [bits] using e
        cases i with
        | zero => exact he.1
        | succ i => exact ih cs he.2 i
  | succ t ih =>
    rw [step, step, gap_parity, gap_parity]
    have h₀ := ih i
    have h₁ := ih (i+1)
    omega

/-- At a time when the first k entries are even, a binary first
column over the next k steps forces entry k to be binary too. -/
theorem cover_triangle (a : Seq) (k t : Nat)
    (he : ∀ i, i < k → row a t i % 2 = 0)
    (hb : ∀ n, t ≤ n → n ≤ t+k → row a n 0 ≤ 1) : row a t k ≤ 1 := by
  induction k generalizing t with
  | zero => exact hb t (Nat.le_refl _) (Nat.le_refl _)
  | succ k ih =>
    have h₀ := ih t (fun i hi => he i (by omega)) (fun n hn hl => hb n hn (by omega))
    have h₁ := he k (by omega)
    have hz : row a t k = 0 := by omega
    have hnext : ∀ i, i < k → row a (t+1) i % 2 = 0 := by
      intro i hi
      rw [step, gap_parity]
      have h₂ := he i (by omega)
      have h₃ := he (i+1) (by omega)
      omega
    have hh := ih (t+1) hnext (fun n hn hl => hb n (by omega) (by omega))
    rw [step, hz] at hh
    simpa [gap] using hh

/-- Eliminate one prefix position by taking the later of the two
thresholds for opposite first bits. -/
theorem cover_descent (a : Seq) (k : Nat)
    (h : ∀ w : List Nat, w.length = k →
      Eventually fun t => (∀ i, i < k → row (extend a w) t i % 2 = 0) →
        row a t 0 ≤ 1) : Good a := by
  induction k with
  | zero =>
    obtain ⟨N, hN⟩ := h [] rfl
    exact ⟨N, fun t ht => hN t ht (fun _ hi => by omega)⟩
  | succ k ih =>
    apply ih
    intro w hw
    obtain ⟨N, hN⟩ := h (0::w) (by simp [hw])
    obtain ⟨M, hM⟩ := h (1::w) (by simp [hw])
    refine ⟨max N M, ?_⟩
    intro t ht he
    have lift : ∀ b, row (put b (extend a w)) t 0 % 2 = 0 →
        ∀ i, i < k+1 → row (extend a (b::w)) t i % 2 = 0 := by
      intro b hb i hi
      cases i with
      | zero => exact hb
      | succ i =>
        change row (put b (extend a w)) t (i+1) % 2 = 0
        rw [put_shift]
        exact he i (by omega)
    have hp : row (put 0 (extend a w)) t 0 % 2 ≠ row (put 1 (extend a w)) t 0 % 2 := by
      intro eq
      have ht' := (parity_lock (put_runs 0 (extend a w)) (put_runs 1 (extend a w)) t).mp eq
      exact (by decide : 0 % 2 ≠ 1 % 2) ht'
    by_cases hz : row (put 0 (extend a w)) t 0 % 2 = 0
    · exact hN t (by omega) (lift 0 hz)
    · exact hM t (by omega) (lift 1 (by omega))

theorem good_of_cover (a : Seq) (k : Nat) (P : List Nat → Prop) (hc : Covers k P)
    (h : ∀ v : List Nat, v.length = k → P v → Good (extend a v)) : Good a := by
  apply cover_descent a k
  intro w hw
  obtain ⟨v, hv, hP, he⟩ := hc w hw
  obtain ⟨N, hN⟩ := h v hv hP
  refine ⟨N, ?_⟩
  intro t ht hbits
  rw [← cover_shift a v t]
  apply cover_triangle
  · intro i hi
    rw [cover_parity a v w he t i]
    exact hbits i (by omega)
  · exact fun n hn _ => hN n (by omega)

end Gilbreath
