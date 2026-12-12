import ParityG

namespace Gilbreath

def Coded (z : Seq) : List Nat → Prop
  | [] => True
  | x::xs => z 0 % 2 = x % 2 ∧ Coded (row z 1) xs

def Spikes (k : Nat) (z : Seq) : Prop :=
  (∀ n, z n ≤ 2) ∧
  (∀ N, ∃ n, N ≤ n ∧ z n = 2) ∧
  (∀ n, z n = 2 → z (n+1) = 1) ∧
  (∀ i j, i < j → j ≤ i+k → z j = 2 → z i = 0) ∧
  (∀ i, i < k → z i ≤ 1)

def xorPrimitive (x : Nat) (a : Seq) : Seq
  | 0 => x % 2
  | n+1 => (xorPrimitive x a n + a n) % 2

theorem xorPrimitive_binary (x : Nat) (a : Seq) : Binary (xorPrimitive x a) := by
  intro i
  cases i <;> rw [xorPrimitive] <;> omega

theorem xorPrimitive_row (x : Nat) (a : Seq) (ha : Binary a) :
    row (xorPrimitive x a) 1 = a := by
  funext i
  have hi := xorPrimitive_binary x a i
  have hj := ha i
  change gap (xorPrimitive x a i) (xorPrimitive x a (i+1)) = a i
  rw [xorPrimitive]
  unfold gap
  omega

theorem coded_binary (xs : List Nat) : ∃ a : Seq, Binary a ∧ Coded a xs := by
  induction xs with
  | nil => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, trivial⟩
  | cons x xs ih =>
    obtain ⟨a, ha, hc⟩ := ih
    refine ⟨xorPrimitive x a, xorPrimitive_binary x a, ?_⟩
    rw [Coded, xorPrimitive_row x a ha, xorPrimitive, Nat.mod_mod]
    exact ⟨rfl, hc⟩

theorem coded_prefix (xs : List Nat) (a b : Seq) (hc : Coded a xs)
    (he : ∀ i, i < xs.length → a i = b i) : Coded b xs := by
  induction xs generalizing a b with
  | nil => trivial
  | cons x xs ih =>
    rw [List.length_cons] at he
    rw [Coded] at hc ⊢
    refine ⟨by rw [← he 0 (by omega)]; exact hc.1, ih (row a 1) (row b 1) hc.2 ?_⟩
    intro i hi
    change gap (a i) (a (i+1)) = gap (b i) (b (i+1))
    rw [he i (by omega), he (i+1) (by omega)]

/-- Retain the first k bits. Starting at the first multiple of k+2
at least 2k, insert a 2 followed by a 1 every k+2 positions. -/
def spikeStream (k : Nat) (a : Seq) (i : Nat) : Nat :=
  if i < k then a i
  else if 2*k ≤ i ∧ k+2 ∣ i then 2
  else if 2*k ≤ i-1 ∧ k+2 ∣ i-1 then 1
  else 0

theorem spikeStream_two (k : Nat) (a : Seq) (ha : Binary a) (i : Nat) :
    spikeStream k a i = 2 ↔ 2*k ≤ i ∧ k+2 ∣ i := by
  have hi := ha i
  unfold spikeStream
  split
  · omega
  · split
    · exact iff_of_true rfl (by assumption)
    · rename_i hn
      split <;> exact iff_of_false (by decide) hn

theorem spikeStream_spacing (k i j : Nat) (hi : k+2 ∣ i) (hj : k+2 ∣ j)
    (hlt : i < j) : i + k + 2 ≤ j := by
  have := Nat.le_of_dvd (show 0 < j-i by omega) (Nat.dvd_sub hj hi)
  omega

theorem spikeStream_spikes (k : Nat) (a : Seq) (ha : Binary a) :
    Spikes k (spikeStream k a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := ha i
    unfold spikeStream
    split
    · omega
    · split
      · omega
      · split <;> omega
  · intro N
    have h := Nat.mul_le_mul_right (2*k+N) (show 1 ≤ k+2 by omega)
    rw [Nat.one_mul] at h
    refine ⟨(k+2)*(2*k+N), by omega, (spikeStream_two k a ha _).2 ?_⟩
    exact ⟨by omega, Nat.dvd_mul_right _ _⟩
  · intro n hn
    obtain ⟨h, hd⟩ := (spikeStream_two k a ha n).1 hn
    have hn' : ¬ k+2 ∣ n+1 := by
      intro hd'
      have := spikeStream_spacing k n (n+1) hd hd' (by omega)
      omega
    simp [spikeStream, show ¬ n+1 < k by omega, hn', h, hd]
  · intro i j hlt hle hj
    obtain ⟨h, hd⟩ := (spikeStream_two k a ha j).1 hj
    have hi : ¬ k+2 ∣ i := by
      intro hdi
      have := spikeStream_spacing k i j hdi hd hlt
      omega
    have hi' : ¬ k+2 ∣ i-1 := by
      intro hdi
      have := spikeStream_spacing k (i-1) j hdi hd (by omega)
      omega
    simp [spikeStream, show ¬ i < k by omega, hi, hi']
  · intro i hi
    simpa [spikeStream, hi] using ha i

theorem coded_spikes (xs : List Nat) : ∃ z : Seq, Spikes xs.length z ∧ Coded z xs := by
  obtain ⟨a, ha, hc⟩ := coded_binary xs
  refine ⟨spikeStream xs.length a, spikeStream_spikes xs.length a ha,
    coded_prefix xs a _ hc ?_⟩
  intro i hi
  simp [spikeStream, hi]

end Gilbreath
