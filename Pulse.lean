import Streams
import Spikes
import Realize
namespace Gilbreath

theorem spike_runs {z : Seq} {k : Nat} (hs : Spikes (k+1) z) : Runs z (row z 1) := by
  intro n
  have h := hs.1 n
  have h' := hs.1 (n+1)
  have h₂ := hs.2.2.1 n
  have h₀ := hs.2.2.2.1 n (n+1) (by omega) (by omega)
  change z (n+1) = gap (z n) (gap (z n) (z (n+1)))
  unfold gap
  omega

theorem spike_step {z : Seq} {k : Nat} (hs : Spikes (k+1) z) :
    Spikes k (row z 1) := by
  obtain ⟨hb, hf, ho, hz, hp⟩ := hs
  have iff2 : ∀ n, row z 1 n = 2 ↔ z (n+1) = 2 := by
    intro n
    have h := hb n
    have h' := hb (n+1)
    have h₂ := ho n
    have h₀ := hz n (n+1) (by omega) (by omega)
    change gap (z n) (z (n+1)) = 2 ↔ _
    unfold gap
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have h := hb n
    have h' := hb (n+1)
    change gap (z n) (z (n+1)) ≤ 2
    unfold gap
    omega
  · intro N
    obtain ⟨n, hn, he⟩ := hf (N+1)
    cases n with
    | zero => omega
    | succ n => exact ⟨n, by omega, (iff2 n).mpr he⟩
  · intro n he
    have h := (iff2 n).mp he
    change gap (z (n+1)) (z (n+1+1)) = 1
    rw [ho _ h, h]
    rfl
  · intro i j hij hj he
    have h := (iff2 j).mp he
    change gap (z i) (z (i+1)) = 0
    rw [hz i (j+1) (by omega) (by omega) h, hz (i+1) (j+1) (by omega) (by omega) h]
    rfl
  · intro i hi
    have h := hp i (by omega)
    have h' := hp (i+1) (by omega)
    change gap (z i) (z (i+1)) ≤ 1
    unfold gap
    omega

def Tracks (x z : Seq) : Prop :=
  (∀ n, x n % 2 = z n % 2) ∧ Eventually (fun n => x n = z n)

theorem tracks_live {k : Nat} {x z : Seq} (hs : Spikes k z) (h : Tracks x z) :
    Live x ∧ ¬ Small x := by
  obtain ⟨L,hL⟩ := h.2
  constructor
  · intro N
    obtain ⟨n,hn,he⟩ := hs.2.1 (N+L)
    have hx : x n = z n := hL n (by omega)
    exact ⟨n, by omega, by omega⟩
  · rintro ⟨N,hN⟩
    obtain ⟨n,hn,he⟩ := hs.2.1 (N+L)
    have hx : x n = z n := hL n (by omega)
    have := hN n (by omega)
    omega

theorem spike_lift {x y z : Seq} {k : Nat} (hs : Spikes (k+1) z)
    (r : Runs x y) (h : Tracks y (row z 1)) :
    (x 0 % 2 = z 0 % 2 → Tracks x z) ∧ (x 0 % 2 ≠ z 0 % 2 → Small x ∧ Live x) := by
  have s := spike_runs hs
  have hd := spike_step hs
  have hl := (tracks_live hd h).1
  have lock : ∀ n, (x n % 2 = z n % 2) ↔ (x 0 % 2 = z 0 % 2) := by
    intro n
    induction n with
    | zero => exact Iff.rfl
    | succ n ih =>
      rw [r n, s n, gap_parity, gap_parity, ← ih]
      have := h.1 n
      omega
  obtain ⟨N,hN⟩ := h.2
  have bound : ∀ n, N ≤ n → y n ≤ 2 := by
    intro n hn
    rw [show y n = row z 1 n from hN n hn]
    exact hd.1 n
  obtain ⟨M,hM⟩ := run_bound r 2 N bound hl
  obtain ⟨p,hp,he⟩ := hs.2.1 (N+M)
  have h₁ := hs.2.2.1 p he
  have ht : y p = 1 := by
    have h' : y p = gap (z p) (z (p+1)) := hN p (by omega)
    rw [h', he, h₁]
    rfl
  have h₂ : x (p+1) ≤ 1 := by
    have := hM p (by omega)
    rw [r p, ht]
    unfold gap
    omega
  constructor
  · intro heq
    refine ⟨fun n => (lock n).mpr heq, p+1, ?_⟩
    intro n hn
    change x n = z n
    induction hn with
    | refl =>
      have := (lock (p+1)).mpr heq
      omega
    | @step n hn ih =>
      rw [r n, s n, ih, show y n = row z 1 n from hN n (Nat.le_trans (by omega) hn)]
  · intro hne
    refine ⟨⟨p+1, ?_⟩, live_left r hl⟩
    intro n hn
    change x n ≤ 1
    induction hn with
    | refl => exact h₂
    | @step n hn ih =>
      have h' : y n = gap (z n) (z (n+1)) := hN n (Nat.le_trans (by omega) hn)
      have p' : x n % 2 ≠ z n % 2 := fun e => hne ((lock n).mp e)
      have b := hs.1 n
      have b' := hs.1 (n+1)
      rw [r n, h']
      unfold gap
      omega

end Gilbreath
