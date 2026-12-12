import Freeze
import Cover
import Pulse
namespace Gilbreath

def Robust (a : Seq) (k : Nat) : Prop :=
  ∀ xs : List Nat, xs.length = k → Settles (extend a xs)

def Passes (a : Seq) (k : Nat) (P : List Nat → Prop) : Prop :=
  ∀ xs : List Nat, xs.length = k → P xs → Settles (extend a xs)

theorem robust_iff (a : Seq) (k : Nat) (hk : 0 < k) :
    Robust a k ↔ Good a ∧ ¬ Dyadic a := by
  constructor
  · intro h
    have hh := fun xs hx => good_of_settles _ (h xs hx)
    have hg := good_of_cover a k (fun _ => True) (fun w hw => ⟨w,hw,trivial,rfl⟩)
      (fun v hv _ => hh v hv)
    exact ⟨hg, (active_iff a hg).mp (active_of_all a k hk hh)⟩
  · rintro ⟨hg,hd⟩ xs _
    have h' := extend_good a hg ((active_iff a hg).mpr hd) xs
    exact settles_of_good _ h'.1 h'.2

theorem robust_lengths (a : Seq) (k : Nat) (hk : 0 < k) :
    Robust a k ↔ ∀ xs : List Nat, Settles (extend a xs) := by
  constructor
  · intro h xs
    obtain ⟨hg,hd⟩ := (robust_iff a k hk).mp h
    have h' := extend_good a hg ((active_iff a hg).mpr hd) xs
    exact settles_of_good _ h'.1 h'.2
  · exact fun h xs _ => h xs

theorem robust_tests (a : Seq) (k : Nat) (hk : 0 < k) (P : List Nat → Prop)
    (hc : Covers k P) : Robust a k ↔ ¬ Dyadic a ∧ Passes a k P := by
  constructor
  · intro h
    exact ⟨((robust_iff a k hk).mp h).2, fun v hv _ => h v hv⟩
  · rintro ⟨hd,h⟩
    exact (robust_iff a k hk).mpr ⟨good_of_cover a k P hc
      (fun v hv hp => good_of_settles _ (h v hv hp)),hd⟩

theorem spikes_iter {z : Seq} {k : Nat} (hs : Spikes k z) : Spikes 0 (row z k) := by
  induction k generalizing z with
  | zero => exact hs
  | succ k ih =>
    rw [Nat.add_comm, add_row]
    exact ih (spike_step hs)

theorem pulse_chain (w v : List Nat) (a z : Seq)
    (hv : v.length = w.length) (hs : Spikes w.length z) (hc : Coded z w)
    (ha : col a = row z w.length) :
    (bits v = bits w → Tracks (col (extend a v)) z) ∧
    (bits v ≠ bits w → Good (extend a v) ∧ Active (extend a v)) := by
  induction w generalizing z v with
  | nil =>
    cases v with
    | cons => simp at hv
    | nil =>
      change col a = z at ha
      exact ⟨fun _ => ⟨fun n => by rw [show extend a [] = a from rfl, ha],
        0, fun n _ => congrFun ha n⟩, fun hn => False.elim (hn rfl)⟩
  | cons b bs ih =>
    cases v with
    | nil => simp at hv
    | cons c cs =>
      simp only [List.length_cons, Nat.succ.injEq] at hv
      rw [List.length_cons] at hs ha
      rw [Coded] at hc
      rw [Nat.add_comm, add_row] at ha
      have ht := ih cs (row z 1) hv (spike_step hs) hc.2 ha
      have he : bits (c::cs) = bits (b::bs) ↔ c % 2 = z 0 % 2 ∧ bits cs = bits bs := by
        simp only [bits, List.map_cons, List.cons.injEq, hc.1]
      constructor
      · intro hh
        obtain ⟨h₁,h₂⟩ := he.mp hh
        exact (spike_lift hs (put_runs c (extend a cs)) (ht.1 h₂)).1 h₁
      · intro hn
        by_cases h' : bits cs = bits bs
        · exact (spike_lift hs (put_runs c (extend a cs)) (ht.1 h')).2
            (fun e => hn (he.mpr ⟨e,h'⟩))
        · exact put_good (extend a cs) c (ht.2 h').1 (ht.2 h').2

/-- For any requested missing parity pattern, exactly its entire class fails. -/
theorem isolate (w : List Nat) :
    ∃ a : Seq, ¬ Dyadic a ∧ ∀ v : List Nat, v.length = w.length →
      (Settles (extend a v) ↔ bits v ≠ bits w) := by
  obtain ⟨z, hs, hc⟩ := coded_spikes w
  obtain ⟨a, ha⟩ := realize (row z w.length)
  have hd := spikes_iter hs
  refine ⟨a, ?_, ?_⟩
  · intro h
    obtain ⟨N,hN⟩ := col_even_of_dyadic a h
    obtain ⟨n,hn,he⟩ := hd.2.1 N
    have f : row a (n+1) 0 % 2 = 0 := hN (n+1) (by omega)
    rw [ha, hd.2.2.1 n he] at f
    contradiction
  · intro v hv
    have ht := pulse_chain w v a z hv hs hc (funext ha)
    exact ⟨fun h e => (tracks_live hs (ht.1 e)).2 (good_of_settles _ h),
      fun h => settles_of_good _ (ht.2 h).1 (ht.2 h).2⟩

theorem optimal_tests (k : Nat) (hk : 0 < k) (P : List Nat → Prop) :
    (∀ a : Seq, ¬ Dyadic a → Passes a k P → Robust a k) ↔ Covers k P := by
  constructor
  · intro h w hw
    obtain ⟨a, hd, ha⟩ := isolate w
    apply Classical.byContradiction
    intro hn
    have pass : Passes a k P := by
      intro v hv hp
      apply (ha v (hv.trans hw.symm)).mpr
      exact fun e => hn ⟨v,hv,hp,e⟩
    exact (ha w rfl).mp (h a hd pass w hw) rfl
  · exact fun hc a hd h => (robust_tests a k hk P hc).mpr ⟨hd,h⟩

end Gilbreath
