import Finite
import Delay
namespace Gilbreath

def LastCase (a : Seq) (p : Nat) : Prop := Screen a (2*p-4) ∧ ¬ Full a

theorem extreme_wall (a : Seq) (p : Nat) (hp : 4 ≤ p) (h : Period a p)
    (hb : ∀ i, a i ≤ 3) (hx : LastCase a p) :
    (∀ i, i ≤ p-2 → row a (p-2) i = 1) ∧ row a (p-2) (p-1) = 3 := by
  obtain ⟨hs,hfail⟩ := hx
  have hr := periodic_repeats a p (by omega) h
  have b : ∀ i, row a (p-1) i ≤ 2 := by
    have bb := screen_drop a (fun _ => p-1) 2 0 hr (by omega) hb
      (screen_shorten a _ _ (show 0+(p-1) ≤ 2*p-4 by omega) hs)
    simpa using bb
  have top : row a (2*p-3) 0 = 2 := by
    have bn := collapse_bound _ 2 b (p-2) 0
    rw [← add_row, show p-1+(p-2) = 2*p-3 by omega] at bn
    by_cases ht : row a (2*p-3) 0 ≤ 1
    · apply False.elim
      apply hfail
      apply (three_test a p (by omega) h hb).mpr
      refine ⟨hs.1, fun n hn => ?_⟩
      by_cases hh : n = 2*p-3
      · exact hh.symm ▸ ht
      · exact hs.2 n (by omega)
    · omega
  have limits : ∀ i, i ≤ p-2 → row a (p-1) i = 0 ∨ row a (p-1) i = 2 := by
    rw [show 2*p-3 = p-1+(p-2) by omega, add_row] at top
    intro i hi
    simpa using scaled_cone _ 2 b (p-2) 0 top i hi
  have inner : ∀ i, i ≤ p-2 → row a (p-1) i = 0 ∧ i < p-2 ∨
      row a (p-1) i = 2 ∧ i = p-2 := by
    intro i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have hz : ∀ j, j < i → row a (p-1) j = 0 := by
        intro j hj
        have := ih j hj (by omega)
        omega
      have he := early_zeros _ i hz i 0 (by omega)
      rw [← add_row, Nat.zero_add] at he
      have := limits i hi
      by_cases eq : i = p-2
      · rw [show p-1+i = 2*p-3 by omega, top] at he
        omega
      · have := hs.2 (p-1+i) (by omega)
        omega
  have flat : ∀ i, i ≤ p-2 → row a (p-2) i = row a (p-2) 0 := by
    intro i hi
    induction i with
    | zero => rfl
    | succ i ih =>
      have he : row a (p-1) i = 0 := by have := inner i (by omega); omega
      rw [show p-1 = p-2+1 by omega, step] at he
      unfold gap at he
      have := ih (by omega)
      omega
  have one : row a (p-2) 0 = 1 := by
    have le := hs.2 (p-2) (by omega)
    by_cases he : row a (p-2) 0 = 0
    · have hz := screen_ring_zero a p (p-2) (by omega) (by omega) h
        (fun i hi => (flat i hi).trans he)
      have hn : row a (p-1) (p-2) = 2 := by have := inner (p-2) (by omega); omega
      rw [show p-1=p-2+1 by omega, step, hz, hz] at hn
      contradiction
    · omega
  refine ⟨fun i hi => (flat i hi).trans one, ?_⟩
  have hn : row a (p-1) (p-2) = 2 := by have := inner (p-2) (by omega); omega
  rw [show p-1=p-2+1 by omega, step, flat _ (by omega), one, show p-2+1=p-1 by omega] at hn
  unfold gap at hn
  omega

theorem extreme_input (a : Seq) (p : Nat) (hp : 4 ≤ p) (h : Period a p)
    (hb : ∀ i, a i ≤ 3) (hx : LastCase a p) : a = late p := by
  obtain ⟨hf,ht⟩ := extreme_wall a p hp h hb hx
  have hc := scaled_cone a 3 hb (p-2) (p-1) ht
  have hz : ∀ i, i < p-2 → a i = 0 := by
    intro i hi
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have he := hc (i+1) (by omega)
      rw [show p-1+(i+1)=i+p by omega, h] at he
      have hd := early_zeros a i (fun j hj => ih j hj (by omega)) i 0 (by omega)
      rw [Nat.zero_add] at hd
      have := hx.1.2 i (by omega)
      omega
  have h1 := early_zeros a (p-2) hz (p-2) 0 (by omega)
  rw [Nat.zero_add, hf 0 (by omega)] at h1
  have h3 : a (p-1) = 3 := by
    have h' : ∀ n, n ≤ p-2 → row a n (p-1) = a (p-1) := by
      intro n hn
      induction n with
      | zero => rfl
      | succ n ih =>
        have he : row a n p = row a n 0 := by
          apply block_eq
          intro j _
          rw [Nat.zero_add, Nat.add_comm, h]
        rw [step, ih (by omega), show p-1+1=p by omega, he,
          early_zeros _ _ hz _ _ (by omega), hz (0+n) (by omega)]
        simp [gap]
    exact (h' (p-2) (by omega)).symm.trans ht
  funext i
  have hmod : a i = a (i%p) := period_mod_offset a p h i 0
  have hi := Nat.mod_lt i (show 0 < p by omega)
  rw [hmod]
  unfold late
  split
  · rename_i e
    rw [e, h3]
  · split
    · rename_i e
      rw [e, h1]
    · exact hz _ (by omega)

theorem divisor_two_power (p n : Nat) (hp : p ∣ 2^n) : ∃ r : Nat, p = 2^r := by
  induction n generalizing p with
  | zero =>
    rw [Nat.pow_zero] at hp
    exact ⟨0, Nat.eq_one_of_dvd_one hp⟩
  | succ n ih =>
    obtain ⟨q,hq⟩ := hp
    rw [Nat.pow_succ] at hq
    by_cases he : p % 2 = 0
    · have ep : p = (p/2)*2 := by omega
      have hh : 2^n = (p/2)*q := by
        have e : p*q = (p/2)*q*2 := by rw [Nat.mul_right_comm, ← ep]
        omega
      obtain ⟨r,hr⟩ := ih (p/2) ⟨q,hh⟩
      exact ⟨r+1, by rw [Nat.pow_succ, ← hr, ← ep]⟩
    · have hh : p*q % 2 = 0 := by omega
      rw [Nat.mul_mod] at hh
      have eq : q = (q/2)*2 := by
        have : p%2=1 := by omega
        rw [this, Nat.one_mul, Nat.mod_mod] at hh
        omega
      apply ih p
      refine ⟨q/2, ?_⟩
      have eq' : p*q = p*(q/2)*2 := by rw [Nat.mul_assoc, ← eq]
      omega

theorem extreme_period (p : Nat) (hp : 4 ≤ p) (hx : LastCase (late p) p) :
    ∃ r : Nat, p = 2^r := by
  obtain ⟨hf,ht⟩ := extreme_wall _ p hp (late_period p) (late_bound p) hx
  have ho : ∀ i, row (point p) (p-1) i % 2 = 1 := by
    intro i
    have he := parity_match _ _ (late_mod p (by omega)) (p-2) i
    rw [← add_row, show 1+(p-2) = p-1 by omega] at he
    have hm := Nat.mod_lt i (show 0 < p by omega)
    have hi : row (late p) (p-2) i = row (late p) (p-2) (i%p) := by
      apply block_eq
      exact fun j _ => period_mod_offset _ _ (late_period p) i j
    rw [← he, hi]
    by_cases hj : i%p = p-1
    · rw [hj, ht]
    · rw [hf _ (by omega)]
  have hz : ∀ n, p ≤ n → ∀ i, row (point p) n i % 2 = 0 := by
    intro n hn
    induction hn with
    | refl =>
      intro i
      have e : row (point p) (p-1+1) i % 2 = 0 := by
        rw [step, gap_parity]
        have h1 := ho i
        have h2 := ho (i+1)
        omega
      rw [show p-1+1 = p by omega] at e
      exact e
    | @step n _ ih =>
      intro i
      rw [step, gap_parity]
      have h1 := ih i
      have h2 := ih (i+1)
      omega
  have hfrob := hz (2^p) (Nat.le_of_lt Nat.lt_two_pow_self) (p-1)
  rw [row_pow_parity] at hfrob
  have hh : (p-1+2^p)%p = p-1 := by
    unfold point at hfrob
    rw [Nat.mod_eq_of_lt (show p-1<p by omega), ite_eq_left rfl] at hfrob
    split at hfrob <;> omega
  apply divisor_two_power p p
  apply Nat.dvd_of_mod_eq_zero
  calc
    2^p % p = (p-1+2^p+1)%p := by
      rw [show p-1+2^p+1 = 2^p+p by omega, Nat.add_mod_right]
    _ = 0 := by
      rw [Nat.add_mod, hh, Nat.mod_eq_of_lt (show 1<p by omega),
        show p-1+1=p by omega, Nat.mod_self]

theorem last_iff (a : Seq) (p : Nat) (hp : 4 ≤ p) (h : Period a p)
    (hb : ∀ i, a i ≤ 3) :
    LastCase a p ↔ (∃ r : Nat, p = 2^r) ∧ a = late p := by
  constructor
  · intro hx
    have ha := extreme_input a p hp h hb hx
    subst a
    exact ⟨extreme_period p hp hx, rfl⟩
  · rintro ⟨⟨r,hr⟩, rfl⟩
    obtain ⟨hs,ht⟩ := delayed_failure p r hp hr
    refine ⟨⟨late_zero p 0 (by omega), fun n hn => hs n (by omega)⟩, ?_⟩
    intro hf
    have := ((full_iff _).mp hf).2 (2*p-3)
    omega

end Gilbreath
