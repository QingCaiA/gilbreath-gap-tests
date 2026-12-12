import ParityG

namespace Gilbreath

/-- Starting with the prescribed left edge, build the next column by addition. -/
def integrate (y : Seq) : Nat → Nat → Nat
  | 0, t => y t
  | j+1, t => integrate y j t + integrate y j (t+1)

theorem row_integrate (y : Seq) (n i : Nat) :
    row (fun j => integrate y j 0) n i = integrate y i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [step, ih i, ih (i+1), integrate]
    unfold gap
    omega

theorem realize (y : Seq) : ∃ a : Seq, ∀ n, row a n 0 = y n := by
  exact ⟨fun j => integrate y j 0, fun n => row_integrate y n 0⟩

theorem col_even_of_dyadic (a : Seq) (h : Dyadic a) :
    Eventually (fun n => row a n 0 % 2 = 0) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨2^r, fun n hn => even_of_dyadic a r hr n hn 0⟩

end Gilbreath
