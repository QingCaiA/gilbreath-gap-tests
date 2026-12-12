import Std
namespace Gilbreath

abbrev Seq := Nat → Nat

def gap (a b : Nat) : Nat := a - b + (b - a)

def row (a : Seq) : Nat → Seq
  | 0 => a
  | n+1 => fun i => gap (row a n i) (row a n (i+1))

theorem row_zero (a : Seq) : row a 0 = a := rfl

theorem step (a : Seq) (n i : Nat) :
    row a (n+1) i = gap (row a n i) (row a n (i+1)) := rfl

theorem add_row (a : Seq) (m n : Nat) : row a (m+n) = row (row a m) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i
    rw [← Nat.add_assoc, step, ih, step]

def Binary (a : Seq) : Prop := ∀ i, a i ≤ 1
def Live (a : Seq) : Prop := ∀ N, ∃ n, N ≤ n ∧ a n ≠ 0
def Eventually (P : Nat → Prop) : Prop := ∃ N, ∀ n, N ≤ n → P n
def Good (a : Seq) : Prop := Eventually (fun n => row a n 0 ≤ 1)
def Active (a : Seq) : Prop := Live (fun n => row a n 0)
def Dyadic (a : Seq) : Prop := ∃ r : Nat, ∀ i, a (i + 2^r) % 2 = a i % 2
def tail (a : Seq) (k : Nat) : Seq := fun i => a (k+i)
def put (x : Nat) (a : Seq) : Seq
  | 0 => x
  | i+1 => a i

end Gilbreath
