module

public import ParityLock.Statement
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Logic.Equiv.List
public import Mathlib.Data.Nat.Bits
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Words and run expansion

Words over `{1, 2}` are lists of Booleans: `false` is the letter 1 and `true` is the letter 2.
`E b w` writes one run for each letter of `w`: the runs have lengths `w₁, w₂, …`, their letters
alternate, and the first run has the letter coded by `b`.
-/

namespace Kolakoski.Internal

open List

/-- Numerical value of a letter: `false ↦ 1`, `true ↦ 2`. -/
def val (x : Bool) : ℕ := if x then 2 else 1

/-- Run expansion with phase `b` (first run has the letter coded by `b`). -/
def E (b : Bool) : List Bool → List Bool
  | [] => []
  | x :: w => List.replicate (val x) b ++ E (!b) w

@[simp] lemma E_nil (b : Bool) : E b [] = [] := rfl

@[simp] lemma E_cons (b x : Bool) (w : List Bool) :
    E b (x :: w) = replicate (val x) b ++ E (!b) w := rfl

@[simp] lemma val_false : val false = 1 := rfl

@[simp] lemma val_true : val true = 2 := rfl

/-- Expanding a concatenation: the second block starts with the phase shifted by `|u| mod 2`. -/
lemma E_append (b : Bool) (u v : List Bool) :
    E b (u ++ v) = E b u ++ E (b ^^ u.length.bodd) v := by
  induction u generalizing b with
  | nil => simp
  | cons x u ih => cases b <;> simp [ih, Nat.bodd_succ]

/-- Sum of the letter values of a word (`Σ_{c ∈ w} c`). -/
def valsum (w : List Bool) : ℕ := (w.map val).sum

lemma length_E (b : Bool) (w : List Bool) : (E b w).length = valsum w := by
  induction w generalizing b with
  | nil => simp [valsum]
  | cons x w ih => simp [valsum, ih]

end Kolakoski.Internal
