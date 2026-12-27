module

public import ParityLock

@[expose] public section

/-!
# Proved solution

The theorems of `Challenge.lean`, with the same statements, proved from the library `ParityLock`.
-/

namespace Kolakoski

/-- There is exactly one sequence with the property `IsKolakoski`, so the theorems below are about
one well-defined sequence. -/
theorem existsUnique_isKolakoski : ∃! K : ℕ → ℕ, IsKolakoski K :=
  Internal.existsUnique

/-- A parity lock of length `h` is also a parity lock of every larger length. So the Kolakoski
sequence has a parity lock if and only if every sufficiently long word occurs in it only at
positions of one parity. This holds for every sequence. -/
theorem HasParityLock.mono {K : ℕ → ℕ} {h h' : ℕ} (hl : HasParityLock K h) (hh : h ≤ h') :
    HasParityLock K h' :=
  fun i j e => hl i j fun t ht => e t (ht.trans_le hh)

/-- **The main theorem.** The Kolakoski sequence is morphic if and only if it has a parity lock.
This does not say which of the two cases holds: whether the sequence is morphic is an open
problem. -/
theorem morphic_iff_parityLock {K : ℕ → ℕ} (hK : IsKolakoski K) :
    Morphic K ↔ ∃ h ≥ 1, HasParityLock K h :=
  Internal.morphic_iff hK

end Kolakoski
