module

public import ParityLock.Languages

@[expose] public section

/-!
# Branching words along a cycle

`Chain A p L` collects what is used about the languages `A i` of a cycle of minimal languages under the
passage to run lengths. A word is *branching* (`Br`) if it ends arbitrarily long words that can be
followed by both letters. These words are the ends of the branching pasts of the paper. A lift of a
branching word is branching (`Chain.br_lift`).
-/

namespace Kolakoski.Internal

open List

variable {A : ℕ → Set (List Bool)} {p L i j n : ℕ} {c d e x : Bool} {t u v w z : List Bool}

/-- The languages of the members of a cycle of period p, `A i`. The run lengths of `A (i + 1)` are `A i`. -/
structure Chain (A : ℕ → Set (List Bool)) (p L : ℕ) : Prop where
  inf : ∀ i u v, u <:+: v → v ∈ A i → u ∈ A i
  ext : ∀ i w, w ∈ A i → ∃ a b, a :: (w ++ [b]) ∈ A i
  lift : ∀ i w, w ∈ A i ↔ ∃ e, Pd e w ∈ A (i+1)
  two : ∀ i, (∀ e, ∀ w ∈ A i, Pd e w ∈ A (i+1)) ∨
    ∀ e w, L ≤ w.length → Pd e w ∈ A (i+1) → Pd (!e) w ∉ A (i+1)
  special : ∀ i n, ∃ w, w.length = n ∧ ∀ z, w ++ [z] ∈ A i
  recur : ∀ i, ∀ w ∈ A i, ∃ N, ∀ v ∈ A i, N ≤ v.length → w <:+: v
  per : ∀ i, A (i+p) = A i
  pos : 0 < p

/-- A free step. -/
def Free (A : ℕ → Set (List Bool)) (i : ℕ) : Prop := ∀ e, ∀ w ∈ A i, Pd e w ∈ A (i+1)

/-- Both letters can follow. -/
def RSp (A : ℕ → Set (List Bool)) (i : ℕ) (w : List Bool) : Prop := ∀ z, w ++ [z] ∈ A i

/-- The ends of arbitrarily long right-special words; these are the ends of the branching pasts. -/
def Br (A : ℕ → Set (List Bool)) (i : ℕ) (w : List Bool) : Prop :=
  ∀ N, ∃ u, N ≤ u.length ∧ w <:+ u ∧ RSp A i u

variable (H : Chain A p L)
include H

lemma Chain.nil (i : ℕ) : [] ∈ A i := by
  obtain ⟨w,-,h⟩ := H.special i 0
  exact H.inf i _ _ (nil_infix) (h true)

lemma Chain.down (h : Pd e w ∈ A (i+1)) : w ∈ A i := (H.lift i w).2 ⟨e,h⟩

/-- A legal letter for a long suffix is legal for the whole word. -/
lemma Chain.legal (hu : u ∈ A i) (s : w <:+ u) (l : L ≤ w.length) (h : Pd e w ∈ A (i+1)) :
    Pd e u ∈ A (i+1) := by
  rcases H.two i with f | f
  · exact f e u hu
  · obtain ⟨c,hc⟩ := (H.lift i u).1 hu
    by_cases q : c = e
    · exact q ▸ hc
    · have q : c = !e := by revert q; cases c <;> cases e <;> simp
      exact absurd (H.inf _ _ _ (Pd_suffix c s).isInfix hc) (q ▸ f e w l h)

lemma Chain.legal_snoc (hu : u ++ [x] ∈ A i) (l : L ≤ u.length) (h : Pd e u ∈ A (i+1)) :
    Pd (!e) (u ++ [x]) ∈ A (i+1) := by
  rcases H.two i with f | f
  · exact f _ _ hu
  · obtain ⟨c,hc⟩ := (H.lift i _).1 hu
    by_cases q : c = !e
    · exact q ▸ hc
    · have q : c = !(!e) := by revert q; cases c <;> cases e <;> simp
      rw [q,Pd_snoc] at hc
      exact absurd (H.inf _ _ _ (prefix_append _ _).isInfix hc) (f e u l h)

lemma Chain.rs_lift (hu : RSp A i u) (l : L ≤ u.length) (h : Pd e u ∈ A (i+1)) :
    RSp A (i+1) (Pd e u) := by
  intro z
  have := H.legal_snoc (hu (z == e)) l h
  rw [Pd_snoc] at this
  refine H.inf _ _ _ (IsPrefix.isInfix ?_) this
  cases z <;> cases e <;> simp

lemma Chain.br_mem (h : Br A i w) : w ∈ A i := by
  obtain ⟨u,-,s,hu⟩ := h 0
  exact H.inf _ _ _ (s.isInfix.trans (prefix_append _ _).isInfix) (hu true)

omit H in
lemma Br.suffix (h : Br A i w) (s : u <:+ w) : Br A i u := fun N => by
  obtain ⟨v,l,t,hv⟩ := h N
  exact ⟨v,l,s.trans t,hv⟩

omit H in
lemma Br.cons (h : Br A i w) : ∃ x, Br A i (x :: w) := by
  by_contra! q
  have q (x : Bool) : ∃ N, ∀ u, N ≤ u.length → x :: w <:+ u → ¬ RSp A i u := by
    have := q x
    unfold Br at this
    push Not at this
    exact this
  obtain ⟨N,hN⟩ := q true
  obtain ⟨M,hM⟩ := q false
  obtain ⟨u,l,⟨r,rfl⟩,hu⟩ := h (N+M+w.length+1)
  rcases eq_nil_or_concat' r with rfl | ⟨r,x,rfl⟩
  · simp at l
  · have s : x :: w <:+ r ++ [x] ++ w := ⟨r,by simp⟩
    cases x
    · exact hM _ (by omega) s hu
    · exact hN _ (by omega) s hu

omit H in
lemma Br.long (h : Br A i w) (l : w.length ≤ n) : ∃ u, u.length = n ∧ w <:+ u ∧ Br A i u := by
  induction n, l using Nat.le_induction with
  | base => exact ⟨w,rfl,suffix_rfl,h⟩
  | succ n _ ih =>
    obtain ⟨u,l,s,hu⟩ := ih
    obtain ⟨x,hx⟩ := hu.cons
    exact ⟨x :: u,by simp [l],s.trans (suffix_cons _ _),hx⟩

lemma Chain.br_lift (h : Br A i w) (l : L ≤ w.length) (hp : Pd e w ∈ A (i+1)) :
    Br A (i+1) (Pd e w) := fun N => by
  obtain ⟨u,hN,s,hu⟩ := h N
  have lu := s.length_le
  have mu : u ∈ A i := H.inf _ _ _ (prefix_append _ _).isInfix (hu true)
  exact ⟨Pd e u,by have := le_Pd e u; omega,Pd_suffix e s,
    H.rs_lift hu (by omega) (H.legal mu s l hp)⟩

lemma Chain.br_nil (i : ℕ) : Br A i [] := fun N => by
  obtain ⟨u,l,h⟩ := H.special i N
  exact ⟨u,l.ge,nil_suffix,h⟩

lemma Chain.per_mul (i m : ℕ) : A (i+p*m) = A i := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Nat.mul_succ,← add_assoc,H.per,ih]


end Kolakoski.Internal
