module

public import ParityLock.Idempotent
public import ParityLock.Powers

@[expose] public section

/-!
# A parity lock makes the sequence morphic

Under a parity lock of length `h`, the window of length `h` at the position `i` determines the windows at
all positions of run `i` (`lock_children`). This is a substitution on windows (Section 2 of the paper).
Two more letters take care of the first two terms.
-/

namespace Kolakoski.Internal

open List

/-- `x` is a fixed point of the substitution `σ`: the blocks `σ (x i)` tile `x` in order, block
`i` starting at `pos i`. -/
def IsFixedPt {α : Type} (σ : α → List α) (x : ℕ → α) : Prop :=
  ∃ pos : ℕ → ℕ, pos 0 = 0 ∧ ∀ i, pos (i + 1) = pos i + (σ (x i)).length ∧
    ∀ j (hj : j < (σ (x i)).length), x (pos i + j) = (σ (x i))[j]

/-- **Determinism gives a substitution.** Let `x` take finitely many values and let block `i` of
children start at `pos i` with `c i ≥ 1` children. If equal letters always have equal children,
then `x` is a fixed point of a nonerasing substitution on the (finite) set of its values. -/
theorem fixedPt_of_determined {α : Type} (x : ℕ → α) (pos c : ℕ → ℕ) (hp0 : pos 0 = 0)
    (hps : ∀ i, pos (i + 1) = pos i + c i) (hc : ∀ i, 1 ≤ c i)
    (hdet : ∀ i m, x i = x m → c i = c m ∧ ∀ j < c i, x (pos i + j) = x (pos m + j)) :
    ∃ σ : Set.range x → List (Set.range x), (∀ a, σ a ≠ []) ∧
      IsFixedPt σ (fun i => ⟨x i, i, rfl⟩) ∧ ∀ i, (σ ⟨x i, i, rfl⟩).length = c i := by
  classical
  let rep : Set.range x → ℕ := fun a => Nat.find a.2
  have hrep : ∀ a, x (rep a) = a := fun a => Nat.find_spec a.2
  let σ : Set.range x → List (Set.range x) := fun a =>
    (List.range (c (rep a))).map fun j => ⟨x (pos (rep a) + j), _, rfl⟩
  have hrep_i : ∀ i, x (rep ⟨x i, i, rfl⟩) = x i := fun i => hrep _
  have hlen : ∀ i, (σ ⟨x i, i, rfl⟩).length = c i := by
    intro i; simp only [σ, length_map, length_range]
    exact ((hdet _ _ (hrep_i i)).1)
  refine ⟨σ, ?_, ⟨pos, hp0, fun i => ⟨by rw [hlen, hps], fun j hj => ?_⟩⟩, hlen⟩
  · intro a; simp only [σ, ne_eq, map_eq_nil_iff, range_eq_nil]; have := hc (rep a); omega
  · simp only [σ, getElem_map, getElem_range]
    have hj' : j < c i := by rw [← hlen i]; exact hj
    apply Subtype.ext
    exact (hdet i _ (hrep_i i).symm).2 j hj'


/-! ### Windows -/

/-- A parity lock of length `h`, for the sequence with values in `Bool`. -/
def Lock (h : ℕ) : Prop := ∀ i j, seg i (i + h) = seg j (j + h) → i.bodd = j.bodd

lemma seg_take {a b t : ℕ} (h : a + t ≤ b) : (seg a b).take t = seg a (a + t) := by
  rw [← seg_append (Nat.le_add_right a t) h, List.take_left']; rw [length_seg]; omega

lemma seg_drop {a b j : ℕ} : (seg a b).drop j = seg (a + j) b := by
  simp [seg, List.drop_drop]

lemma lock_pos {h : ℕ} (hl : Lock h) : 1 ≤ h := by
  by_contra h0; push Not at h0
  obtain rfl : h = 0 := by omega
  have := hl 0 1 (by simp [seg_self])
  simp at this

/-- Under a lock, the window at `i` determines its letter and the windows starting in the first
expanded run (the block substitution of the paper). -/
lemma lock_children {h : ℕ} (hl : Lock h) {i m : ℕ} (he : seg i (i + h) = seg m (m + h)) :
    k i = k m ∧ ∀ j < val (k i), seg (P i + j) (P i + j + h) = seg (P m + j) (P m + j + h) := by
  have h1 := lock_pos hl
  have hk : k i = k m := by
    have e1 := seg_cons (show i < i + h by omega); have e2 := seg_cons (show m < m + h by omega)
    rw [e1, e2] at he; exact (List.cons.inj he).1
  refine ⟨hk, fun j hj => ?_⟩
  have hb := hl i m he
  have hE : seg (P i) (P (i + h)) = seg (P m) (P (m + h)) := by
    rw [← E_seg (by omega), ← E_seg (by omega), hb, he]
  have bi : P i + j + h ≤ P (i + h) := by
    have := P_add_le (i + 1) (h - 1); rw [P_succ] at this
    rw [show i + 1 + (h - 1) = i + h by omega] at this; omega
  have bm : P m + j + h ≤ P (m + h) := by
    have := P_add_le (m + 1) (h - 1); rw [P_succ, ← hk] at this
    rw [show m + 1 + (h - 1) = m + h by omega] at this; omega
  have ei : seg (P i + j) (P i + j + h) = ((seg (P i) (P (i + h))).drop j).take h := by
    rw [seg_drop, seg_take bi]
  have em : seg (P m + j) (P m + j + h) = ((seg (P m) (P (m + h))).drop j).take h := by
    rw [seg_drop, seg_take bm]
  rw [ei, em, hE]

/-! ### The substitution -/

section

variable {α : Type} {σ : α → List α} {x : ℕ → α}

lemma fixed_flat {pos : ℕ → ℕ} (p0 : pos 0 = 0) (hp : ∀ i, pos (i+1) = pos i+(σ (x i)).length ∧
    ∀ j (hj : j < (σ (x i)).length), x (pos i+j) = (σ (x i))[j]) (i : ℕ) :
    ((range i).map x).flatMap σ = (range (pos i)).map x := by
  induction i with
  | zero => rw [p0]; rfl
  | succ i ih =>
    rw [range_succ,map_append,flatMap_append,ih,(hp i).1,range_add,map_append,map_map]
    congr 1
    rw [map_singleton,flatMap_singleton]
    exact ext_getElem (by simp) fun j h1 h2 => by simp [(hp i).2 j h1]

end

/-- The easier direction, for K itself with its first letter. -/
theorem morphic_of_lock {h : ℕ} (hl : Lock h) : Morphic kval := by
  have h1 := lock_pos hl
  have k0 : k 0 = false := by have := k_P 0; rwa [P_zero] at this
  have P1 : P 1 = 1 := by rw [P_succ,P_zero,k0]; rfl
  have k1 : k 1 = true := by have := k_P 1; rwa [P1] at this
  have P2 : P 2 = 3 := by rw [P_succ,P1,k1]; rfl
  have big (i : ℕ) : 3 ≤ P (i+2) := P2 ▸ P_mono (Nat.le_add_left 2 i)
  let x : ℕ → ℕ × List Bool := fun i =>
    if i = 0 then (1,[false]) else if i = 1 then (2,[true]) else (0,seg i (i+h))
  have x2 (i : ℕ) : x (i+2) = (0,seg (i+2) (i+2+h)) := rfl
  let pos : ℕ → ℕ := fun i => if i = 0 then 0 else if i = 1 then 2 else P i
  let c : ℕ → ℕ := fun i => if i = 0 then 2 else if i = 1 then 1 else val (k i)
  obtain ⟨σ,ne,fx,len⟩ := fixedPt_of_determined x pos c rfl
    (fun i => by
      match i with
      | 0 => rfl
      | 1 => exact P2
      | i+2 => exact P_succ _)
    (fun i => by
      match i with
      | 0 => exact Nat.le_succ 1
      | 1 => exact le_rfl
      | i+2 => exact val_pos _)
    (fun i m e => by
      match i, m with
      | 0, 0 => exact ⟨rfl,fun _ _ => rfl⟩
      | 1, 1 => exact ⟨rfl,fun _ _ => rfl⟩
      | 0, 1 => simp [x] at e
      | 1, 0 => simp [x] at e
      | 0, m+2 => simp [x] at e
      | 1, m+2 => simp [x] at e
      | i+2, 0 => simp [x] at e
      | i+2, 1 => simp [x] at e
      | i+2, m+2 =>
        rw [x2,x2] at e
        obtain ⟨a,b⟩ := lock_children hl (Prod.mk.inj e).2
        refine ⟨congrArg val a,fun j hj => ?_⟩
        change x (P (i+2)+j) = x (P (m+2)+j)
        have q := b j hj
        obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (big i)
        obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (big m)
        rw [show P (i+2)+j = (1+r+j)+2 by omega,show P (m+2)+j = (1+s+j)+2 by omega] at q ⊢
        rw [x2,x2,q])
  have hfin : (Set.range x).Finite := by
    refine ((Set.finite_Iic 2).prod (finite_length_le Bool (h+1))).subset ?_
    rintro _ ⟨i,rfl⟩
    match i with
    | 0 => simp [x]
    | 1 => simp [x]
    | i+2 => rw [x2]; exact ⟨Nat.zero_le _,by simp [length_seg]⟩
  have := hfin.to_subtype
  obtain ⟨pos', p0, hp⟩ := fx
  have s0 : σ ⟨x 0, 0, rfl⟩ = [⟨x 0, 0, rfl⟩, ⟨x 1, 1, rfl⟩] := by
    refine ext_getElem (len 0) fun j h1 h2 => ?_
    have := (hp 0).2 j h1
    rw [p0, Nat.zero_add] at this
    rw [← this]
    match j with
    | 0 => rfl
    | 1 => rfl
    | j + 2 => simp at h2
  have itp (m : ℕ) : ∃ N, (substitute σ)^[m] [⟨x 0, 0, rfl⟩] =
      (range N).map fun i => (⟨x i, i, rfl⟩ : Set.range x) := by
    induction m with
    | zero => exact ⟨1, rfl⟩
    | succ m ih =>
      obtain ⟨N, hN⟩ := ih
      exact ⟨pos' N, by
        rw [Function.iterate_succ_apply', hN]
        exact fixed_flat (x := fun i => (⟨x i, i, rfl⟩ : Set.range x)) p0 hp N⟩
  refine ⟨Set.range x, inferInstance, σ, ⟨x 0, 0, rfl⟩, [⟨x 1, 1, rfl⟩],
    fun a => val (a.1.2.headD false), ne, s0, by simp, fun m i hi => ?_⟩
  obtain ⟨N, hN⟩ := itp m
  simp only [hN, getElem_map, getElem_range]
  rw [kval]
  congr 1
  match i with
  | 0 => exact k0
  | 1 => exact k1
  | i + 2 => rw [x2, seg_cons (by omega)]; rfl

end Kolakoski.Internal
