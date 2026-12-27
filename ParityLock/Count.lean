module

public import ParityLock.Chain

@[expose] public section

/-!
# The number of branching words grows

`bn A i n` is the number of branching words of length `n` in `A i`. The number of words of length `n + 1`
is at least the number of words of length `n` plus `bn A i n` (`Chain.diff_ge`). If one step of the cycle
is free, that is, if both lifts of every word stay in the same language, then `bn A i n` is not bounded
(`Chain.unbounded`): it doubles at every free step.
-/

namespace Kolakoski.Internal

open List

variable {A : ℕ → Set (List Bool)} {p L i j m n K : ℕ} {c d e x : Bool} {t u v w z : List Bool}

open Classical in
/-- The words of length `n` in a set of words. -/
noncomputable def wn (T : Set (List Bool)) (n : ℕ) : Finset (List Bool) :=
  (finite_length_eq Bool n).toFinset.filter (· ∈ T)

lemma mem_wn {T : Set (List Bool)} : w ∈ wn T n ↔ w.length = n ∧ w ∈ T := by simp [wn]

/-- Words with one or two continuations. -/
lemma grow_ge {S T U : Finset (List Bool)} (g : List Bool → Bool → List Bool)
    (inj : ∀ w w' x x', g w x = g w' x' → w = w' ∧ x = x') (h1 : ∀ w ∈ S, ∃ x, g w x ∈ U)
    (h2 : ∀ w ∈ T, w ∈ S ∧ ∀ x, g w x ∈ U) : S.card+T.card ≤ U.card := by
  classical
  have ch (w : List Bool) : ∃ x, w ∈ S → g w x ∈ U := by
    by_cases h : w ∈ S
    · obtain ⟨x,hx⟩ := h1 w h; exact ⟨x,fun _ => hx⟩
    · exact ⟨true,fun q => absurd q h⟩
  choose f hf using ch
  rw [← Finset.card_image_of_injective S (f := fun w => g w (f w)) fun w w' h => (inj _ _ _ _ h).1,
    ← Finset.card_image_of_injective T (f := fun w => g w (!f w)) fun w w' h => (inj _ _ _ _ h).1,
    ← Finset.card_union_of_disjoint]
  · refine Finset.card_le_card (Finset.union_subset ?_ ?_)
    · intro y hy; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.1 hy; exact hf w hw
    · intro y hy; obtain ⟨w,hw,rfl⟩ := Finset.mem_image.1 hy; exact (h2 w hw).2 _
  · rw [Finset.disjoint_left]
    intro y h h'
    obtain ⟨w,-,rfl⟩ := Finset.mem_image.1 h
    obtain ⟨w',-,q⟩ := Finset.mem_image.1 h'
    obtain ⟨rfl,q⟩ := inj _ _ _ _ q
    cases hh : f w' <;> simp [hh] at q

/-- The number of branching words of length `n` in `A i`. -/
noncomputable def bn (A : ℕ → Set (List Bool)) (i n : ℕ) : ℕ := (wn {w | Br A i w} n).card

lemma bn_mono (A : ℕ → Set (List Bool)) (i : ℕ) : Monotone (bn A i) :=
  monotone_nat_of_le_succ fun n => by
    refine Finset.card_le_card_of_surjOn (fun w => w.tail) fun w hw => ?_
    obtain ⟨l, h⟩ := mem_wn.1 (Finset.mem_coe.1 hw)
    obtain ⟨x, hx⟩ := h.cons
    exact ⟨x :: w, Finset.mem_coe.2 (mem_wn.2 ⟨by simp [l], hx⟩), rfl⟩

lemma bn_eq (h : A i = A j) (n : ℕ) : bn A i n = bn A j n := by
  have : ∀ w, Br A i w ↔ Br A j w := fun w => by unfold Br RSp; rw [h]
  unfold bn; congr 1; ext w; rw [mem_wn,mem_wn]; exact and_congr_right fun _ => this w

variable (H : Chain A p L)
include H

lemma Chain.bn_pos (i n : ℕ) : 1 ≤ bn A i n := by
  refine le_trans ?_ (bn_mono A i (Nat.zero_le n))
  exact Finset.card_pos.2 ⟨[],mem_wn.2 ⟨rfl,H.br_nil i⟩⟩

/-- The number of branching words of length `n` is at most the first difference of the complexity. -/
theorem Chain.diff_ge (i n : ℕ) : (wn (A i) n).card+bn A i n ≤ (wn (A i) (n+1)).card := by
  refine grow_ge (fun w x => w ++ [x]) (fun w w' x x' h => ?_) (fun w hw => ?_) fun w hw => ?_
  · have := append_inj' h rfl
    exact ⟨this.1,by simpa using this.2⟩
  · obtain ⟨l,h⟩ := mem_wn.1 hw
    obtain ⟨a,b,h⟩ := H.ext i w h
    exact ⟨b,mem_wn.2 ⟨by simp [l],H.inf _ _ _ (suffix_cons _ _).isInfix h⟩⟩
  · obtain ⟨l,h⟩ := mem_wn.1 hw
    refine ⟨mem_wn.2 ⟨l,H.br_mem h⟩,fun x => mem_wn.2 ⟨by simp [l],?_⟩⟩
    obtain ⟨u,-,⟨r,rfl⟩,hu⟩ := h 0
    exact H.inf _ _ _ ⟨r,[],by simp⟩ (hu x)

open Classical in
/-- The lifts of the branching words of length `m` give branching words of length `2 m + 2`, and twice as
many of them if the step is free. -/
lemma Chain.bn_lift (hm : L ≤ m) : bn A i m*(if Free A i then 2 else 1) ≤ bn A (i+1) (2*m+2) := by
  classical
  set S := wn {w | Br A i w} m
  let G : List Bool → Finset Bool := fun w => Finset.univ.filter fun e => Pd e w ∈ A (i+1)
  have big : ∀ w ∈ S, (if Free A i then 2 else 1) ≤ (G w).card := fun w hw => by
    have mw := H.br_mem (mem_wn.1 hw).2
    split_ifs with f
    · have : G w = Finset.univ := Finset.filter_true_of_mem fun e _ => f e w mw
      rw [this]; rfl
    · obtain ⟨e,he⟩ := (H.lift i w).1 mw
      exact Finset.card_pos.2 ⟨e,Finset.mem_filter.2 ⟨Finset.mem_univ _,he⟩⟩
  have c1 : S.card*(if Free A i then 2 else 1) ≤ (S.sigma G).card := by
    rw [Finset.card_sigma,← smul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ big
  refine c1.trans ?_
  have ch (q : Σ _ : List Bool, Bool) : ∃ u, q ∈ S.sigma G →
      u ∈ wn {w | Br A (i+1) w} (2*m+2) ∧ Pd q.2 q.1 <:+ u := by
    by_cases h : q ∈ S.sigma G
    · obtain ⟨h1,h2⟩ := Finset.mem_sigma.1 h
      obtain ⟨l,b⟩ := mem_wn.1 h1
      have b := H.br_lift b (by omega) (Finset.mem_filter.1 h2).2
      have : (Pd q.2 q.1).length ≤ 2*m+2 := by
        rw [length_Pd]; have := valsum_le q.1; omega
      obtain ⟨u,l,s,hu⟩ := b.long this
      exact ⟨u,fun _ => ⟨mem_wn.2 ⟨l,hu⟩,s⟩⟩
    · exact ⟨[],fun k => absurd k h⟩
  choose f hf using ch
  refine Finset.card_le_card_of_injOn f (fun q hq => (hf q hq).1) fun q hq r hr h => ?_
  have a := (hf q hq).2
  have b := (hf r hr).2
  change f q = f r at h
  rw [← h] at b
  obtain ⟨w,e⟩ := q
  obtain ⟨w',e'⟩ := r
  obtain rfl : e = e' := Pd_last a b
  have l1 := (mem_wn.1 (Finset.mem_sigma.1 hq).1).1
  have l2 := (mem_wn.1 (Finset.mem_sigma.1 hr).1).1
  obtain rfl : w = w' := Pd_comp (l1.trans l2.symm) a b
  rfl

lemma Chain.bn_walk (h : ∃ n, K ≤ bn A i n) (t : ℕ) : ∃ n, K ≤ bn A (i+t) n := by
  classical
  induction t with
  | zero => exact h
  | succ t ih =>
    obtain ⟨n,hn⟩ := ih
    have a := H.bn_lift (i := i+t) (m := n+L) (by omega)
    have b := bn_mono A (i+t) (show n ≤ n+L by omega)
    have c : 1 ≤ (if Free A (i+t) then 2 else 1) := by split_ifs <;> norm_num
    exact ⟨_,(hn.trans (b.trans (Nat.le_mul_of_pos_right _ c))).trans a⟩

/-- With a free step the number of branching words is not bounded. -/
theorem Chain.unbounded (hj : Free A j) (K : ℕ) : ∀ i, ∃ n, 2^K ≤ bn A i n := by
  classical
  induction K with
  | zero => exact fun i => ⟨0,H.bn_pos i 0⟩
  | succ K ih =>
    intro i
    obtain ⟨n,hn⟩ := ih j
    have a := H.bn_lift (i := j) (m := n+L) (by omega)
    rw [ite_eq_left hj] at a
    have b := bn_mono A j (show n ≤ n+L by omega)
    have := H.bn_walk (K := 2^(K+1)) (i := j+1) ⟨_,by rw [pow_succ]; exact (Nat.mul_le_mul_right 2 (hn.trans b)).trans a⟩
      (i+p*(j+1)-(j+1))
    have le : j+1 ≤ p*(j+1) := Nat.le_mul_of_pos_left _ H.pos
    rw [show j+1+(i+p*(j+1)-(j+1)) = i+p*(j+1) by omega] at this
    obtain ⟨m,hm⟩ := this
    exact ⟨m,by rwa [bn_eq (H.per_mul i (j+1))] at hm⟩


end Kolakoski.Internal
