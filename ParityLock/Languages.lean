module

public import ParityLock.Lift

@[expose] public section

/-!
# Minimal languages in K

The paper works with minimal subsystems of the two-sided hull of `K`. Here a minimal subsystem is
represented by the set of its finite words. `Min T` says that `T` is a set of factors of `K` that
contains the factors of its words, contains arbitrarily long words, and in which every word occurs in
every long enough word.

* `exists_min`: every factor-closed set with arbitrarily long words contains such a set.
* `dn T` is the set of the words of run lengths of the words of `T`. It is minimal again (`Min.dn`),
  and every minimal language arises in this way (`dn_surj`).
* `Min.special`: a minimal language has words of every length that can be followed by both letters.
-/

namespace Kolakoski.Internal

open List

variable {c e : Bool} {u v w : List Bool} {T A B U : Set (List Bool)}

/-- Every factor-closed set of words with arbitrarily long members contains one in which every word
occurs in every long enough word. -/
theorem exists_min (hi : ∀ u v, u <:+: v → v ∈ U → u ∈ U) (hl : ∀ n, ∃ v ∈ U, n ≤ v.length) :
    ∃ T ⊆ U, (∀ u v, u <:+: v → v ∈ T → u ∈ T) ∧
      (∀ w ∈ T, ∃ N, ∀ v ∈ T, N ≤ v.length → w <:+: v) ∧ ∀ n, ∃ v ∈ T, n ≤ v.length := by
  classical
  obtain ⟨f, hf⟩ := exists_surjective_nat (List Bool)
  let av : ℕ → Set (List Bool) → Set (List Bool) := fun n T => {v | v ∈ T ∧ ¬ f n <:+: v}
  let lg : Set (List Bool) → Prop := fun T => ∀ m, ∃ v ∈ T, m ≤ v.length
  let st : ℕ → Set (List Bool) → Set (List Bool) := fun n T => if lg (av n T) then av n T else T
  let S : ℕ → Set (List Bool) := fun n =>
    Nat.rec (motive := fun _ => Set (List Bool)) U st n
  have s1 (n : ℕ) (T : Set (List Bool)) : st n T = if lg (av n T) then av n T else T := rfl
  have S1 (n : ℕ) : S (n + 1) = if lg (av n (S n)) then av n (S n) else S n := s1 n (S n)
  have si (n : ℕ) : ∀ u v, u <:+: v → v ∈ S n → u ∈ S n := by
    induction n with
    | zero => exact hi
    | succ n ih =>
      intro u v h hv
      rw [S1] at hv ⊢
      split_ifs at hv ⊢
      · exact ⟨ih u v h hv.1, fun q => hv.2 (q.trans h)⟩
      · exact ih u v h hv
  have sl (n : ℕ) : ∀ m, ∃ v ∈ S n, m ≤ v.length := by
    induction n with
    | zero => exact hl
    | succ n ih =>
      rw [S1]
      split_ifs with h
      · exact h
      · exact ih
  have sm : Antitone S := antitone_nat_of_succ_le fun n v hv => by
    rw [S1] at hv
    split_ifs at hv
    · exact hv.1
    · exact hv
  refine ⟨⋂ n, S n, Set.iInter_subset S 0, fun u v h hv => ?_, fun w hw => ?_, fun n => ?_⟩
  · exact Set.mem_iInter.2 fun n => si n u v h (Set.mem_iInter.1 hv n)
  · obtain ⟨n, rfl⟩ := hf w
    have h1 := Set.mem_iInter.1 hw (n + 1)
    rw [S1] at h1
    split_ifs at h1 with h
    · exact absurd infix_rfl h1.2
    · obtain ⟨N, hN⟩ := not_forall.1 h
      refine ⟨N, fun v hv l => ?_⟩
      by_contra q
      exact hN ⟨v, ⟨Set.mem_iInter.1 hv n, q⟩, l⟩
  · by_contra! q
    have ex (v : List Bool) : ∃ m, v.length = n → v ∉ S m := by
      by_cases l : v.length = n
      · by_contra! h
        exact absurd (q v (Set.mem_iInter.2 fun m => (h m).2)) (by omega)
      · exact ⟨0, fun h => absurd h l⟩
    choose g hg using ex
    obtain ⟨M, hM⟩ := ((finite_length_eq Bool n).image g).bddAbove
    obtain ⟨v, hv, l⟩ := sl M n
    have lt : (v.take n).length = n := by rw [length_take]; omega
    exact hg _ lt (sm (hM ⟨_, lt, rfl⟩) (si M _ _ (take_prefix n v).isInfix hv))

/-- A minimal language in `K`. -/
structure Min (T : Set (List Bool)) : Prop where
  sub : T ⊆ Fac
  inf : ∀ u v, u <:+: v → v ∈ T → u ∈ T
  ret : ∀ w ∈ T, ∃ N, ∀ v ∈ T, N ≤ v.length → w <:+: v
  long : ∀ n, ∃ v ∈ T, n ≤ v.length

lemma min_in (hs : U ⊆ Fac) (hi : ∀ u v, u <:+: v → v ∈ U → u ∈ U)
    (hl : ∀ n, ∃ v ∈ U, n ≤ v.length) : ∃ T, Min T ∧ T ⊆ U := by
  obtain ⟨T, h, a, b, c⟩ := exists_min hi hl
  exact ⟨T, ⟨h.trans hs, a, b, c⟩, h⟩

/-- There is no minimal language strictly inside another one. -/
lemma Min.eq (hA : Min A) (hB : Min B) (h : A ⊆ B) : A = B := by
  refine h.antisymm fun w hw => ?_
  obtain ⟨N, hN⟩ := hB.ret w hw
  obtain ⟨v, hv, l⟩ := hA.long N
  exact hA.inf _ _ (hN v (h hv) l) hv

/-- A word of a minimal language can be extended on both sides. -/
lemma Min.ext (hT : Min T) (hw : w ∈ T) : ∃ a b, a :: (w ++ [b]) ∈ T := by
  obtain ⟨N, hN⟩ := hT.ret w hw
  obtain ⟨v, hv, l⟩ := hT.long (N + 2)
  cases v with
  | nil => simp at l
  | cons a v =>
    rcases eq_nil_or_concat' v with rfl | ⟨v, b, rfl⟩
    · simp at l
    · simp only [length_cons, length_append, length_nil] at l
      obtain ⟨s, t, rfl⟩ := hN v (hT.inf _ _ ⟨[a], [b], by simp⟩ hv) (by omega)
      obtain ⟨s', a', hs⟩ : ∃ s' a', a :: s = s' ++ [a'] := by
        rcases eq_nil_or_concat' (a :: s) with h | ⟨s', a', h⟩
        · simp at h
        · exact ⟨s', a', h⟩
      obtain ⟨b', t', ht⟩ : ∃ b' t', t ++ [b] = b' :: t' := by
        cases h : t ++ [b] with
        | nil => simp at h
        | cons b' t' => exact ⟨b', t', rfl⟩
      refine ⟨a', b', hT.inf _ _ ⟨s', t', ?_⟩ hv⟩
      calc s' ++ a' :: (w ++ [b']) ++ t' = (s' ++ [a']) ++ w ++ (b' :: t') := by simp
        _ = _ := by rw [← hs, ← ht]; simp

/-! ### Run lengths -/

/-- The words of run lengths of the words of `T`. -/
def dn (T : Set (List Bool)) : Set (List Bool) := {w | ∃ e, Pd e w ∈ T}

lemma dn_sub (h : T ⊆ Fac) : dn T ⊆ Fac := by
  rintro w ⟨e, he⟩
  obtain ⟨p, hp⟩ := h he
  obtain ⟨m, -, -, a, -⟩ := fac_down hp
  exact ⟨m, a⟩

theorem Min.dn (hT : Min T) : Min (dn T) where
  sub := dn_sub hT.sub
  inf u v h := by
    rintro ⟨e, he⟩
    obtain ⟨c, hc, -⟩ := Pd_infix e h
    exact ⟨c, hT.inf _ _ hc he⟩
  ret := by
    rintro w ⟨e, he⟩
    obtain ⟨N, hN⟩ := hT.ret _ he
    refine ⟨N, ?_⟩
    rintro v ⟨c, hc⟩ l
    exact Pd_inf_rev (hN _ hc (by have := le_Pd c v; omega)) (hT.sub hc)
  long n := by
    obtain ⟨v, hv, l⟩ := hT.long (2 * n + 6)
    obtain ⟨p, hp⟩ := hT.sub hv
    obtain ⟨j, j1, h1, h2⟩ := near p
    have h3 := P_add_two j n
    have h4 := P_mono (Nat.le_add_right j n)
    have ls : (seg j (j + n)).length = n := by rw [length_seg]; omega
    refine ⟨seg j (j + n), ⟨(j + n).bodd, ?_⟩, ls.ge⟩
    refine hT.inf _ _ ?_ hv
    have hb : ((j + n).bodd ^^ n.bodd) = j.bodd := by
      rw [Nat.bodd_add]; cases j.bodd <;> cases n.bodd <;> rfl
    have key : seg (P j - 1) (P (j + n) + 1) = Pd (j + n).bodd (seg j (j + n)) := by
      rw [Pd_eq, ls, hb, seg_snoc (by omega), seg_cons (by omega), k_prev j1, k_P,
        show P j - 1 + 1 = P j by omega, ← E_seg (Nat.le_add_right _ _)]; rfl
    rw [← key, ← hp]
    refine ⟨seg p (P j - 1), seg (P (j + n) + 1) (p + v.length), ?_⟩
    rw [seg_append (by omega) (by omega), seg_append (by omega) (by omega)]

/-- Every minimal language consists of the run lengths of a minimal language. -/
theorem dn_surj (hT : Min T) : ∃ A, Min A ∧ Internal.dn A = T := by
  obtain ⟨A, hA, sub⟩ := min_in (U := {v | ∃ e, ∃ w ∈ T, Pd e w ∈ Fac ∧ v <:+: Pd e w})
    (fun v ⟨e, w, _, h, i⟩ => fac_inf i h)
    (fun u v i ⟨e, w, a, b, h⟩ => ⟨e, w, a, b, i.trans h⟩) (fun n => by
      obtain ⟨v, hv, l⟩ := hT.long (n + 1)
      obtain ⟨p, hp⟩ := hT.sub hv
      cases v with
      | nil => simp at l
      | cons a v =>
        rw [length_cons, seg_cons (by omega)] at hp
        have hp := (cons_eq_cons.1 hp).2
        rw [show p + (v.length + 1) = p + 1 + v.length by omega] at hp
        have up := fac_up (Nat.le_add_left 1 p) hp
        refine ⟨_, ⟨_, v, hT.inf _ _ (suffix_cons a v).isInfix hv, up, infix_rfl⟩, ?_⟩
        have := le_Pd (p + 1 + v.length).bodd v
        rw [length_cons] at l; omega)
  refine ⟨A, hA, hA.dn.eq hT ?_⟩
  rintro u ⟨e, hu⟩
  obtain ⟨c, w, hw, hf, i⟩ := sub hu
  exact hT.inf _ _ (Pd_inf_rev i hf) hw

/-! ### Words that can be followed by both letters -/

/-- A minimal language is not periodic, so for every length it has a word that can be followed by
both letters. -/
theorem Min.special (hT : Min T) (n : ℕ) : ∃ w, w.length = n ∧ ∀ z, w ++ [z] ∈ T := by
  classical
  by_contra! q
  have det (w : List Bool) (l : w.length = n) (y z : Bool) (hy : w ++ [y] ∈ T)
      (hz : w ++ [z] ∈ T) : y = z := by
    obtain ⟨x, hx⟩ := q w l
    cases x <;> cases y <;> cases z <;> first | rfl | exact absurd hy hx | exact absurd hz hx
  -- a common bound for all periods up to `M`
  obtain ⟨M, hM⟩ : ∃ M, (finite_length_eq Bool n).toFinset.card = M := ⟨_, rfl⟩
  have np (r : ℕ) : ∃ B, 1 ≤ r → ∀ a, ∃ t < B, k (a + t) ≠ k (a + r + t) := by
    by_cases h : 1 ≤ r
    · obtain ⟨B, hB⟩ := no_period r h; exact ⟨B, fun _ => hB⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose f hf using np
  let B := ∑ r ∈ Finset.range (M + 1), f r
  obtain ⟨v, hv, l⟩ := hT.long (M + M + n + B + 1)
  obtain ⟨p, hp⟩ := hT.sub hv
  have win (a m : ℕ) (h1 : p ≤ a) (h2 : a + m ≤ p + v.length) : seg a (a + m) ∈ T := by
    refine hT.inf _ _ ?_ hv
    rw [← hp]
    exact ⟨seg p a, seg (a + m) (p + v.length), by
      rw [seg_append h1 (Nat.le_add_right _ _), seg_append (by omega) h2]⟩
  obtain ⟨i, hi, j, hj, ne, e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (M + 1)) (t := (finite_length_eq Bool n).toFinset)
    (by rw [hM, Finset.card_range]; exact Nat.lt_succ_self M)
    (f := fun i => seg (p + i) (p + i + n)) (fun i _ => by simp [length_seg])
  wlog ij : i < j generalizing i j
  · exact this j hj i hi ne.symm e.symm (by omega)
  have hi := Finset.mem_range.1 hi
  have hj := Finset.mem_range.1 hj
  have same (t : ℕ) (ht : t ≤ B) : seg (p + i + t) (p + i + t + n) = seg (p + j + t) (p + j + t + n) ∧
      k (p + i + t + n) = k (p + j + t + n) := by
    have last (t : ℕ) (ht : t ≤ B)
        (h : seg (p + i + t) (p + i + t + n) = seg (p + j + t) (p + j + t + n)) :
        k (p + i + t + n) = k (p + j + t + n) := by
      refine det (seg (p + i + t) (p + i + t + n)) (by simp [length_seg]) _ _ ?_ ?_
      · rw [← seg_snoc (Nat.le_add_right _ _)]; exact win _ (n + 1) (by omega) (by omega)
      · rw [h, ← seg_snoc (Nat.le_add_right _ _)]; exact win _ (n + 1) (by omega) (by omega)
    induction t with
    | zero => exact ⟨e, last 0 ht e⟩
    | succ t ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have h : seg (p + i + (t + 1)) (p + i + (t + 1) + n) =
          seg (p + j + (t + 1)) (p + j + (t + 1) + n) := by
        have a' := seg_eq.1 a
        refine seg_eq.2 fun s hs => ?_
        rcases Nat.lt_or_ge (s + 1) n with h | h
        · have := a' (s + 1) h
          rwa [show p + i + t + (s + 1) = p + i + (t + 1) + s by omega,
            show p + j + t + (s + 1) = p + j + (t + 1) + s by omega] at this
        · rwa [show p + i + t + n = p + i + (t + 1) + s by omega,
            show p + j + t + n = p + j + (t + 1) + s by omega] at b
      exact ⟨h, last _ ht h⟩
  obtain ⟨t, ht, no⟩ := hf (j - i) (by omega) (p + i + n)
  have le : f (j - i) ≤ B :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (by omega))
  refine no ?_
  have := (same t (by omega)).2
  rwa [Nat.add_right_comm, show p + j + t + n = p + i + n + (j - i) + t by omega] at this

end Kolakoski.Internal
