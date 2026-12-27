module

public import ParityLock.Count
public import ParityLock.Lock

@[expose] public section

/-!
# A morphic K has a parity lock

* `few_linear`: if `K` is morphic, then there are finitely many minimal languages in `K`, and each has at
  most `C n` words of length `n`.
* `lock_of_morphic`: suppose that there is no parity lock and that `K` is morphic. Passing to run lengths
  permutes the finitely many minimal languages, and one of them is closed under complements. On its cycle
  one step is free. So the number of branching words is not bounded, and the number of words of length
  `n` grows faster than `C n`.
* `morphic_iff`: the main theorem, for the sequence of the statement.
-/

namespace Kolakoski.Internal

open List

variable {c e : Bool} {u v w : List Bool} {T A B : Set (List Bool)}

lemma val_inj {x y : Bool} (h : val x = val y) : x = y := by
  cases x <;> cases y <;> first | rfl | simp at h

/-- If `K` is morphic, there are finitely many minimal languages, each of at most linear growth. -/
theorem few_linear (h : Morphic kval) : Finite {T // Min T} ∧
    ∀ T, Min T → ∃ C, ∀ n, 1 ≤ n → (wn T n).card ≤ C * n := by
  classical
  obtain ⟨α, fin, σ, a, u, τ, ne, sa, hu, hk⟩ := h
  let ρ : α → Bool := fun b => decide (τ b = 2)
  have hk (m : ℕ) : ∃ N, (it σ m [a]).map ρ = seg 0 (0 + N) := by
    refine ⟨(it σ m [a]).length, ?_⟩
    rw [seg_map]
    refine ext_getElem (by simp) fun i h1 h2 => ?_
    have hi : i < (it σ m [a]).length := by simpa using h1
    have := hk m i hi
    simp only [getElem_map, getElem_range, Nat.zero_add, ρ]
    change decide (τ ((substitute σ)^[m] [a])[i] = 2) = _
    rw [← this, kval]; cases k i <;> rfl
  have len (m : ℕ) : m < (it σ m [a]).length := by
    induction m with
    | zero => exact Nat.one_pos
    | succ m ih =>
      have e : it σ (m + 1) [a] = it σ m [a] ++ it σ m u := by
        rw [it_succ, flatMap_singleton, sa, ← it_app]; rfl
      have : u.length ≤ (it σ m u).length := it_mono ne u (Nat.zero_le m)
      have := length_pos_iff.2 hu
      rw [e, length_append]; omega
  obtain ⟨N, N1, gr, C, M, g⟩ := good_power ne (a := a) (by rw [sa]; exact mem_cons_self)
    fun n => ⟨n, (len n).le⟩
  have FF : Fa (fun b => it σ N [b]) a = Fa σ a := fa_pow (by rw [sa]; exact mem_cons_self) N1
  have fac (w : List α) (hw : w ∈ Fa (fun b => it σ N [b]) a) : w.map ρ ∈ Fac := by
    rw [FF] at hw
    obtain ⟨m, hm⟩ := hw
    obtain ⟨n, hn⟩ := hk m
    exact fac_inf (hm.map ρ) (hn ▸ seg_mem 0 n)
  have occ (w : List Bool) (hw : w ∈ Fac) : ∃ v ∈ Fa (fun b => it σ N [b]) a, w = v.map ρ := by
    obtain ⟨p, hp⟩ := hw
    obtain ⟨n, hn⟩ := hk (p + w.length)
    have l := congrArg length hn
    have := len (p + w.length)
    rw [length_map, length_seg] at l
    have i : w <:+: (it σ (p + w.length) [a]).map ρ := by
      rw [hn, ← hp]
      exact ⟨seg 0 p, seg (p + (seg p (p + w.length)).length) (0 + n), by
        simp only [length_seg]
        rw [seg_append (Nat.zero_le _) (by omega), show p + (p + w.length - p) = p + w.length by omega,
          seg_append (Nat.zero_le _) (by omega)]⟩
    obtain ⟨v, hv, e⟩ := infix_map_iff.1 i
    exact ⟨v, by rw [FF]; exact ⟨_, hv⟩, e⟩
  have np : Np (Fa (fun b => it σ N [b]) a) := fun W hW => by
    obtain ⟨n, hn⟩ := no_powers (W.map ρ) (by simpa using hW)
    refine ⟨n, fun q => ?_⟩
    obtain ⟨p, hp⟩ := fac _ q
    rw [map_flatten, map_replicate] at hp
    exact hn p hp
  have low (T : {T // Min T}) : Low T.1 (Fa (fun b => it σ N [b]) a) ρ :=
    ⟨T.2.inf, T.2.ret, T.2.long, fun v hv => occ v (T.2.sub hv)⟩
  have gap := fun y => g.gap np (x := y)
  choose f gf of hf irr using fun T : {T // Min T} => g.letter (low T) gap
  refine ⟨Finite.of_injective f fun A B e => ?_, fun T hT => ?_⟩
  · have a := g.eq (low A) (gf A) (hf A)
    have b := g.eq (low B) (gf B) (hf B)
    rw [e, ← b] at a
    exact Subtype.ext a
  · obtain ⟨K, hK⟩ := g.count (low ⟨T, hT⟩) gap (gf _) (hf _) (of _) (irr _)
    refine ⟨K, fun n hn => ?_⟩
    obtain ⟨s, hs, cov⟩ := hK n hn
    refine le_trans (Finset.card_le_card fun v hv => ?_) hs
    obtain ⟨l, hv⟩ := mem_wn.1 hv
    exact cov v hv l

/-- Either both lifts of every word stay in `T`, or only one lift of a long word does. -/
lemma two_lifts (hT : Min T) : (∀ e, ∀ w ∈ dn T, Pd e w ∈ T) ∨
    ∃ L, ∀ e w, L ≤ w.length → Pd e w ∈ T → Pd (!e) w ∉ T := by
  by_cases h : ∀ e, ∀ w ∈ dn T, Pd e w ∈ T
  · exact Or.inl h
  · push Not at h
    obtain ⟨d, w₀, h₀, no⟩ := h
    obtain ⟨L, hL⟩ := hT.dn.ret w₀ h₀
    refine Or.inr ⟨L, fun e w l a b => no ?_⟩
    obtain ⟨c, h1, h2⟩ := Pd_infix e (hL w ⟨e, a⟩ l)
    by_cases q : d = c
    · exact q ▸ hT.inf _ _ h1 a
    · have q : d = !c := by revert q; cases c <;> cases d <;> simp
      exact q ▸ hT.inf _ _ h2 b

/-- Without a parity lock there is a minimal language whose complements also occur in `K`. -/
lemma no_lock (h : ∀ n, ¬ Lock n) : ∃ T, Min T ∧ ∀ w ∈ T, w.map (!·) ∈ Fac := by
  obtain ⟨T, hT, sub⟩ := min_in (U := {v | v ∈ Fac ∧ v.map (!·) ∈ Fac}) (fun _ h => h.1)
    (fun u v i ⟨a, b⟩ => ⟨fac_inf i a, fac_inf (i.map _) b⟩) (fun n => by
      have := h (n + 1)
      unfold Lock at this
      push Not at this
      obtain ⟨i, j, e, ne⟩ := this
      rw [seg_cons (a := i) (by omega), seg_cons (a := j) (by omega)] at e
      have e := (cons_eq_cons.1 e).2
      have li : (seg (i + 1) (i + (n + 1))).length = n := by rw [length_seg]; omega
      have a := fac_up (m := i + 1) (w := seg (i + 1) (i + (n + 1))) (Nat.le_add_left 1 i) (by
        rw [li]; congr 1; omega)
      have b := fac_up (m := j + 1) (w := seg (i + 1) (i + (n + 1))) (Nat.le_add_left 1 j) (by
        rw [li, e]; congr 1; omega)
      rw [li] at a b
      have q : (j + 1 + n).bodd = !(i + 1 + n).bodd := by
        simp only [Nat.bodd_add, Nat.bodd_one]
        revert ne; cases i.bodd <;> cases j.bodd <;> cases n.bodd <;> simp
      rw [q, Pd_not] at b
      exact ⟨_, ⟨a, b⟩, by have := le_Pd (i + 1 + n).bodd (seg (i + 1) (i + (n + 1))); omega⟩)
  exact ⟨T, hT, fun w hw => (sub hw).2⟩

/-- The complements of the words of a minimal language. -/
lemma Min.compl (hT : Min T) (h : ∀ w ∈ T, w.map (!·) ∈ Fac) : Min {w | w.map (!·) ∈ T} := by
  have nn (w : List Bool) : (w.map (!·)).map (!·) = w := by
    rw [map_map, show ((!·) ∘ (!·) : Bool → Bool) = id from funext Bool.not_not, map_id]
  refine ⟨fun w hw => nn w ▸ h _ hw, fun u v i hv => hT.inf _ _ (i.map _) hv, fun w hw => ?_,
    fun n => ?_⟩
  · obtain ⟨N, hN⟩ := hT.ret _ hw
    refine ⟨N, fun v hv l => ?_⟩
    have := (hN _ hv (by simpa using l)).map (!·)
    rwa [nn, nn] at this
  · obtain ⟨v, hv, l⟩ := hT.long n
    exact ⟨v.map (!·), by change (v.map _).map _ ∈ T; rwa [nn], by simpa using l⟩

/-- If `K` is morphic, then it has a parity lock. -/
theorem lock_of_morphic (h : Morphic kval) : ∃ n, Lock n := by
  classical
  by_contra! no
  obtain ⟨fin, lin⟩ := few_linear h
  -- passing to run lengths permutes the minimal languages
  let D : {T // Min T} → {T // Min T} := fun T => ⟨dn T.1, T.2.dn⟩
  have surj : Function.Surjective D := fun T => by
    obtain ⟨A, hA, e⟩ := dn_surj T.2
    exact ⟨⟨A, hA⟩, Subtype.ext e⟩
  have inj : Function.Injective D := Finite.injective_iff_surjective.2 surj
  let U := (Equiv.ofBijective D ⟨inj, surj⟩).symm
  have DU (T : {T // Min T}) : D (U T) = T := (Equiv.ofBijective D ⟨inj, surj⟩).apply_symm_apply T
  -- one of them is closed under complements
  obtain ⟨T, hT, comp⟩ := no_lock no
  have self : ∀ w, w.map (!·) ∈ T → w ∈ T := by
    have : (⟨_, hT.compl comp⟩ : {T // Min T}) = ⟨T, hT⟩ := inj (Subtype.ext (by
      ext w; constructor
      · rintro ⟨e, he⟩
        exact ⟨!e, by rw [Pd_not]; exact he⟩
      · rintro ⟨e, he⟩
        refine ⟨!e, ?_⟩
        change (Pd (!e) w).map _ ∈ T
        rwa [← Pd_not, Bool.not_not]))
    intro w hw
    have e := congrArg Subtype.val this
    change {w | w.map (!·) ∈ T} = T at e
    rw [← e]; exact hw
  -- its cycle
  let A : ℕ → {T // Min T} := fun i => U^[i] (D ⟨T, hT⟩)
  have DA (i : ℕ) : dn (A (i + 1)).1 = (A i).1 := by
    have : A (i + 1) = U (A i) := Function.iterate_succ_apply' _ _ _
    rw [this]; exact congrArg Subtype.val (DU _)
  have A1 : (A 1).1 = T := by
    have : A 1 = ⟨T, hT⟩ := inj ((DU _).trans rfl)
    rw [this]
  obtain ⟨p, p0, hp⟩ := U.injective.mem_periodicPts (D ⟨T, hT⟩)
  have per (i : ℕ) : A (i + p) = A i := by
    change U^[i + p] _ = U^[i] _
    rw [Function.iterate_add_apply, hp.eq]
  have per' (i m : ℕ) : A (i + p * m) = A i := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Nat.mul_succ, ← Nat.add_assoc, per, ih]
  have lf (i : ℕ) : ∃ L, (∀ e, ∀ w ∈ (A i).1, Pd e w ∈ (A (i + 1)).1) ∨
      ∀ e w, L ≤ w.length → Pd e w ∈ (A (i + 1)).1 → Pd (!e) w ∉ (A (i + 1)).1 := by
    have := two_lifts (A (i + 1)).2
    rw [DA] at this
    rcases this with h | ⟨L, h⟩
    · exact ⟨0, Or.inl h⟩
    · exact ⟨L, Or.inr h⟩
  choose f hf using lf
  have H : Chain (fun i => (A i).1) p (∑ i ∈ Finset.range p, f i) := by
    refine ⟨fun i => (A i).2.inf, fun i w hw => (A i).2.ext hw, fun i w => ?_, fun i => ?_,
      fun i n => (A i).2.special n, fun i => (A i).2.ret, fun i => congrArg Subtype.val (per i), p0⟩
    · rw [← DA i]; rfl
    · have e0 : A i = A (i % p) := by
        conv_lhs => rw [← Nat.mod_add_div i p, per']
      have e1 : A (i + 1) = A (i % p + 1) := by
        conv_lhs => rw [← Nat.mod_add_div i p, Nat.add_right_comm, per']
      have le : f (i % p) ≤ ∑ i ∈ Finset.range p, f i :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.mod_lt i p0))
      simp only [e0, e1]
      exact (hf (i % p)).imp id fun h e w l => h e w (le.trans l)
  have free : Free (fun i => (A i).1) 0 := by
    intro e w hw
    change w ∈ (A 0).1 at hw
    change Pd e w ∈ (A (0 + 1)).1
    rw [← DA 0] at hw
    rw [Nat.zero_add, A1] at hw ⊢
    obtain ⟨c, hc⟩ := hw
    by_cases q : e = c
    · exact q ▸ hc
    · have q : c = !e := by revert q; cases c <;> cases e <;> simp
      rw [q, Pd_not] at hc
      exact self _ hc
  -- the number of words grows too fast
  obtain ⟨C, hC⟩ := lin _ (A 0).2
  obtain ⟨n₀, h₀⟩ := H.unbounded free (C + 1) 0
  have big : C + 1 ≤ bn (fun i => (A i).1) 0 n₀ := (Nat.lt_two_pow_self).le.trans h₀
  have grow (t : ℕ) : t * (C + 1) ≤ (wn (A 0).1 (n₀ + t)).card := by
    induction t with
    | zero => simp
    | succ t ih =>
      have a := H.diff_ge 0 (n₀ + t)
      have b := bn_mono (fun i => (A i).1) 0 (Nat.le_add_right n₀ t)
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact (Nat.add_le_add ih (big.trans b)).trans a
  have a := grow (C * n₀ + 1)
  have b := hC (n₀ + (C * n₀ + 1)) (by omega)
  have c := a.trans b
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_comm _ C] at c
  omega

lemma lock_iff (h : ℕ) : HasParityLock kval h ↔ Lock h := by
  have ev (i j : ℕ) : (Even i ↔ Even j) ↔ i.bodd = j.bodd := by
    have a := Nat.mod_two_of_bodd i
    have b := Nat.mod_two_of_bodd j
    rw [Nat.even_iff, Nat.even_iff]
    cases h1 : i.bodd <;> cases h2 : j.bodd <;> simp [h1, h2] at a b ⊢ <;> omega
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [ev, seg_eq]
  exact imp_congr_left (forall_congr' fun t => imp_congr_right fun _ => ⟨val_inj, congrArg val⟩)

/-- **The main theorem**, for the sequence of the statement. -/
theorem morphic_iff {K : ℕ → ℕ} (hK : IsKolakoski K) :
    Morphic K ↔ ∃ h ≥ 1, HasParityLock K h := by
  rw [eq_kval hK]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := lock_of_morphic h
    exact ⟨n, lock_pos hn, (lock_iff n).2 hn⟩
  · rintro ⟨h, -, hl⟩
    exact morphic_of_lock ((lock_iff h).1 hl)

end Kolakoski.Internal
