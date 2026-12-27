module

public import ParityLock.Powers

@[expose] public section

/-!
# Words of run lengths and their lifts

A word `w` of consecutive terms of `K` gives the lengths of consecutive runs of `K`. `Pd e w` is the
word of these runs together with the letter before them and the letter after them, where the letter
after them is `e`. The other choice of `e` gives the complement (`Pd_not`).

`Fac` is the set of all factors of `K`. `fac_down` reads the run lengths of a factor `Pd e w`, and
`fac_up` writes the runs with given lengths.
-/

namespace Kolakoski.Internal

open List

variable {c d e x : Bool} {t u v w z : List Bool} {m n p : ℕ}

/-- The complete runs with lengths `w`, with one letter before them and the letter `e` after them. -/
def Pd (e : Bool) (w : List Bool) : List Bool :=
  (!(e ^^ w.length.bodd)) :: (E (e ^^ w.length.bodd) w ++ [e])

lemma Pd_eq (e : Bool) (w : List Bool) :
    Pd e w = (!(e ^^ w.length.bodd)) :: (E (e ^^ w.length.bodd) w ++ [e]) := rfl

lemma length_Pd (e : Bool) (w : List Bool) : (Pd e w).length = valsum w + 2 := by
  rw [Pd_eq]; simp [length_E]

lemma Pd_snoc (d : Bool) (u : List Bool) (x : Bool) :
    Pd (!d) (u ++ [x]) = Pd d u ++ (if x then [d,!d] else [!d]) := by
  have h : ((!d) ^^ (u ++ [x]).length.bodd) = (d ^^ u.length.bodd) := by
    rw [length_append,length_singleton,Nat.bodd_succ]; cases d <;> cases u.length.bodd <;> rfl
  rw [Pd_eq,Pd_eq,h,E_append]
  have : ((d ^^ u.length.bodd) ^^ u.length.bodd) = d := by cases d <;> cases u.length.bodd <;> rfl
  rw [this]
  cases x <;> simp [E,val]

lemma Pd_cons (e x : Bool) (t : List Bool) :
    Pd e (x :: t) = (if x then [e ^^ t.length.bodd] else []) ++
      ((e ^^ t.length.bodd) ^^ x) :: Pd e t := by
  have h : (e ^^ (x :: t).length.bodd) = !(e ^^ t.length.bodd) := by
    rw [length_cons,Nat.bodd_succ]; cases e <;> cases t.length.bodd <;> rfl
  rw [Pd_eq,Pd_eq,h]
  cases x <;> simp [E,val,replicate_succ]

/-- One end of a word determines the letters that were expanded. -/
lemma Pd_comp : ∀ {w w' : List Bool}, w.length = w'.length → Pd e w <:+ z → Pd e w' <:+ z → w = w'
  | [], [], _, _, _ => rfl
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | x :: t, x' :: t', h, a, b => by
    rw [Pd_cons] at a b
    have a' := (suffix_append _ _).trans a
    have b' := (suffix_append _ _).trans b
    obtain rfl := Pd_comp (by simpa using h) ((suffix_cons _ _).trans a') ((suffix_cons _ _).trans b')
    have q := (suffix_of_suffix_length_le a' b' (by simp)).eq_of_length (by simp)
    have q := (cons_eq_cons.1 q).1
    rw [show x = x' by revert q; cases (e ^^ t.length.bodd) <;> cases x <;> cases x' <;> simp]

lemma Pd_last (h : Pd e u <:+ z) (h' : Pd c v <:+ z) : e = c := by
  obtain ⟨r,hr⟩ := h
  obtain ⟨s,hs⟩ := h'
  rw [Pd_eq] at hr hs
  have q : (r ++ (!(e ^^ u.length.bodd)) :: E (e ^^ u.length.bodd) u) ++ [e] =
      (s ++ (!(c ^^ v.length.bodd)) :: E (c ^^ v.length.bodd) v) ++ [c] := by
    rw [append_assoc,append_assoc]; exact hr.trans hs.symm
  simpa using (append_inj' q rfl).2

lemma le_Pd (e : Bool) (w : List Bool) : w.length+2 ≤ (Pd e w).length := by
  rw [length_Pd]; have := length_le_valsum w; omega

lemma E_not (b : Bool) (w : List Bool) : E (!b) w = (E b w).map (!·) := by
  induction w generalizing b with
  | nil => rfl
  | cons x w ih => rw [E_cons, E_cons, map_append, map_replicate, ih]

/-- The two lifts of a word are complements of each other. -/
lemma Pd_not (e : Bool) (w : List Bool) : Pd (!e) w = (Pd e w).map (!·) := by
  have h : ((!e) ^^ w.length.bodd) = !(e ^^ w.length.bodd) := by
    cases e <;> cases w.length.bodd <;> rfl
  rw [Pd_eq, Pd_eq, h, E_not]; simp

lemma Pd_suffix (e : Bool) (h : u <:+ v) : Pd e u <:+ Pd e v := by
  obtain ⟨s, rfl⟩ := h
  induction s with
  | nil => exact suffix_rfl
  | cons x s ih =>
    rw [cons_append, Pd_cons]
    exact ih.trans ((suffix_cons _ _).trans (suffix_append _ _))

lemma Pd_prefix (e : Bool) (h : u <+: v) : ∃ c, Pd c u <+: Pd e v := by
  obtain ⟨t, rfl⟩ := h
  induction t using List.reverseRecOn generalizing e with
  | nil => exact ⟨e, by rw [append_nil]⟩
  | append_singleton t x ih =>
    obtain ⟨c, hc⟩ := ih (!e)
    refine ⟨c, hc.trans ?_⟩
    have := Pd_snoc (!e) (u ++ t) x
    rw [Bool.not_not, append_assoc] at this
    rw [this]; exact prefix_append _ _

/-- The lifts of a factor. -/
lemma Pd_infix (e : Bool) (h : u <:+: v) :
    ∃ c, Pd c u <:+: Pd e v ∧ Pd (!c) u <:+: Pd (!e) v := by
  obtain ⟨z, h1, h2⟩ := infix_iff_prefix_suffix.1 h
  obtain ⟨c, hc⟩ := Pd_prefix e h1
  have := hc.isInfix.trans (Pd_suffix e h2).isInfix
  exact ⟨c, this, by rw [Pd_not, Pd_not]; exact this.map _⟩

/-! ### Factors of K -/

/-- The set of all factors of `K`. -/
def Fac : Set (List Bool) := {w | ∃ p, seg p (p + w.length) = w}

/-- A factor of a word of `K` occurs inside of it. -/
lemma seg_sub (h : u <:+: v) (hp : seg p (p + v.length) = v) :
    ∃ q, p ≤ q ∧ q + u.length ≤ p + v.length ∧ seg q (q + u.length) = u := by
  obtain ⟨s, t, rfl⟩ := h
  simp only [length_append] at hp ⊢
  refine ⟨p + s.length, Nat.le_add_right _ _, by omega, ?_⟩
  rw [← seg_append (a := p) (b := p + s.length + u.length) (by omega) (by omega),
    ← seg_append (a := p) (b := p + s.length) (by omega) (by omega)] at hp
  have := append_inj hp (by simp [length_seg])
  exact (append_inj this.1 (by simp [length_seg])).2

lemma fac_inf (h : u <:+: v) (hv : v ∈ Fac) : u ∈ Fac := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨q, -, -, hq⟩ := seg_sub h hp
  exact ⟨q, hq⟩

lemma seg_mem (a n : ℕ) : seg a (a + n) ∈ Fac :=
  ⟨a, by rw [length_seg, Nat.add_sub_cancel_left]⟩

lemma E_head (b : Bool) (w : List Bool) :
    ∃ r, E b w ++ [b ^^ w.length.bodd] = b :: r := by
  cases w with
  | nil => exact ⟨[], by simp⟩
  | cons x w => cases x <;> exact ⟨_, rfl⟩

/-- Reading complete runs, from the start of a run. -/
lemma read : ∀ (w : List Bool) (m : ℕ),
    seg (P m) (P m + valsum w + 1) = E m.bodd w ++ [m.bodd ^^ w.length.bodd] →
      seg m (m + w.length) = w ∧ P (m + w.length) = P m + valsum w
  | [], m, _ => ⟨seg_self m, rfl⟩
  | x :: w, m, h => by
    have vs : valsum (x :: w) = val x + valsum w := by simp [valsum]
    have ph : (m.bodd ^^ (x :: w).length.bodd) = ((m + 1).bodd ^^ w.length.bodd) := by
      rw [length_cons, Nat.bodd_succ, Nat.bodd_succ]
      cases m.bodd <;> cases w.length.bodd <;> rfl
    rw [vs, ph, E_cons, ← Nat.bodd_succ, append_assoc,
      ← seg_append (b := P m + val x) (by omega) (by omega)] at h
    obtain ⟨h1, h2⟩ := append_inj h (by simp [length_seg])
    have kx : k m = x := by
      rw [k_read]
      cases x
      · obtain ⟨r, hr⟩ := E_head (m + 1).bodd w
        rw [hr, seg_cons (by omega)] at h2
        have := (cons_eq_cons.1 h2).1
        rw [val_false] at this
        rw [this, Nat.bodd_succ]; cases m.bodd <;> rfl
      · rw [val_true, seg_cons (by omega), seg_cons (by omega)] at h1
        have := (cons_eq_cons.1 (cons_eq_cons.1 h1).2).1
        rw [this]; simp
    have pm : P (m + 1) = P m + val x := by rw [P_succ, kx]
    rw [← pm, show P m + (val x + valsum w) + 1 = P (m + 1) + valsum w + 1 by omega] at h2
    obtain ⟨a, b⟩ := read w (m + 1) h2
    have e : m + (x :: w).length = m + 1 + w.length := by rw [length_cons]; omega
    rw [e]
    exact ⟨by rw [seg_cons (by omega), a, kx], by rw [b, pm, vs]; omega⟩

/-- The run lengths of a lift that occurs in `K` occur in `K`. -/
theorem fac_down (h : seg p (p + (Pd e w).length) = Pd e w) :
    ∃ m, 1 ≤ m ∧ P m = p + 1 ∧ seg m (m + w.length) = w ∧
      P (m + w.length) = p + 1 + valsum w := by
  obtain ⟨c, hc⟩ : ∃ c, c = (e ^^ w.length.bodd) := ⟨_, rfl⟩
  have he : e = (c ^^ w.length.bodd) := by rw [hc]; cases e <;> cases w.length.bodd <;> rfl
  rw [length_Pd, Pd_eq, ← hc, seg_cons (by omega)] at h
  obtain ⟨h1, h2⟩ := cons_eq_cons.1 h
  rw [he] at h2
  have h3 := h2
  obtain ⟨r, hr⟩ := E_head c w
  rw [hr, seg_cons (by omega)] at h3
  have h3 := (cons_eq_cons.1 h3).1
  obtain ⟨m, m1, hm⟩ := next_start (x := p) (by rw [h1, h3]; cases c <;> simp)
  have mb : m.bodd = c := by rw [← k_P, hm, h3]
  obtain ⟨a, b⟩ := read w m (by
    rw [hm, mb, ← h2]; congr 1; omega)
  exact ⟨m, m1, hm, a, by rw [b, hm]⟩

/-- Writing the runs `m, …, m + n - 1`. -/
theorem fac_up (hm : 1 ≤ m) (h : seg m (m + w.length) = w) : Pd (m + w.length).bodd w ∈ Fac := by
  have hb : ((m + w.length).bodd ^^ w.length.bodd) = m.bodd := by
    rw [Nat.bodd_add]; cases m.bodd <;> cases w.length.bodd <;> rfl
  have a1 := P_mono (Nat.le_add_right m w.length)
  have a0 : 0 < P m := lt_of_lt_of_le hm (le_P m)
  have key : seg (P m - 1) (P (m + w.length) + 1) = Pd (m + w.length).bodd w := by
    rw [Pd_eq, hb, seg_snoc (by omega), seg_cons (by omega), k_prev hm, k_P,
      show P m - 1 + 1 = P m by omega, ← E_seg (Nat.le_add_right _ _), h]; rfl
  refine ⟨P m - 1, ?_⟩
  rw [← key, length_seg]; congr 1; omega

/-- If a lift occurs inside another one, then so do the run lengths. -/
lemma Pd_inf_rev (h : Pd e u <:+: Pd c v) (hv : Pd c v ∈ Fac) : u <:+: v := by
  obtain ⟨p, hp⟩ := hv
  obtain ⟨q, h1, h2, hq⟩ := seg_sub h hp
  obtain ⟨m, -, a1, a2, a3⟩ := fac_down hp
  obtain ⟨n, -, b1, b2, b3⟩ := fac_down hq
  rw [length_Pd, length_Pd] at h2
  have l1 : m ≤ n := by
    by_contra h; have := P_lt (not_le.1 h); omega
  have l2 : n + u.length ≤ m + v.length := by
    by_contra h; have := P_lt (not_le.1 h); omega
  rw [← a2, ← b2]
  refine ⟨seg m n, seg (n + u.length) (m + v.length), ?_⟩
  rw [seg_append l1 (Nat.le_add_right _ _), seg_append (by omega) l2]

end Kolakoski.Internal
