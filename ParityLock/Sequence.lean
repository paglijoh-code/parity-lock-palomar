module

public import ParityLock.Words

@[expose] public section

/-!
# The sequence K, its run ends and its segments

`k x` is term `x` of the Kolakoski sequence (numbered from 0), written as a Boolean. It is built
from the prefixes `12, 122, 12211, …`, each of which is the run expansion of the one before.

* `P x` is the sum of the first `x` terms. It is the position at which run `x` starts.
* `seg a b` is the word of the terms at positions `a ≤ x < b`.
* `kval` is the sequence with values 1 and 2; it is the only one with the property `IsKolakoski`.
* `E_pre`: the run expansion of `K` is `K`.
* `E_seg`: the run expansion of `seg a b` is `seg (P a) (P b)`.
-/

namespace Kolakoski.Internal

open List

/-! ### Prefixes -/

/-- The prefix chain `12, 122, 12211, …` (each is the run expansion of the last, first letter 1). -/
def kp : ℕ → List Bool
  | 0 => [false, true]
  | m + 1 => E false (kp m)

/-- The first `kp m` of length at least `n` (search with fuel `n`). -/
def kpUntil (n : ℕ) : List Bool := go n (kp 0)
where
  go : ℕ → List Bool → List Bool
    | 0, w => w
    | f + 1, w => if n ≤ w.length then w else go f (E false w)

/-- The first `x` letters of `K`. -/
def pre (x : ℕ) : List Bool := (kpUntil x).take x

/-- Term `x` of the Kolakoski sequence, numbered from 0 (`false` is 1, `true` is 2). -/
def k (x : ℕ) : Bool := (pre (x + 1)).getD x false

/-- `P x = Σ_{j<x} k_j`. -/
def P (x : ℕ) : ℕ := valsum (pre x)

/-- The terms of `K` at positions `a ≤ x < b`. -/
def seg (a b : ℕ) : List Bool := (pre b).drop a

/-! ### Basic facts about the prefixes -/

lemma valsum_append (u v : List Bool) : valsum (u ++ v) = valsum u + valsum v := by
  simp [valsum]

lemma valsum_eq (w : List Bool) : valsum w = w.length + w.count true := by
  induction w with
  | nil => simp [valsum]
  | cons x w ih =>
    cases x <;> simp_all [valsum] <;> omega

lemma length_le_valsum (w : List Bool) : w.length ≤ valsum w := by
  rw [valsum_eq]; omega

lemma valsum_le (w : List Bool) : valsum w ≤ 2 * w.length := by
  rw [valsum_eq]; have := count_le_length (a := true) (l := w); omega

lemma E_prefix {u v : List Bool} (h : u <+: v) (b : Bool) : E b u <+: E b v := by
  obtain ⟨t, rfl⟩ := h
  rw [E_append]; exact prefix_append _ _

lemma kp_prefix_succ (m : ℕ) : kp m <+: kp (m + 1) := by
  induction m with
  | zero => exact ⟨[true], rfl⟩
  | succ m ih => exact E_prefix ih false

lemma kp_prefix {m m' : ℕ} (h : m ≤ m') : kp m <+: kp m' := by
  induction h with
  | refl => exact prefix_refl _
  | step _ ih => exact ih.trans (kp_prefix_succ _)

lemma true_mem_kp (m : ℕ) : true ∈ kp m :=
  (kp_prefix (Nat.zero_le m)).subset (by simp [kp])

lemma length_kp (m : ℕ) : m + 2 ≤ (kp m).length := by
  induction m with
  | zero => simp [kp]
  | succ m ih =>
    rw [kp, length_E, valsum_eq]
    have := count_pos_iff.2 (true_mem_kp m)
    omega

lemma kpUntil_go (n f m : ℕ) :
    ∃ m', kpUntil.go n f (kp m) = kp m' ∧ (n ≤ (kp m').length ∨ m' = m + f) := by
  induction f generalizing m with
  | zero => exact ⟨m, rfl, Or.inr rfl⟩
  | succ f ih =>
    simp only [kpUntil.go]
    split_ifs with h
    · exact ⟨m, rfl, Or.inl h⟩
    · obtain ⟨m', h1, h2⟩ := ih (m + 1)
      refine ⟨m', h1, ?_⟩
      rcases h2 with h2 | h2
      · exact Or.inl h2
      · right; omega

lemma kpUntil_spec (n : ℕ) : ∃ m, kpUntil n = kp m ∧ n ≤ (kp m).length := by
  obtain ⟨m', h1, h2⟩ := kpUntil_go n n 0
  refine ⟨m', h1, ?_⟩
  rcases h2 with h2 | h2
  · exact h2
  · have := length_kp m'; omega

lemma take_of_prefix {u v : List Bool} (h : u <+: v) {x : ℕ} (hx : x ≤ u.length) :
    u.take x = v.take x := by
  obtain ⟨t, rfl⟩ := h
  rw [take_append_of_le_length hx]

/-- `pre x` is the first `x` letters of any long enough `kp m`. -/
lemma pre_eq {x m : ℕ} (hx : x ≤ (kp m).length) : pre x = (kp m).take x := by
  obtain ⟨m', h1, h2⟩ := kpUntil_spec x
  rw [pre, h1]
  rcases le_total m m' with h | h
  · exact (take_of_prefix (kp_prefix h) hx).symm
  · exact take_of_prefix (kp_prefix h) h2

lemma pre_eq' (x : ℕ) : pre x = (kp x).take x :=
  pre_eq (by have := length_kp x; omega)

lemma length_pre (x : ℕ) : (pre x).length = x := by
  rw [pre_eq', length_take]; have := length_kp x; omega

lemma pre_take {a b : ℕ} (h : a ≤ b) : pre a = (pre b).take a := by
  rw [pre_eq (m := b) (by have := length_kp b; omega), pre_eq' b, take_take, min_eq_left h]

lemma pre_succ (x : ℕ) : pre (x + 1) = pre x ++ [k x] := by
  have h1 := pre_take (Nat.le_succ x)
  have hl := length_pre (x + 1)
  conv_lhs => rw [← take_append_drop x (pre (x + 1))]
  rw [← h1]
  congr 1
  have : (pre (x + 1)).drop x = [(pre (x + 1))[x]'(by omega)] := by
    apply List.ext_getElem
    · simp [hl]
    · intro i h1 h2
      simp at h2; subst h2; simp
  rw [this, k]
  rw [getD_eq_getElem?_getD, getElem?_eq_getElem (by omega)]; rfl

/-- **Self-reading.** The run expansion of `K` (first letter 1) is `K`. -/
lemma E_pre (x : ℕ) : E false (pre x) = pre (P x) := by
  have hpre : E false (pre x) <+: kp (x + 1) := by
    rw [pre_eq', kp]
    exact E_prefix (take_prefix x _) false
  have hl : (E false (pre x)).length = P x := length_E _ _
  rw [prefix_iff_eq_take.1 hpre, hl]
  exact (pre_eq (by rw [← hl]; exact hpre.length_le)).symm

lemma val_pos (x : Bool) : 0 < val x := by cases x <;> simp

lemma P_succ (x : ℕ) : P (x + 1) = P x + val (k x) := by
  simp [P, pre_succ, valsum]

lemma P_zero : P 0 = 0 := by simp [P, pre, valsum]

lemma le_P (x : ℕ) : x ≤ P x := by
  have := length_le_valsum (pre x); rwa [length_pre] at this

lemma P_mono : Monotone P := by
  intro a b h
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [P_succ]; omega

/-! ### Segments -/

lemma pre_append_seg {a b : ℕ} (h : a ≤ b) : pre a ++ seg a b = pre b := by
  rw [seg, pre_take h, take_append_drop]

lemma length_seg (a b : ℕ) : (seg a b).length = b - a := by
  simp [seg, length_pre]

lemma seg_self (a : ℕ) : seg a a = [] := by
  simp [seg, length_pre]

lemma seg_append {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) : seg a b ++ seg b c = seg a c := by
  have e1 := pre_append_seg h1
  have e2 := pre_append_seg h2
  have e3 := pre_append_seg (h1.trans h2)
  rw [← e1, append_assoc] at e2
  rw [← e3] at e2
  exact append_cancel_left e2

lemma seg_single (a : ℕ) : seg a (a + 1) = [k a] := by
  have := pre_append_seg (Nat.le_succ a)
  rw [pre_succ] at this
  exact append_cancel_left this

lemma seg_snoc {a b : ℕ} (h : a ≤ b) : seg a (b + 1) = seg a b ++ [k b] := by
  rw [← seg_append h (Nat.le_succ b), seg_single]

lemma seg_cons {a b : ℕ} (h : a < b) : seg a b = k a :: seg (a + 1) b := by
  rw [← seg_append (Nat.le_succ a) h, seg_single]; rfl

/-- **Self-reading, one run.** Run `x` has `k x` terms, all equal to `1 + (x mod 2)`. -/
lemma seg_run (x : ℕ) : seg (P x) (P (x + 1)) = replicate (val (k x)) x.bodd := by
  have h1 : pre (P (x + 1)) = pre (P x) ++ replicate (val (k x)) x.bodd := by
    rw [← E_pre, pre_succ, E_append, ← E_pre, length_pre]
    simp
  have h2 := pre_append_seg (P_mono (Nat.le_succ x))
  rw [h1] at h2
  exact append_cancel_left h2

lemma k_P (x : ℕ) : k (P x) = x.bodd := by
  have h := seg_run x
  have hlt : P x < P (x + 1) := by rw [P_succ]; cases k x <;> simp
  rw [seg_cons hlt] at h
  cases hk : k x <;> simp [hk] at h <;> exact h.1

lemma bodd_sub {a b : ℕ} (h : a ≤ b) : (a.bodd ^^ (b - a).bodd) = b.bodd := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le h
  simp [Nat.bodd_add]

/-- **Core lemma.** The run expansion of `seg a b` is `seg (P a) (P b)`. -/
lemma E_seg {a b : ℕ} (h : a ≤ b) : E a.bodd (seg a b) = seg (P a) (P b) := by
  induction b, h using Nat.le_induction with
  | base => simp [seg_self]
  | succ b hab ih =>
    rw [seg_snoc hab, E_append, ih, length_seg, bodd_sub hab]
    have : E b.bodd [k b] = seg (P b) (P (b + 1)) := by rw [seg_run]; simp
    rw [this]
    exact seg_append (P_mono hab) (P_mono (Nat.le_succ b))

/-! ### Runs -/

lemma P_add_le (a t : ℕ) : P a + t ≤ P (a + t) := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    change P a + (t + 1) ≤ P (a + t + 1)
    rw [P_succ]; have := val_pos (k (a + t)); omega

lemma P_add_two (a t : ℕ) : P (a + t) ≤ P a + 2 * t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    change P (a + t + 1) ≤ P a + 2 * (t + 1)
    rw [P_succ]; cases k (a + t) <;> simp <;> omega

lemma P_lt {a b : ℕ} (h : a < b) : P a < P b := by
  have := P_mono (show a + 1 ≤ b from h)
  have := P_add_le a 1
  omega

/-- Every position lies in a run. -/
lemma exists_run (x : ℕ) : ∃ j, P j ≤ x ∧ x < P (j + 1) := by
  have ex : ∃ j, x < P (j + 1) := ⟨x, le_P (x + 1)⟩
  refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
  rcases h : Nat.find ex with _ | j
  · rw [P_zero]; exact Nat.zero_le _
  · exact not_lt.1 (Nat.find_min ex (h ▸ Nat.lt_succ_self j))

lemma k_run {m i : ℕ} (h1 : P m ≤ i) (h2 : i < P (m + 1)) : k i = m.bodd := by
  have h := seg_run m
  rw [← seg_append h1 h2.le, seg_cons h2] at h
  exact eq_of_mem_replicate (h ▸ mem_append_right _ mem_cons_self)

/-! ### The sequence of the statement -/

/-- The constructed sequence with values in `{1, 2}`. -/
def kval (n : ℕ) : ℕ := val (k n)

/-- The first terms are `1, 2, 2, 1, 1, 2, 1, 2, 2, 1`. -/
example : (List.range 10).map kval = [1, 2, 2, 1, 1, 2, 1, 2, 2, 1] := by decide

lemma runStart_kval (m : ℕ) : runStart kval m = P m := by
  induction m with
  | zero => simp [runStart, P_zero]
  | succ m ih =>
    rw [P_succ, ← ih]
    simp [runStart, Finset.sum_range_succ, kval]

theorem isKolakoski_kval : IsKolakoski kval := by
  refine ⟨fun n => ?_, fun m i h1 h2 => ?_⟩
  · cases h : k n <;> simp [kval, h]
  · rw [runStart_kval] at h1 h2
    have e := Nat.mod_two_of_bodd m
    rw [kval, k_run h1 h2]
    cases h : m.bodd <;> simp [h] at e <;> simp [Nat.even_iff, e]

lemma runStart_succ (K : ℕ → ℕ) (m : ℕ) : runStart K (m + 1) = runStart K m + K m :=
  Finset.sum_range_succ _ _

/-- Every sequence with the defining property is the constructed one. -/
theorem eq_kval {K : ℕ → ℕ} (hK : IsKolakoski K) : K = kval := by
  obtain ⟨h12, hrun⟩ := hK
  obtain ⟨-, hrun'⟩ := isKolakoski_kval
  have pos : ∀ n, 1 ≤ K n := fun n => by rcases h12 n with h | h <;> omega
  have s0 : runStart K 0 = 0 := by simp [runStart]
  have k0 : K 0 = 1 := by
    have := hrun 0 0 (by omega) (by rw [runStart_succ]; have := pos 0; omega)
    simpa using this
  have k1 : K 1 = 2 := by
    have := hrun 1 1 (by rw [runStart_succ]; omega)
      (by rw [runStart_succ, runStart_succ]; have := pos 1; omega)
    simpa using this
  have s2 : runStart K 2 = 3 := by rw [runStart_succ, runStart_succ]; omega
  -- run `m ≥ 2` starts after position `m`
  have late : ∀ m, 2 ≤ m → m < runStart K m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => omega
    | succ m _ ih => rw [runStart_succ]; have := pos m; omega
  funext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have same : ∀ m ≤ n, runStart K m = runStart kval m := fun m hm =>
      Finset.sum_congr rfl fun i hi => ih i (by have := Finset.mem_range.mp hi; omega)
    rcases Nat.lt_or_ge n 2 with h | h
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · rw [k0]; decide
      · rw [k1]; decide
    · -- the run that contains position `n`
      have hex : ∃ m, n < runStart K (m + 1) := ⟨n, by
        have := late (n + 1) (by omega); omega⟩
      obtain ⟨m, hm1, hm2⟩ : ∃ m, runStart K m ≤ n ∧ n < runStart K (m + 1) := by
        refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
        rcases hf : Nat.find hex with _ | m
        · omega
        · have := Nat.find_min hex (show m < Nat.find hex by omega)
          omega
      have hmn : m < n := by
        by_contra hc
        rcases Nat.lt_or_ge m 2 with h' | h'
        · omega
        · have := late m h'; omega
      rw [hrun m n hm1 hm2,
        hrun' m n (same m hmn.le ▸ hm1) (same (m + 1) hmn ▸ hm2)]

theorem existsUnique : ∃! K : ℕ → ℕ, IsKolakoski K :=
  ⟨kval, isKolakoski_kval, fun _ hK => eq_kval hK⟩

end Kolakoski.Internal
