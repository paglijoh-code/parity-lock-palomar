module

public import ParityLock.Sequence

@[expose] public section

/-!
# The sequence K contains no long periodic word

`no_period`: for every `q ≥ 1` there is a bound `B` such that no stretch of `B` terms of `K` agrees with
the stretch `q` places later. If a long stretch had the period `q`, then its run lengths, which are terms
of `K` again, would have a smaller period, or they would all be 1.

`no_powers`: no nonempty word has all its powers in `K`.
-/

namespace Kolakoski.Internal

open List


lemma k_read (m : ℕ) : k m = (k (P m + 1) == m.bodd) := by
  have h := P_succ m
  cases e : k m
  · rw [e] at h
    rw [show P m + 1 = P (m + 1) from h.symm, k_P, Nat.bodd_succ]
    cases m.bodd <;> rfl
  · rw [e] at h
    rw [k_run (m := m) (by omega) (by rw [h]; simp)]
    simp

lemma k_prev {m : ℕ} (hm : 1 ≤ m) : k (P m - 1) = !m.bodd := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have := P_lt (show m < m + 1 from Nat.lt_succ_self m)
  rw [k_run (m := m) (by omega) (by omega), Nat.bodd_succ, Bool.not_not]

/-- A run starts where the letter changes. -/
lemma next_start {x : ℕ} (h : k x ≠ k (x + 1)) : ∃ m, 1 ≤ m ∧ P m = x + 1 := by
  obtain ⟨j, h1, h2⟩ := exists_run x
  refine ⟨j + 1, Nat.le_add_left 1 j, ?_⟩
  by_contra q
  exact h ((k_run h1 h2).trans (k_run (by omega) (by omega)).symm)

/-- A run starts within two places. -/
lemma near (a : ℕ) : ∃ j, 1 ≤ j ∧ a < P j ∧ P j ≤ a + 2 := by
  obtain ⟨j, h1, h2⟩ := exists_run a
  have := P_add_two j 1
  exact ⟨j + 1, Nat.le_add_left 1 j, h2, by omega⟩

/-- The word 111 does not occur. -/
lemma no_ones (j : ℕ) (h0 : k j = false) (h1 : k (j + 1) = false) (h2 : k (j + 2) = false) :
    False := by
  obtain ⟨m, a, b⟩ := exists_run j
  have c := P_add_two m 1
  have d := P_lt (show m + 1 < m + 1 + 1 from Nat.lt_succ_self _)
  have e := k_P (m + 1)
  have f := k_run a b
  rw [Nat.bodd_succ, ← f, h0] at e
  rcases (show P (m + 1) = j + 1 ∨ P (m + 1) = j + 2 by omega) with q | q
  · rw [q, h1] at e; simp at e
  · rw [q, h2] at e; simp at e

/-- **No long periodic stretch.** -/
theorem no_period (q : ℕ) (hq : 1 ≤ q) : ∃ B, ∀ a, ∃ t < B, k (a + t) ≠ k (a + q + t) := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  have ih' (r : ℕ) : ∃ B, 1 ≤ r → r < q → ∀ a, ∃ t < B, k (a + t) ≠ k (a + r + t) := by
    by_cases h : 1 ≤ r ∧ r < q
    · obtain ⟨B, hB⟩ := ih r h.2 h.1; exact ⟨B, fun _ _ => hB⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using ih'
  obtain ⟨C, hC⟩ : ∃ C, C = ∑ r ∈ Finset.range q, f r + 3 := ⟨_, rfl⟩
  refine ⟨2 * C + 4, fun a => ?_⟩
  by_contra! per
  have per (x : ℕ) (h1 : a ≤ x) (h2 : x < a + (2 * C + 4)) : k x = k (x + q) := by
    have := per (x - a) (by omega)
    rwa [show a + (x - a) = x by omega, show a + q + (x - a) = x + q by omega] at this
  obtain ⟨j, j1, h1, h2⟩ := near a
  have kj := k_P j
  have kj' := k_prev j1
  obtain ⟨m, m1, hm⟩ : ∃ m, 1 ≤ m ∧ P m = P j - 1 + q + 1 := by
    refine next_start ?_
    rw [← per (P j - 1) (by omega) (by omega), show P j - 1 + q + 1 = P j + q by omega,
      ← per (P j) (by omega) (by omega), kj, kj']
    simp
  have hm : P m = P j + q := by omega
  have par : m.bodd = j.bodd := by
    rw [← k_P m, hm, ← per (P j) (by omega) (by omega), kj]
  have jm : j < m := by
    by_contra h
    have := P_mono (not_lt.1 h)
    omega
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt jm
  have next (i : ℕ) (hi : i ≤ C) : P (j + r + 1 + i) = P (j + i) + q ∧
      (i < C → k (j + i) = k (j + r + 1 + i)) := by
    have rd (i : ℕ) (hi : i < C) (h : P (j + r + 1 + i) = P (j + i) + q) :
        k (j + i) = k (j + r + 1 + i) := by
      have u := P_add_two j i
      have v := P_mono (Nat.le_add_right j i)
      rw [k_read (j + i), k_read (j + r + 1 + i), h, Nat.bodd_add, Nat.bodd_add, par,
        per (P (j + i) + 1) (by omega) (by omega),
        show P (j + i) + q + 1 = P (j + i) + 1 + q by omega]
    induction i with
    | zero => exact ⟨hm, fun h => rd 0 h hm⟩
    | succ i ih =>
      obtain ⟨e1, e2⟩ := ih (by omega)
      have e : P (j + r + 1 + (i + 1)) = P (j + (i + 1)) + q := by
        rw [← Nat.add_assoc, ← Nat.add_assoc, P_succ, P_succ, e1, ← e2 (by omega)]; omega
      exact ⟨e, fun h => rd _ h e⟩
  have le := P_add_le j (r + 1)
  rw [show j + (r + 1) = j + r + 1 from rfl, hm] at le
  rcases Nat.lt_or_ge (r + 1) q with h | h
  · obtain ⟨t, ht, ne⟩ := hf (r + 1) (Nat.le_add_left 1 r) h j
    have : f (r + 1) ≤ ∑ r ∈ Finset.range q, f r :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 h)
    exact ne ((next t (by omega)).2 (by omega))
  · -- all runs in one period have length 1
    have one (i : ℕ) (hi : i < r + 1) : k (j + i) = false := by
      have a1 := P_add_le j i
      have a2 := P_add_le (j + i + 1) (r - i)
      rw [show j + i + 1 + (r - i) = j + r + 1 by omega, hm, P_succ] at a2
      cases e : k (j + i)
      · rfl
      · rw [e] at a2; simp at a2; omega
    have r1 : 1 ≤ r := by
      by_contra h0
      obtain rfl : r = 0 := by omega
      rw [Nat.add_zero, Nat.bodd_succ] at par
      cases h : j.bodd <;> simp [h] at par
    refine no_ones j (one 0 (by omega)) (one 1 (by omega)) ?_
    rcases Nat.lt_or_ge 2 (r + 1) with h' | h'
    · exact one 2 h'
    · obtain rfl : r = 1 := by omega
      have := (next 0 (by omega)).2 (by omega)
      exact this.symm.trans (one 0 (by omega))

lemma pre_map (n : ℕ) : pre n = (range n).map k := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pre_succ, ih, range_succ, map_append]; rfl

lemma seg_map (p n : ℕ) : seg p (p + n) = (range n).map fun i => k (p + i) := by
  have := pre_append_seg (Nat.le_add_right p n)
  rw [pre_map, pre_map, range_add, map_append, map_map] at this
  exact append_cancel_left this

lemma seg_eq {i j n : ℕ} : seg i (i + n) = seg j (j + n) ↔ ∀ t < n, k (i + t) = k (j + t) := by
  rw [seg_map, seg_map]
  simp

lemma rep_shift {β : Type} (V : List β) (n i : ℕ) (h : i + V.length < n * V.length) :
    (replicate n V).flatten[i + V.length]? = (replicate n V).flatten[i]? := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Nat.succ_mul] at h
    have l : (replicate n V).flatten.length = n * V.length := by simp
    have a : (replicate (n + 1) V).flatten = V ++ (replicate n V).flatten := by
      rw [replicate_succ, flatten_cons]
    have b : (replicate (n + 1) V).flatten = (replicate n V).flatten ++ V := by
      rw [replicate_succ', flatten_append, flatten_singleton]
    rw [a, getElem?_append_right (by omega), Nat.add_sub_cancel, ← a, b,
      getElem?_append_left (by omega)]

/-- No nonempty word has all its powers in `K`. -/
theorem no_powers (V : List Bool) (hV : V ≠ []) :
    ∃ n, ∀ p, seg p (p + (replicate n V).flatten.length) ≠ (replicate n V).flatten := by
  have V1 := length_pos_iff.2 hV
  obtain ⟨B, hB⟩ := no_period V.length V1
  refine ⟨B + 1, fun p h => ?_⟩
  obtain ⟨t, ht, ne⟩ := hB p
  have l : (replicate (B + 1) V).flatten.length = (B + 1) * V.length := by simp
  have big : t + V.length < (B + 1) * V.length := by
    rw [Nat.succ_mul]; have := Nat.le_mul_of_pos_right B V1; omega
  have s := rep_shift V (B + 1) t big
  rw [← h, l, seg_map, getElem?_map, getElem?_map, getElem?_range big,
    getElem?_range (by omega)] at s
  refine ne ?_
  have s := Option.some.inj s
  rw [Nat.add_right_comm, Nat.add_assoc]; exact s.symm

end Kolakoski.Internal
