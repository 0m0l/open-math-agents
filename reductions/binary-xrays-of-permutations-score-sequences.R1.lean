import OMAStatements.S_binary_xrays_of_permutations_score_sequences

-- Reduction binary-xrays-of-permutations-score-sequences.R1 (Conjecture 5 of Bebeacua, Mansour,
-- Postnikov and Severini, arXiv:math/0506334).
-- Credit: @PaulClark4AWC
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- What is proved here, with no gaps:
-- * `xray_eq_card`: the X-ray entry `x_m(w)` is the number of `j` with `shiftedSeq w j = m`, so the
--   X-ray of `w` and the multiset of values of `shiftedSeq w` determine each other;
-- * `rearr_unique`: the increasing rearrangement of a sequence is unique;
-- * `sorted_mem` (the paper's Proposition 4): for a binary X-ray, the increasing rearrangement of
--   `shiftedSeq w` is a lattice point of the polytope (any `k` entries of `shiftedSeq w` sum to at
--   least `k^2`, all entries sum to `n^2`, and binary means the entries are distinct);
-- * hence the paper's map from binary X-rays to lattice points is well defined and injective, and
--   the target is equivalent to its surjectivity: every lattice point `x` is the increasing
--   rearrangement of `shiftedSeq w` for some `w` with binary X-ray (`main`);
-- * `small`: that surjectivity for `n = 1, 2, 3, 4`, by listing the lattice points.
-- What is left: H1 (surjectivity for 5 ≤ n ≤ 12, a finite check; a brute-force search finds it true,
-- and the source arXiv:2606.21532 reports agreement through n = 12) and H2 (surjectivity for
-- n ≥ 13, the open core of the conjecture).

namespace OMA.R_binary_xrays_of_permutations_score_sequences_R1

open OMA.S_binary_xrays_of_permutations_score_sequences

/-- Every lattice point for `5 ≤ n ≤ 12` is the increasing rearrangement of
`(w_1, w_2 + 1, …, w_n + n - 1)` for a permutation `w` with binary X-ray (a finite check). -/
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → n ≤ 12 → ∀ x ∈ latticePoints n,
    ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w)

/-- The same for every `n ≥ 13` (the open core of the conjecture). -/
def H2 : Prop :=
  ∀ n : ℕ, 13 ≤ n → ∀ x ∈ latticePoints n,
    ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w)

/-- The X-ray entry `x_m(w)` counts the `j` with `shiftedSeq w j = m`. -/
theorem xray_eq_card {n : ℕ} (w : Equiv.Perm (Fin n)) (m : ℕ) :
    xray w m = (Finset.univ.filter (fun i => shiftedSeq w i = (m : ℤ))).card := by
  unfold xray
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_eq_single (w i)]
  · have h1 : w.permMatrix ℕ i (w i) = 1 := by simp [Equiv.Perm.permMatrix]
    rw [h1]
    split_ifs <;> simp only [shiftedSeq] at * <;> omega
  · intro j _ hj
    have : w.permMatrix ℕ i j = 0 := by
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Ne.symm hj]
    rw [this, ite_self]
  · simp

/-- Counting through a permutation of the indices. -/
theorem card_comp_perm {n : ℕ} (v : Fin n → ℤ) (σ : Equiv.Perm (Fin n)) (p : ℤ → Prop)
    [DecidablePred p] :
    (Finset.univ.filter (fun i => p (v (σ i)))).card =
      (Finset.univ.filter (fun i => p (v i))).card := by
  have e : (Finset.univ.filter (fun i => p (v (σ i)))) =
      (Finset.univ.filter (fun i => p (v i))).map σ.symm.toEmbedding := by
    ext i; simp [Finset.mem_map_equiv]
  rw [e, Finset.card_map]

/-- For a monotone `x`, `x i ≤ t` holds exactly for the first `#{j | x j ≤ t}` indices. -/
theorem mono_mem_iff {n : ℕ} {x : Fin n → ℤ} (hx : Monotone x) (t : ℤ) (i : Fin n) :
    x i ≤ t ↔ (i : ℕ) < (Finset.univ.filter (fun j => x j ≤ t)).card := by
  constructor
  · intro h
    have hs : Finset.Iic i ⊆ Finset.univ.filter (fun j => x j ≤ t) := by
      intro j hj
      rw [Finset.mem_Iic] at hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hx hj).trans h
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this
    omega
  · intro h
    by_contra h'
    have hs : Finset.univ.filter (fun j => x j ≤ t) ⊆ Finset.Iio i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      have := hx (not_lt.1 hji)
      exact h' (this.trans hj)
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this
    omega

/-- Two monotone sequences with the same counts `#{j | · j ≤ t}` are equal. -/
theorem mono_eq_of_card {n : ℕ} {x y : Fin n → ℤ} (hx : Monotone x) (hy : Monotone y)
    (h : ∀ t, (Finset.univ.filter (fun j => x j ≤ t)).card =
      (Finset.univ.filter (fun j => y j ≤ t)).card) : x = y := by
  funext i
  apply le_antisymm
  · rw [mono_mem_iff hx, h]; exact (mono_mem_iff hy _ i).1 le_rfl
  · rw [mono_mem_iff hy, ← h]; exact (mono_mem_iff hx _ i).1 le_rfl

theorem card_of_rearr {n : ℕ} {x v : Fin n → ℤ} (h : IsIncreasingRearrangement x v)
    (p : ℤ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i => p (x i))).card = (Finset.univ.filter (fun i => p (v i))).card := by
  obtain ⟨-, σ, hσ⟩ := h
  simp_rw [hσ]
  exact card_comp_perm v σ p

/-- The increasing rearrangement is unique. -/
theorem rearr_unique {n : ℕ} {x y v : Fin n → ℤ} (hx : IsIncreasingRearrangement x v)
    (hy : IsIncreasingRearrangement y v) : x = y :=
  mono_eq_of_card hx.1 hy.1 (fun t => by
    rw [card_of_rearr hx (· ≤ t), card_of_rearr hy (· ≤ t)])

theorem sort_rearr {n : ℕ} (v : Fin n → ℤ) : IsIncreasingRearrangement (v ∘ Tuple.sort v) v :=
  ⟨Tuple.monotone_sort v, Tuple.sort v, fun _ => rfl⟩

/-- Equal fibre sizes give equal counts `#{i | v i ≤ t}`. -/
theorem card_le_eq_of_fibers {n : ℕ} {v v' : Fin n → ℤ}
    (h : ∀ b, (Finset.univ.filter (fun i => v i = b)).card =
      (Finset.univ.filter (fun i => v' i = b)).card) (t : ℤ) :
    (Finset.univ.filter (fun i => v i ≤ t)).card =
      (Finset.univ.filter (fun i => v' i ≤ t)).card := by
  set T := (Finset.univ.image v ∪ Finset.univ.image v').filter (· ≤ t) with hT
  rw [Finset.card_eq_sum_card_fiberwise (f := v) (t := T),
    Finset.card_eq_sum_card_fiberwise (f := v') (t := T)]
  · refine Finset.sum_congr rfl (fun b hb => ?_)
    have hbt : b ≤ t := (Finset.mem_filter.1 hb).2
    rw [Finset.filter_filter, Finset.filter_filter]
    have e : ∀ u : Fin n → ℤ, (Finset.univ.filter (fun i => u i ≤ t ∧ u i = b)) =
        Finset.univ.filter (fun i => u i = b) := by
      intro u; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · exact And.right
      · intro hi; exact ⟨hi ▸ hbt, hi⟩
    rw [e v, e v', h b]
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem v' (Finset.mem_univ i)),
      (Finset.mem_filter.1 hi).2⟩
  · intro i hi
    exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem v (Finset.mem_univ i)),
      (Finset.mem_filter.1 hi).2⟩

theorem shiftedSeq_pos {n : ℕ} (w : Equiv.Perm (Fin n)) (i : Fin n) : 1 ≤ shiftedSeq w i := by
  simp only [shiftedSeq]; omega

/-- Equal X-rays give equal fibres of `shiftedSeq`. -/
theorem fiber_eq_of_xray {n : ℕ} {w w' : Equiv.Perm (Fin n)} (h : xray w = xray w') (b : ℤ) :
    (Finset.univ.filter (fun i => shiftedSeq w i = b)).card =
      (Finset.univ.filter (fun i => shiftedSeq w' i = b)).card := by
  by_cases hb : 0 ≤ b
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hb
    rw [← xray_eq_card, ← xray_eq_card, h]
  · have e : ∀ u : Equiv.Perm (Fin n), (Finset.univ.filter (fun i => shiftedSeq u i = b)) = ∅ := by
      intro u; ext i
      have := shiftedSeq_pos u i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      omega
    rw [e w, e w']

/-- Equal X-rays give equal increasing rearrangements. -/
theorem sorted_eq_of_xray {n : ℕ} {w w' : Equiv.Perm (Fin n)} (h : xray w = xray w') :
    shiftedSeq w ∘ Tuple.sort (shiftedSeq w) = shiftedSeq w' ∘ Tuple.sort (shiftedSeq w') :=
  mono_eq_of_card (Tuple.monotone_sort _) (Tuple.monotone_sort _) (fun t => by
    rw [card_of_rearr (sort_rearr (shiftedSeq w)) (· ≤ t),
      card_of_rearr (sort_rearr (shiftedSeq w')) (· ≤ t)]
    exact card_le_eq_of_fibers (fiber_eq_of_xray h) t)

/-- Equal increasing rearrangements give equal X-rays. -/
theorem xray_eq_of_sorted {n : ℕ} {w w' : Equiv.Perm (Fin n)}
    (h : shiftedSeq w ∘ Tuple.sort (shiftedSeq w) = shiftedSeq w' ∘ Tuple.sort (shiftedSeq w')) :
    xray w = xray w' := by
  funext m
  rw [xray_eq_card, xray_eq_card, ← card_of_rearr (sort_rearr (shiftedSeq w)) (· = (m : ℤ)),
    ← card_of_rearr (sort_rearr (shiftedSeq w')) (· = (m : ℤ)), h]

/-- A binary X-ray means `shiftedSeq w` takes distinct values. -/
theorem inj_of_binary {n : ℕ} {w : Equiv.Perm (Fin n)} (hw : IsBinaryXray w) :
    Function.Injective (shiftedSeq w) := by
  intro i j hij
  by_contra hne
  have hb0 : 0 ≤ shiftedSeq w i := le_trans zero_le_one (shiftedSeq_pos w i)
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le hb0
  have hcard : 2 ≤ xray w m := by
    rw [xray_eq_card, ← hm]
    have hs : ({i, j} : Finset (Fin n)) ⊆
        Finset.univ.filter (fun k => shiftedSeq w k = shiftedSeq w i) := by
      intro k hk
      rw [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl <;> simp [hij]
    calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hne).symm
      _ ≤ _ := Finset.card_le_card hs
  have hmem : m ∈ Finset.Icc 1 (2 * n - 1) := by
    have h1 := (w i).isLt
    have h2 := i.isLt
    simp only [shiftedSeq] at hm
    rw [Finset.mem_Icc]; omega
  rcases hw m hmem with h | h <;> omega

/-- Conversely, distinct values give a binary X-ray. -/
theorem binary_of_inj {n : ℕ} {w : Equiv.Perm (Fin n)} (h : Function.Injective (shiftedSeq w)) :
    IsBinaryXray w := by
  intro m _
  have : xray w m ≤ 1 := by
    rw [xray_eq_card, Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact h (ha.trans hb.symm)
  omega

/-- `k` distinct natural numbers add up to at least `k (k - 1) / 2`. -/
theorem sum_ge (s : Finset ℕ) : s.card * (s.card - 1) ≤ 2 * ∑ a ∈ s, a := by
  refine Finset.induction_on_max s (by simp) ?_
  intro a s ha ih
  have hnot : a ∉ s := fun h => lt_irrefl a (ha a h)
  rw [Finset.card_insert_eq_ite, Finset.sum_insert hnot]
  simp only [hnot, ↓reduceIte]
  have hc : s.card ≤ a := by
    have hs : s ⊆ Finset.range a := fun x hx => Finset.mem_range.2 (ha x hx)
    simpa using Finset.card_le_card hs
  rcases Nat.eq_zero_or_pos s.card with h | h
  · rw [h]; simp
  · obtain ⟨c, hc'⟩ : ∃ c, s.card = c + 1 := ⟨s.card - 1, by omega⟩
    rw [hc'] at ih hc ⊢
    simp only [Nat.add_sub_cancel] at ih ⊢
    nlinarith

/-- Any `k` entries of `shiftedSeq w` add up to at least `k ^ 2`. -/
theorem partial_ge {n : ℕ} (w : Equiv.Perm (Fin n)) (J : Finset (Fin n)) :
    (J.card : ℤ) ^ 2 ≤ ∑ j ∈ J, shiftedSeq w j := by
  have h1 := sum_ge (J.image fun j : Fin n => (w j : ℕ))
  have h2 := sum_ge (J.image fun j : Fin n => (j : ℕ))
  have inj1 : Set.InjOn (fun j : Fin n => (w j : ℕ)) J :=
    fun a _ b _ h => w.injective (Fin.ext h)
  have inj2 : Set.InjOn (fun j : Fin n => (j : ℕ)) J := fun a _ b _ h => Fin.ext h
  rw [Finset.card_image_of_injOn inj1, Finset.sum_image inj1] at h1
  rw [Finset.card_image_of_injOn inj2, Finset.sum_image inj2] at h2
  have e : ∑ j ∈ J, shiftedSeq w j =
      (((∑ j ∈ J, (w j : ℕ)) + J.card + (∑ j ∈ J, (j : ℕ)) : ℕ) : ℤ) := by
    simp only [shiftedSeq, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [e]
  have key : J.card ^ 2 ≤ (∑ j ∈ J, (w j : ℕ)) + J.card + (∑ j ∈ J, (j : ℕ)) := by
    rcases Nat.eq_zero_or_pos J.card with h | h
    · rw [h]; simp
    · obtain ⟨c, hc⟩ : ∃ c, J.card = c + 1 := ⟨J.card - 1, by omega⟩
      rw [hc] at h1 h2 ⊢
      simp only [Nat.add_sub_cancel] at h1 h2
      nlinarith
  exact_mod_cast key

/-- All entries of `shiftedSeq w` add up to `n ^ 2`. -/
theorem total_sum {n : ℕ} (w : Equiv.Perm (Fin n)) : ∑ j, shiftedSeq w j = (n : ℤ) ^ 2 := by
  have e1 : ∑ j : Fin n, (w j : ℕ) = ∑ j : Fin n, (j : ℕ) :=
    Equiv.sum_comp w (fun j => (j : ℕ))
  have e2 : (∑ j : Fin n, (j : ℕ)) * 2 = n * (n - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) n]
    exact Finset.sum_range_id_mul_two n
  have e : ∑ j, shiftedSeq w j =
      (((∑ j : Fin n, (w j : ℕ)) + n + (∑ j : Fin n, (j : ℕ)) : ℕ) : ℤ) := by
    simp only [shiftedSeq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; ring
  rw [e, e1]
  have key : (∑ j : Fin n, (j : ℕ)) + n + (∑ j : Fin n, (j : ℕ)) = n ^ 2 := by
    rcases n with _ | k
    · simp
    · simp only [Nat.add_sub_cancel] at e2
      nlinarith
  exact_mod_cast key

theorem card_filter_lt {n k : ℕ} (hk : k ≤ n) :
    (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).card = k := by
  have e : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map Fin.valEmbedding =
      Finset.range k := by
    ext m
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.valEmbedding_apply,
      Finset.mem_range]
    constructor
    · rintro ⟨i, hi, rfl⟩; exact hi
    · intro hm; exact ⟨⟨m, by omega⟩, hm, rfl⟩
  rw [← Finset.card_map Fin.valEmbedding, e, Finset.card_range]

/-- Proposition 4 of the source: for a binary X-ray, the increasing rearrangement of
`shiftedSeq w` is a lattice point of the polytope. -/
theorem sorted_mem {n : ℕ} (w : Equiv.Perm (Fin n)) (hw : IsBinaryXray w) :
    shiftedSeq w ∘ Tuple.sort (shiftedSeq w) ∈ latticePoints n := by
  set v := shiftedSeq w
  set σ := Tuple.sort v
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hkn
    have hmap : ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < k), (v ∘ σ) i =
        ∑ j ∈ (Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map σ.toEmbedding, v j := by
      rw [Finset.sum_map]; rfl
    rw [hmap]
    have := partial_ge w ((Finset.univ.filter (fun i : Fin n => (i : ℕ) < k)).map σ.toEmbedding)
    rw [Finset.card_map, card_filter_lt hkn] at this
    exact this
  · show ∑ i, v (σ i) = (n : ℤ) ^ 2
    rw [Equiv.sum_comp σ v]; exact total_sum w
  · intro i j hij
    have hsm : StrictMono (v ∘ σ) :=
      (Tuple.monotone_sort v).strictMono_of_injective ((inj_of_binary hw).comp σ.injective)
    have hlt : i < j := by rw [Fin.lt_def]; omega
    have := hsm hlt
    omega

/-- Surjectivity for `n ≤ 4`, by listing the lattice points. -/
theorem small (n : ℕ) (hn : 1 ≤ n) (h4 : n ≤ 4) : ∀ x ∈ latticePoints n,
    ∃ w : Equiv.Perm (Fin n), IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w) := by
  intro x hx
  obtain ⟨hk, hs, hd⟩ := hx
  interval_cases n
  · -- n = 1: the only lattice point is (1)
    simp at hs
    have hx : x = ![1] := by funext i; fin_cases i; simp [hs]
    subst hx
    exact ⟨1, binary_of_inj (by decide), by unfold Monotone; decide, 1, by decide⟩
  · -- n = 2: the only lattice point is (1, 3)
    have k1 := hk 1 (by norm_num) (by norm_num)
    have d1 := hd 0 1 rfl
    simp [Finset.sum_filter, Fin.sum_univ_succ] at k1 hs
    have hx : x = ![1, 3] := by funext i; fin_cases i <;> simp <;> omega
    subst hx
    exact ⟨1, binary_of_inj (by decide), by unfold Monotone; decide, 1, by decide⟩
  · -- n = 3: the lattice points are (1, 3, 5) and (2, 3, 4)
    have k1 := hk 1 (by norm_num) (by norm_num)
    have k2 := hk 2 (by norm_num) (by norm_num)
    have d1 := hd 0 1 rfl
    have d2 := hd 1 2 rfl
    simp [Finset.sum_filter, Fin.sum_univ_succ] at k1 k2 hs
    have hc : (x 0 = 1 ∧ x 1 = 3 ∧ x 2 = 5) ∨ (x 0 = 2 ∧ x 1 = 3 ∧ x 2 = 4) := by omega
    rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩
    · have hx : x = ![1, 3, 5] := by funext i; fin_cases i <;> simp [a, b, c]
      subst hx
      exact ⟨1, binary_of_inj (by decide), by unfold Monotone; decide, 1, by decide⟩
    · have hx : x = ![2, 3, 4] := by funext i; fin_cases i <;> simp [a, b, c]
      subst hx
      exact ⟨⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩, binary_of_inj (by decide),
        by unfold Monotone; decide, Equiv.swap 1 2, by decide⟩
  · -- n = 4: the lattice points are (1, 3, 5, 7), (1, 4, 5, 6), (2, 3, 4, 7), (2, 3, 5, 6)
    have k1 := hk 1 (by norm_num) (by norm_num)
    have k2 := hk 2 (by norm_num) (by norm_num)
    have k3 := hk 3 (by norm_num) (by norm_num)
    have d1 := hd 0 1 rfl
    have d2 := hd 1 2 rfl
    have d3 := hd 2 3 rfl
    simp [Finset.sum_filter, Fin.sum_univ_succ] at k1 k2 k3 hs
    have hc : (x 0 = 1 ∧ x 1 = 3 ∧ x 2 = 5 ∧ x 3 = 7) ∨ (x 0 = 1 ∧ x 1 = 4 ∧ x 2 = 5 ∧ x 3 = 6) ∨
        (x 0 = 2 ∧ x 1 = 3 ∧ x 2 = 4 ∧ x 3 = 7) ∨ (x 0 = 2 ∧ x 1 = 3 ∧ x 2 = 5 ∧ x 3 = 6) := by
      omega
    rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
    · have hx : x = ![1, 3, 5, 7] := by funext i; fin_cases i <;> simp [a, b, c, d]
      subst hx
      exact ⟨1, binary_of_inj (by decide), by unfold Monotone; decide, 1, by decide⟩
    · have hx : x = ![1, 4, 5, 6] := by funext i; fin_cases i <;> simp [a, b, c, d]
      subst hx
      exact ⟨⟨![0, 2, 3, 1], ![0, 3, 1, 2], by decide, by decide⟩, binary_of_inj (by decide),
        by unfold Monotone; decide, Equiv.swap 2 3, by decide⟩
    · have hx : x = ![2, 3, 4, 7] := by funext i; fin_cases i <;> simp [a, b, c, d]
      subst hx
      exact ⟨⟨![1, 2, 0, 3], ![2, 0, 1, 3], by decide, by decide⟩, binary_of_inj (by decide),
        by unfold Monotone; decide, Equiv.swap 1 2, by decide⟩
    · have hx : x = ![2, 3, 5, 6] := by funext i; fin_cases i <;> simp [a, b, c, d]
      subst hx
      exact ⟨⟨![1, 3, 0, 2], ![2, 0, 3, 1], by decide, by decide⟩, binary_of_inj (by decide),
        by unfold Monotone; decide, Equiv.swap 1 2, by decide⟩

theorem main : H1 → H2 → type_of% @OMA.S_binary_xrays_of_permutations_score_sequences.main := by
  intro h1 h2 n hn
  have surj : ∀ x ∈ latticePoints n, ∃ w : Equiv.Perm (Fin n),
      IsBinaryXray w ∧ IsIncreasingRearrangement x (shiftedSeq w) := by
    intro x hx
    rcases (show n ≤ 4 ∨ (5 ≤ n ∧ n ≤ 12) ∨ 13 ≤ n by omega) with h | h | h
    · exact small n hn h x hx
    · exact h1 n h.1 h.2 x hx
    · exact h2 n h x hx
  let F : binaryXrays n → latticePoints n := fun X =>
    ⟨shiftedSeq X.2.choose ∘ Tuple.sort (shiftedSeq X.2.choose),
      sorted_mem X.2.choose X.2.choose_spec.1⟩
  have hF : ∀ (w : Equiv.Perm (Fin n)) (X : binaryXrays n), (X : ℕ → ℕ) = xray w →
      (F X : Fin n → ℤ) = shiftedSeq w ∘ Tuple.sort (shiftedSeq w) := by
    intro w X hX
    exact sorted_eq_of_xray (X.2.choose_spec.2.trans hX)
  have hinj : Function.Injective F := by
    intro X Y hXY
    have h := congrArg Subtype.val hXY
    apply Subtype.ext
    rw [← X.2.choose_spec.2, ← Y.2.choose_spec.2]
    exact xray_eq_of_sorted h
  have hsurj : Function.Surjective F := by
    rintro ⟨x, hx⟩
    obtain ⟨w, hw, hr⟩ := surj x hx
    refine ⟨⟨xray w, w, hw, rfl⟩, Subtype.ext ?_⟩
    rw [hF w _ rfl]
    exact rearr_unique (sort_rearr _) hr
  refine ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun w hw => ?_⟩
  show IsIncreasingRearrangement (F ⟨xray w, w, hw, rfl⟩ : Fin n → ℤ) (shiftedSeq w)
  rw [hF w _ rfl]
  exact sort_rearr _

end OMA.R_binary_xrays_of_permutations_score_sequences_R1
