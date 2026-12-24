import OMAStatements.S_mo_177395
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean

/-!
Disproof of MathOverflow 177395 (Question 1) at `p = 2`, `E = ℚ_[2]`, `K = ℚ_[2]{{T}}`, and the
multiplicative Lubin-Tate formal group `F_m(X, Y) = X + Y + X Y` over `ℤ_[2]`. Constructs the
complete ultrametric field `ℚ_[2]{{T}}`, proves `x_n = 2 T^(n+1) ∈ μ_K` converges to `0` in the
Parshin topology while `{1 + x_n}` are quadratically independent over `K`, and builds `g ∈ G_K^ab`
negating `√(1 + x_n)` for all `n`, so every root `z` of `[2]_{F_m}(z) = x_n` has
`g(z) ⊖_{F_m} z = -2 ≠ 0`.
-/

noncomputable section
open Filter Set OMA.S_mo_177395
open scoped Topology

/-! ### Section 1: Ultrametric properties of `ℚ_[2]` -/

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma q2_norm_two : ‖(2 : ℚ_[2])‖ = (2 : ℝ)⁻¹ := by
  simpa using (Padic.norm_p (p := 2))

private lemma q2_norm_four : ‖(4 : ℚ_[2])‖ = (4 : ℝ)⁻¹ := by
  have h : (4 : ℚ_[2]) = 2 * 2 := by norm_num
  rw [h, norm_mul, q2_norm_two]
  norm_num

private lemma q2_norm_zpow (a : ℚ_[2]) (ha : a ≠ 0) : ∃ m : ℤ, ‖a‖ = (2 : ℝ) ^ m := by
  obtain ⟨q, hq⟩ := Metric.mem_closure_iff.1
    (by simpa using (Padic.denseRange_ratCast (p := 2) a)) ‖a‖ (norm_pos_iff.2 ha)
  obtain ⟨r, rfl⟩ := hq.1
  rw [dist_eq_norm] at hq
  have hr0 : r ≠ 0 := fun h => by simp [h] at hq
  have h2 : ‖a‖ ≤ ‖(r : ℚ_[2])‖ := by
    have h := dist_triangle_max a (r : ℚ_[2]) 0
    simp only [dist_eq_norm, sub_zero] at h
    exact (le_max_iff.1 h).resolve_left (not_le_of_gt hq.2)
  have h1 : ‖(r : ℚ_[2])‖ ≤ ‖a‖ := by
    have h := dist_triangle_max (r : ℚ_[2]) a 0
    simp only [dist_eq_norm, sub_zero, norm_sub_rev] at h
    exact (le_max_iff.1 h).resolve_left (not_le_of_gt (lt_of_lt_of_le hq.2 h2))
  refine ⟨-padicValRat 2 r, ?_⟩
  rw [le_antisymm h2 h1]
  simpa using congrArg ((↑) : ℚ → ℝ) (padicNorm.eq_zpow_of_nonzero (p := 2) hr0)

private lemma q2_norm_le_half_of_lt_one {a : ℚ_[2]} (ha : ‖a‖ < 1) : ‖a‖ ≤ (2 : ℝ)⁻¹ := by
  by_cases h0 : a = 0
  · simp [h0]
  · obtain ⟨m, hm⟩ := q2_norm_zpow a h0
    rw [hm] at ha ⊢
    have hm0 : m < 0 := by
      by_contra hge
      push Not at hge
      exact not_le_of_gt ha (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) hge)
    have hm1 : m ≤ -1 := by omega
    calc (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (-1 : ℤ) :=
          zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
      _ = (2 : ℝ)⁻¹ := by norm_num

private lemma q2_isUniformizer_two : IsUniformizer ℚ_[2] 2 := by
  refine ⟨?_, ?_, fun a ha => ?_⟩
  · rw [q2_norm_two]; norm_num
  · rw [q2_norm_two]; norm_num
  · simpa [q2_norm_two] using q2_norm_le_half_of_lt_one ha

private lemma q2_norm_uniformizer {π : ℚ_[2]} (hπ : IsUniformizer ℚ_[2] π) :
    ‖π‖ = (2 : ℝ)⁻¹ := by
  apply le_antisymm
  · exact q2_norm_le_half_of_lt_one hπ.2.1
  · simpa [q2_norm_two] using hπ.2.2 2 (by rw [q2_norm_two]; norm_num)

private lemma q2_norm_add_le (a b : ℚ_[2]) : ‖a + b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [dist_eq_norm] using dist_triangle_max a 0 (-b)

private lemma q2_norm_sub_le (a b : ℚ_[2]) : ‖a - b‖ ≤ max ‖a‖ ‖b‖ := by
  simpa [sub_eq_add_neg] using q2_norm_add_le a (-b)

private lemma q2_norm_finset_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℚ_[2]) {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    exact (q2_norm_add_le _ _).trans (max_le (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma q2_norm_hasSum_le {ι : Type*} {f : ι → ℚ_[2]} {v : ℚ_[2]} (h : HasSum f v)
    {B : ℝ} (hB : 0 ≤ B) (hf : ∀ i, ‖f i‖ ≤ B) : ‖v‖ ≤ B :=
  le_of_tendsto h.norm (Eventually.of_forall fun s =>
    q2_norm_finset_sum_le s f hB fun i _ => hf i)

private lemma q2_norm_hasSum_eq {ι : Type*} {f : ι → ℚ_[2]} {v : ℚ_[2]} (h : HasSum f v)
    (i₀ : ι) (hstrict : ∀ i, i ≠ i₀ → ‖f i‖ < ‖f i₀‖) : ‖v‖ = ‖f i₀‖ := by
  classical
  have hpos : 0 ≤ ‖f i₀‖ := norm_nonneg _
  have hfin : ∀ s : Finset ι, i₀ ∈ s → ‖∑ i ∈ s, f i‖ = ‖f i₀‖ := by
    intro s hs
    rw [← Finset.add_sum_erase _ _ hs]
    rcases (s.erase i₀).eq_empty_or_nonempty with he | hne
    · simp [he]
    · obtain ⟨j, hj, hjmax⟩ := (s.erase i₀).exists_max_image (fun i => ‖f i‖) hne
      have hlt : ‖∑ i ∈ s.erase i₀, f i‖ < ‖f i₀‖ :=
        lt_of_le_of_lt (q2_norm_finset_sum_le _ _ (norm_nonneg (f j)) hjmax)
          (hstrict j (Finset.ne_of_mem_erase hj))
      apply le_antisymm
      · exact (q2_norm_add_le _ _).trans (max_le le_rfl hlt.le)
      · have h1 : ‖f i₀‖ ≤ max ‖f i₀ + ∑ i ∈ s.erase i₀, f i‖ ‖∑ i ∈ s.erase i₀, f i‖ := by
          have := q2_norm_sub_le (f i₀ + ∑ i ∈ s.erase i₀, f i) (∑ i ∈ s.erase i₀, f i)
          simpa using this
        exact (le_max_iff.1 h1).resolve_right (not_le_of_gt hlt)
  have hev : ∀ᶠ s : Finset ι in atTop, ‖∑ i ∈ s, f i‖ = ‖f i₀‖ :=
    (tendsto_atTop.1 tendsto_id {i₀}).mono fun s hs =>
      hfin s (hs (Finset.mem_singleton_self i₀))
  exact tendsto_nhds_unique h.norm (tendsto_const_nhds.congr' (hev.mono fun _ e => e.symm))

private lemma tsum_zero_of {ι : Type*} (f : ι → ℚ_[2]) (hf : ∀ j, f j = 0) :
    (∑' j, f j) = 0 := by simp [hf]

private lemma q2_summable_of_cofinite {ι : Type*} {f : ι → ℚ_[2]}
    (hf : Tendsto f cofinite (nhds 0)) : Summable f :=
  NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero hf

/-! ### Section 2: Construction of the `2`-dimensional local field `K2 = ℚ_[2]{{T}}` -/

private structure K2 where
  coeff : ℤ → ℚ_[2]
  hseries : IsTwoDimSeries ℚ_[2] coeff

private lemma K2.ext {x y : K2} (h : ∀ i : ℤ, x.coeff i = y.coeff i) : x = y := by
  cases x; cases y; simp only [mk.injEq]; exact funext h

private lemma K2.bddAbove (x : K2) : BddAbove (range fun i : ℤ => ‖x.coeff i‖) := by
  obtain ⟨B, hB⟩ := x.hseries.1
  exact ⟨B, by rintro _ ⟨i, rfl⟩; exact hB i⟩

private def k2Norm (x : K2) : ℝ := ⨆ i : ℤ, ‖x.coeff i‖

private lemma k2Norm_nonneg (x : K2) : 0 ≤ k2Norm x :=
  (norm_nonneg (x.coeff 0)).trans (le_ciSup (K2.bddAbove x) 0)

private lemma norm_coeff_le (x : K2) (i : ℤ) : ‖x.coeff i‖ ≤ k2Norm x :=
  le_ciSup (K2.bddAbove x) i

private lemma k2Norm_le_iff {x : K2} {B : ℝ} (_ : 0 ≤ B) :
    k2Norm x ≤ B ↔ ∀ i : ℤ, ‖x.coeff i‖ ≤ B :=
  ⟨fun h i => (norm_coeff_le x i).trans h, fun h => ciSup_le h⟩

private def k2Zero : K2 :=
  ⟨fun _ => 0, ⟨0, fun _ => by simp⟩, tendsto_const_nhds⟩

private def k2One : K2 :=
  ⟨fun i => if i = 0 then 1 else 0,
    ⟨1, fun i => by dsimp only; split_ifs <;> simp⟩,
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0 : ℤ)).mono fun i hi => by simp [hi.ne])⟩

private def k2Monomial (n : ℤ) (c : ℚ_[2]) : K2 :=
  ⟨fun i => if i = n then c else 0,
    ⟨‖c‖, fun i => by dsimp only; split_ifs <;> simp⟩,
    tendsto_const_nhds.congr' ((eventually_lt_atBot n).mono fun i hi => by simp [hi.ne])⟩

private def k2Neg (x : K2) : K2 :=
  ⟨fun i => -x.coeff i,
    ⟨k2Norm x, fun i => by simpa using norm_coeff_le x i⟩,
    by simpa using x.hseries.2.neg⟩

private def k2Add (x y : K2) : K2 :=
  ⟨fun i => x.coeff i + y.coeff i,
    ⟨max (k2Norm x) (k2Norm y), fun i =>
      (q2_norm_add_le _ _).trans (max_le_max (norm_coeff_le x i) (norm_coeff_le y i))⟩,
    by simpa using x.hseries.2.add y.hseries.2⟩

private lemma k2_eventually_atBot {x : K2} {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℤ, ∀ i ≤ M, ‖x.coeff i‖ < ε :=
  eventually_atBot.1 ((Metric.tendsto_nhds.1 x.hseries.2) ε hε |>
    Eventually.mono <| fun _ h => by simpa using h)

private lemma k2_mul_summable (x y : K2) (i : ℤ) :
    Summable (fun j : ℤ => x.coeff j * y.coeff (i - j)) := by
  apply q2_summable_of_cofinite
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨M₁, hM₁⟩ := k2_eventually_atBot (x := x)
    (div_pos hε (add_pos_of_nonneg_of_pos (k2Norm_nonneg y) zero_lt_one))
  obtain ⟨M₂, hM₂⟩ := k2_eventually_atBot (x := y)
    (div_pos hε (add_pos_of_nonneg_of_pos (k2Norm_nonneg x) zero_lt_one))
  rw [eventually_cofinite]
  apply (finite_Icc M₁ (i - M₂)).subset
  intro j hj
  have hj' : ¬ dist (x.coeff j * y.coeff (i - j)) 0 < ε := hj
  rw [not_lt, dist_zero_right, norm_mul] at hj'
  clear hj; rename' hj' => hj
  refine ⟨by_contra fun h1 => ?_, by_contra fun h2 => ?_⟩
  · have hlt := hM₁ j (le_of_not_ge h1)
    have hbd : ‖x.coeff j‖ * ‖y.coeff (i - j)‖ < ε := calc
      ‖x.coeff j‖ * ‖y.coeff (i - j)‖
          ≤ ‖x.coeff j‖ * (k2Norm y + 1) :=
            mul_le_mul_of_nonneg_left ((norm_coeff_le y _).trans (by linarith)) (norm_nonneg _)
      _ < (ε / (k2Norm y + 1)) * (k2Norm y + 1) :=
            mul_lt_mul_of_pos_right hlt (by linarith [k2Norm_nonneg y])
      _ = ε := div_mul_cancel₀ ε (by linarith [k2Norm_nonneg y])
    linarith
  · have hlt := hM₂ (i - j) (by omega)
    have hbd : ‖x.coeff j‖ * ‖y.coeff (i - j)‖ < ε := calc
      ‖x.coeff j‖ * ‖y.coeff (i - j)‖
          ≤ (k2Norm x + 1) * ‖y.coeff (i - j)‖ :=
            mul_le_mul_of_nonneg_right ((norm_coeff_le x _).trans (by linarith)) (norm_nonneg _)
      _ < (k2Norm x + 1) * (ε / (k2Norm x + 1)) :=
            mul_lt_mul_of_pos_left hlt (by linarith [k2Norm_nonneg x])
      _ = ε := mul_div_cancel₀ ε (by linarith [k2Norm_nonneg x])
    linarith

private def k2Mul (x y : K2) : K2 :=
  ⟨fun i => ∑' j : ℤ, x.coeff j * y.coeff (i - j),
    ⟨k2Norm x * k2Norm y, fun i =>
      q2_norm_hasSum_le (k2_mul_summable x y i).hasSum
        (mul_nonneg (k2Norm_nonneg x) (k2Norm_nonneg y)) fun j => by
          rw [norm_mul]
          exact mul_le_mul (norm_coeff_le x j) (norm_coeff_le y _)
            (norm_nonneg _) (k2Norm_nonneg x)⟩,
    by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hε2 : 0 < ε / 2 := half_pos hε
      obtain ⟨M₁, hM₁⟩ := k2_eventually_atBot (x := x)
        (div_pos hε2 (add_pos_of_nonneg_of_pos (k2Norm_nonneg y) zero_lt_one))
      obtain ⟨M₂, hM₂⟩ := k2_eventually_atBot (x := y)
        (div_pos hε2 (add_pos_of_nonneg_of_pos (k2Norm_nonneg x) zero_lt_one))
      rw [eventually_atBot]
      refine ⟨M₁ + M₂, fun i hi => ?_⟩
      simp only [dist_zero_right]
      refine lt_of_le_of_lt
        (q2_norm_hasSum_le (k2_mul_summable x y i).hasSum hε2.le fun j => ?_)
        (half_lt_self hε)
      rw [norm_mul]
      by_cases hj : j ≤ M₁
      · exact (mul_le_mul_of_nonneg_left ((norm_coeff_le y _).trans (by linarith))
          (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_right (hM₁ j hj).le
            (by linarith [k2Norm_nonneg y])).trans_eq
              (div_mul_cancel₀ _ (by linarith [k2Norm_nonneg y])))
      · exact (mul_le_mul_of_nonneg_right ((norm_coeff_le x _).trans (by linarith))
          (norm_nonneg _)).trans ((mul_le_mul_of_nonneg_left (hM₂ (i - j) (by omega)).le
            (by linarith [k2Norm_nonneg x])).trans_eq
              (mul_div_cancel₀ _ (by linarith [k2Norm_nonneg x])))⟩

private lemma k2Mul_comm (x y : K2) : k2Mul x y = k2Mul y x := by
  apply K2.ext; intro i
  change (∑' j : ℤ, x.coeff j * y.coeff (i - j)) = ∑' j : ℤ, y.coeff j * x.coeff (i - j)
  rw [← (Equiv.subLeft i).tsum_eq]
  refine tsum_congr fun j => ?_
  simp [Equiv.subLeft_apply, mul_comm]

private lemma k2Mul_add (x y z : K2) : k2Mul x (k2Add y z) = k2Add (k2Mul x y) (k2Mul x z) := by
  apply K2.ext; intro i
  change (∑' j : ℤ, x.coeff j * (y.coeff (i - j) + z.coeff (i - j))) =
    (∑' j : ℤ, x.coeff j * y.coeff (i - j)) + ∑' j : ℤ, x.coeff j * z.coeff (i - j)
  exact (((k2_mul_summable x y i).hasSum.add (k2_mul_summable x z i).hasSum).congr_fun
    fun j => mul_add (x.coeff j) (y.coeff (i - j)) (z.coeff (i - j))).tsum_eq

private lemma k2Add_mul (x y z : K2) : k2Mul (k2Add x y) z = k2Add (k2Mul x z) (k2Mul y z) := by
  rw [k2Mul_comm, k2Mul_add, k2Mul_comm z x, k2Mul_comm z y]

private lemma k2One_mul (x : K2) : k2Mul k2One x = x := by
  apply K2.ext; intro i
  change (∑' j : ℤ, (if j = 0 then (1 : ℚ_[2]) else 0) * x.coeff (i - j)) = x.coeff i
  rw [tsum_eq_single 0]
  · simp
  · intro j hj; simp [hj]

private lemma k2Mul_one (x : K2) : k2Mul x k2One = x := by
  rw [k2Mul_comm, k2One_mul]

private lemma k2Norm_add_le (x y : K2) : k2Norm (k2Add x y) ≤ max (k2Norm x) (k2Norm y) :=
  (k2Norm_le_iff (le_max_of_le_left (k2Norm_nonneg x))).2 fun i =>
    (q2_norm_add_le _ _).trans (max_le_max (norm_coeff_le x i) (norm_coeff_le y i))

private lemma k2Norm_neg (x : K2) : k2Norm (k2Neg x) = k2Norm x := by
  simp [k2Norm, k2Neg]

private lemma k2Norm_mul_le (x y : K2) : k2Norm (k2Mul x y) ≤ k2Norm x * k2Norm y :=
  (k2Norm_le_iff (mul_nonneg (k2Norm_nonneg x) (k2Norm_nonneg y))).2 fun i =>
    q2_norm_hasSum_le (k2_mul_summable x y i).hasSum
      (mul_nonneg (k2Norm_nonneg x) (k2Norm_nonneg y)) fun j => by
        rw [norm_mul]
        exact mul_le_mul (norm_coeff_le x j) (norm_coeff_le y _)
          (norm_nonneg _) (k2Norm_nonneg x)

private lemma k2Mul_assoc_bound (x y z : K2) (i : ℤ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M₀ : ℤ, ∀ M ≤ M₀, ∀ N ≥ max (i - 2 * M) (-M) + 1,
      let cut : K2 → K2 := fun w =>
        ⟨fun t => if M ≤ t ∧ t ≤ N then w.coeff t else 0,
          ⟨k2Norm w, fun t => by dsimp only; split_ifs <;> simp [norm_coeff_le, k2Norm_nonneg]⟩,
          tendsto_const_nhds.congr' ((eventually_lt_atBot M).mono fun t ht => by  simp
            [not_le_of_gt ht])⟩
      ‖(k2Mul (k2Mul x y) z).coeff i - (k2Mul (k2Mul (cut x) (cut y)) (cut z)).coeff i‖ ≤ ε := by
  set C : ℝ := 2 * (k2Norm x + 1) * (k2Norm y + 1) * (k2Norm z + 1)
  have hx0 := k2Norm_nonneg x; have hy0 := k2Norm_nonneg y; have hz0 := k2Norm_nonneg z
  have hC : 0 < C := by dsimp [C]; positivity
  have hδ : 0 < ε / C := div_pos hε hC
  obtain ⟨M₁, hM₁⟩ := k2_eventually_atBot (x := x) hδ
  obtain ⟨M₂, hM₂⟩ := k2_eventually_atBot (x := y) hδ
  obtain ⟨M₃, hM₃⟩ := k2_eventually_atBot (x := z) hδ
  set M₀ : ℤ := min (min M₁ M₂) (min M₃ 0)
  have hM0_1 : M₀ ≤ M₁ := le_trans (min_le_left _ _) (min_le_left _ _)
  have hM0_2 : M₀ ≤ M₂ := le_trans (min_le_left _ _) (min_le_right _ _)
  have hM0_3 : M₀ ≤ M₃ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hM0_0 : M₀ ≤ 0 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨2 * M₀, fun M hM N hN => ?_⟩
  intro cut
  have hcut_norm : ∀ w : K2, k2Norm (cut w) ≤ k2Norm w := fun w =>
    (k2Norm_le_iff (k2Norm_nonneg w)).2 fun t => by
      dsimp [cut]; split_ifs <;> simp [norm_coeff_le, k2Norm_nonneg]
  have hhi_vanish : ∀ (u v : K2), (∀ t, u.coeff t ≠ 0 → M ≤ t) →
      (∀ t, v.coeff t ≠ 0 → N < t) → ∀ r ≤ i - M, (k2Mul u v).coeff r = 0 := by
    intro u v hu hv r hr
    refine tsum_zero_of _ fun j => ?_
    by_cases h1 : u.coeff j = 0
    · simp [h1]
    · have hj : M ≤ j := hu j h1
      have h2 : v.coeff (r - j) = 0 := by
        by_contra hne2; have := hv (r - j) hne2; omega
      simp [h2]
  have happrox : ∀ (u v : K2) {δu δv : ℝ}, 0 ≤ δu → 0 ≤ δv →
      (∀ t < M, ‖u.coeff t‖ ≤ δu) → (∀ t < M, ‖v.coeff t‖ ≤ δv) →
      ∀ r ≤ i - M,
        ‖(k2Mul u v).coeff r - (k2Mul (cut u) (cut v)).coeff r‖ ≤
          max (δu * k2Norm v) (k2Norm u * δv) := by
    intro u v δu δv hδu hδv hu hv r hr
    let lo : K2 → K2 := fun w =>
      ⟨fun t => if t < M then w.coeff t else 0,
        ⟨k2Norm w, fun t => by dsimp only; split_ifs <;> simp [norm_coeff_le, k2Norm_nonneg]⟩,
        w.hseries.2.congr' ((eventually_lt_atBot M).mono fun t ht => by  simp [ht])⟩
    let hi : K2 → K2 := fun w =>
      ⟨fun t => if N < t then w.coeff t else 0,
        ⟨k2Norm w, fun t => by dsimp only; split_ifs <;> simp [norm_coeff_le, k2Norm_nonneg]⟩,
        tendsto_const_nhds.congr' ((eventually_lt_atBot N).mono fun t ht => by  simp
          [not_lt_of_gt ht])⟩
    have hd : ∀ w : K2, w = k2Add (lo w) (k2Add (cut w) (hi w)) := fun w => by
      apply K2.ext; intro t; dsimp [k2Add, lo, cut, hi]
      by_cases h1 : t < M
      · simp [h1, not_le_of_gt h1, show ¬ N < t by omega]
      · by_cases h2 : t ≤ N
        · simp [h1, le_of_not_gt h1, h2, not_lt.2 h2]
        · simp [h1, h2, lt_of_not_ge h2]
    have hz1 : (k2Mul (cut u) (hi v)).coeff r = 0 :=
      hhi_vanish (cut u) (hi v)
        (fun t ht => by dsimp [cut] at ht; by_contra h; exact ht (if_neg fun g => h g.1))
        (fun t ht => by dsimp [hi] at ht; by_contra h; exact ht (if_neg h)) r hr
    have hz2 : (k2Mul (hi u) (k2Add (cut v) (hi v))).coeff r = 0 := by
      rw [k2Mul_comm]
      exact hhi_vanish (k2Add (cut v) (hi v)) (hi u)
        (fun t ht => by
          dsimp [k2Add, cut, hi] at ht
          by_contra hlt; simp [not_le_of_gt (lt_of_not_ge hlt), show ¬ N < t by omega] at ht)
        (fun t ht => by dsimp [hi] at ht; by_contra h; exact ht (if_neg h)) r hr
    have heq : (k2Mul u v).coeff r - (k2Mul (cut u) (cut v)).coeff r =
        (k2Mul (lo u) v).coeff r + (k2Mul (k2Add (cut u) (hi u)) (lo v)).coeff r := by
      set cuhi := k2Add (cut u) (hi u)
      set cvhi := k2Add (cut v) (hi v)
      have h1 : k2Mul u v = k2Add (k2Mul (lo u) v) (k2Mul cuhi v) := by
        conv_lhs => arg 1; rw [hd u]
        exact k2Add_mul _ _ _
      have h2 : k2Mul cuhi v = k2Add (k2Mul cuhi (lo v)) (k2Mul cuhi cvhi) := by
        conv_lhs => arg 2; rw [hd v]
        exact k2Mul_add _ _ _
      have h3 : k2Mul cuhi cvhi =
          k2Add (k2Add (k2Mul (cut u) (cut v)) (k2Mul (cut u) (hi v))) (k2Mul (hi u) cvhi) := by
        dsimp only [cuhi]; rw [k2Add_mul, k2Mul_add]
      have hcr := congrArg (fun w : K2 => w.coeff r) (h1.trans (by rw [h2, h3]))
      change (k2Mul u v).coeff r = (k2Mul (lo u) v).coeff r + ((k2Mul cuhi (lo v)).coeff r +
        (((k2Mul (cut u) (cut v)).coeff r + (k2Mul (cut u) (hi v)).coeff r) +
          (k2Mul (hi u) cvhi).coeff r)) at hcr
      rw [hcr, hz1, hz2]; ring
    rw [heq]
    refine (q2_norm_add_le _ _).trans (max_le_max ?_ ?_)
    · refine (norm_coeff_le _ r).trans ((k2Norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right ((k2Norm_le_iff hδu).2 fun t => ?_) (k2Norm_nonneg v)))
      dsimp [lo]; split_ifs with ht; exact hu t ht; simp [hδu]
    · refine (norm_coeff_le _ r).trans ((k2Norm_mul_le _ _).trans
        (mul_le_mul ((k2Norm_le_iff (k2Norm_nonneg u)).2 fun t => ?_)
          ((k2Norm_le_iff hδv).2 fun t => ?_) (k2Norm_nonneg _) (k2Norm_nonneg u)))
      · dsimp [k2Add, cut, hi]
        by_cases h1 : M ≤ t ∧ t ≤ N
        · simp [h1, show ¬ N < t by omega, norm_coeff_le]
        · by_cases h2 : N < t <;> simp [h1, h2, norm_coeff_le, k2Norm_nonneg]
      · dsimp [lo]; split_ifs with ht; exact hv t ht; simp [hδv]
  have hMle0 : M ≤ 0 := by linarith
  have hxM0 : ∀ t < M₀, ‖x.coeff t‖ ≤ ε / C := fun t ht => (hM₁ t (by linarith)).le
  have hyM0 : ∀ t < M₀, ‖y.coeff t‖ ≤ ε / C := fun t ht => (hM₂ t (by linarith)).le
  have hxM : ∀ t < M, ‖x.coeff t‖ ≤ ε / C := fun t ht => hxM0 t (by linarith)
  have hyM : ∀ t < M, ‖y.coeff t‖ ≤ ε / C := fun t ht => hyM0 t (by linarith)
  have hzM : ∀ t < M, ‖z.coeff t‖ ≤ ε / C := fun t ht => (hM₃ t (by linarith)).le
  have hxy_small : ∀ (u v : K2), (∀ t, ‖u.coeff t‖ ≤ ‖x.coeff t‖) →
      (∀ t, ‖v.coeff t‖ ≤ ‖y.coeff t‖) → ∀ t < M,
        ‖(k2Mul u v).coeff t‖ ≤ (ε / C) * (k2Norm x + k2Norm y) := fun u v hu hv t ht =>
    q2_norm_hasSum_le (k2_mul_summable u v t).hasSum
      (mul_nonneg hδ.le (add_nonneg hx0 hy0)) fun j => by
        rw [norm_mul]
        by_cases hj : j < M₀
        · calc ‖u.coeff j‖ * ‖v.coeff (t - j)‖
              ≤ (ε / C) * k2Norm y := mul_le_mul ((hu j).trans (hxM0 j hj))
                ((hv _).trans (norm_coeff_le y _)) (norm_nonneg _) hδ.le
            _ ≤ (ε / C) * (k2Norm x + k2Norm y) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
        · have htj : t - j < M₀ := by linarith [le_of_not_gt hj]
          calc ‖u.coeff j‖ * ‖v.coeff (t - j)‖
              ≤ k2Norm x * (ε / C) := mul_le_mul ((hu j).trans (norm_coeff_le x j))
                ((hv _).trans (hyM0 _ htj)) (norm_nonneg _) hx0
            _ ≤ (ε / C) * (k2Norm x + k2Norm y) := by nlinarith [hδ.le]
  have hC_mul : ∀ a : ℝ, a ≤ C → (ε / C) * a ≤ ε := fun a ha =>
    (mul_le_mul_of_nonneg_left ha hδ.le).trans_eq (div_mul_cancel₀ ε hC.ne')
  have h1 : ‖(k2Mul (k2Mul x y) z).coeff i -
      (k2Mul (cut (k2Mul x y)) (cut z)).coeff i‖ ≤ ε := by
    refine (happrox (k2Mul x y) z
      (mul_nonneg hδ.le (add_nonneg (k2Norm_nonneg x) (k2Norm_nonneg y))) hδ.le
      (fun t ht => ?_) hzM i (by linarith)).trans (max_le ?_ ?_)
    · exact hxy_small x y (fun _ => le_rfl) (fun _ => le_rfl) t ht
    · rw [mul_assoc]
      exact hC_mul _ (by
        dsimp [C]; nlinarith [mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg hy0 hz0])
    · rw [mul_comm]
      exact hC_mul _ ((k2Norm_mul_le x y).trans (by
        dsimp [C]; nlinarith [mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg hy0 hz0]))
  have h2 : ‖(k2Mul (cut (k2Mul x y)) (cut z)).coeff i -
      (k2Mul (k2Mul (cut x) (cut y)) (cut z)).coeff i‖ ≤ ε := by
    set S : Finset ℤ := Finset.Icc M N
    have hfin : ∀ u : K2, (k2Mul u (cut z)).coeff i =
        ∑ k ∈ S, u.coeff (i - k) * (cut z).coeff k := fun u => by
      rw [k2Mul_comm]
      refine (tsum_eq_sum fun k hk => ?_).trans (Finset.sum_congr rfl fun k _ => mul_comm _ _)
      simp only [S, Finset.mem_Icc] at hk; simp [cut, hk]
    rw [hfin, hfin, ← Finset.sum_sub_distrib]
    refine q2_norm_finset_sum_le S _ hε.le fun k hk => ?_
    simp only [S, Finset.mem_Icc] at hk
    rw [← sub_mul, norm_mul]
    by_cases hik : i - k < M
    · have hc1 : (cut (k2Mul x y)).coeff (i - k) = 0 := by simp [cut, not_le_of_gt hik]
      rw [hc1, zero_sub, norm_neg]
      have hcut_le : ∀ w t, ‖(cut w).coeff t‖ ≤ ‖w.coeff t‖ := fun w t => by
        dsimp [cut]; split_ifs <;> simp
      have hsm := hxy_small (cut x) (cut y) (hcut_le x) (hcut_le y) (i - k) hik
      calc ‖(k2Mul (cut x) (cut y)).coeff (i - k)‖ * ‖(cut z).coeff k‖
          ≤ ((ε / C) * (k2Norm x + k2Norm y)) * k2Norm z :=
            mul_le_mul hsm ((norm_coeff_le _ k).trans (hcut_norm z))
              (norm_nonneg _) (mul_nonneg hδ.le (add_nonneg hx0 hy0))
        _ ≤ ε := by
            rw [mul_assoc]
            exact hC_mul _ (by
              dsimp [C]; nlinarith [mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg hy0 hz0])
    · have hc1 : (cut (k2Mul x y)).coeff (i - k) = (k2Mul x y).coeff (i - k) := by
        have h1N : i - 2 * M ≤ max (i - 2 * M) (-M) := le_max_left _ _
        have hleN : i - k ≤ N := by omega
        simp [cut, le_of_not_gt hik, hleN]
      rw [hc1]
      refine (mul_le_mul (happrox x y hδ.le hδ.le hxM hyM (i - k) (by linarith [hk.1]))
        ((norm_coeff_le _ k).trans (hcut_norm z)) (norm_nonneg _)
        (le_max_of_le_left (mul_nonneg hδ.le (k2Norm_nonneg y)))).trans ?_
      rw [max_mul_of_nonneg _ _ (k2Norm_nonneg z)]
      refine max_le ?_ ?_
      · rw [mul_assoc]
        refine hC_mul _ (by
          dsimp [C]; nlinarith [mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg hy0 hz0])
      · rw [show k2Norm x * (ε / C) * k2Norm z = (ε / C) * (k2Norm x * k2Norm z) by ring]
        refine hC_mul _ (by
          dsimp [C]; nlinarith [mul_nonneg hx0 hy0, mul_nonneg hx0 hz0, mul_nonneg hy0 hz0])
  simpa using (q2_norm_add_le
    ((k2Mul (k2Mul x y) z).coeff i - (k2Mul (cut (k2Mul x y)) (cut z)).coeff i)
    ((k2Mul (cut (k2Mul x y)) (cut z)).coeff i -
      (k2Mul (k2Mul (cut x) (cut y)) (cut z)).coeff i)).trans (max_le h1 h2)

private lemma k2Mul_assoc (x y z : K2) : k2Mul (k2Mul x y) z = k2Mul x (k2Mul y z) := by
  apply K2.ext; intro i
  apply eq_of_sub_eq_zero
  by_contra hne
  set ε : ℝ := ‖(k2Mul (k2Mul x y) z).coeff i - (k2Mul x (k2Mul y z)).coeff i‖
  have hε : 0 < ε / 2 := half_pos (norm_pos_iff.2 hne)
  obtain ⟨M₁, hL⟩ := k2Mul_assoc_bound x y z i hε
  obtain ⟨M₂, hR⟩ := k2Mul_assoc_bound z y x i hε
  set M : ℤ := min (min M₁ M₂) 0
  set N : ℤ := max (i - 2 * M) (-M) + 1
  let cut : K2 → K2 := fun w =>
    ⟨fun t => if M ≤ t ∧ t ≤ N then w.coeff t else 0,
      ⟨k2Norm w, fun t => by dsimp only; split_ifs <;> simp [norm_coeff_le, k2Norm_nonneg]⟩,
      tendsto_const_nhds.congr' ((eventually_lt_atBot M).mono fun t ht => by  simp [not_le_of_gt
        ht])⟩
  have hbL : ‖(k2Mul (k2Mul x y) z).coeff i -
      (k2Mul (k2Mul (cut x) (cut y)) (cut z)).coeff i‖ ≤ ε / 2 :=
    hL M (le_trans (min_le_left _ _) (min_le_left _ _)) N le_rfl
  have hbR : ‖(k2Mul x (k2Mul y z)).coeff i -
      (k2Mul (cut x) (k2Mul (cut y) (cut z))).coeff i‖ ≤ ε / 2 := by
    have := hR M (le_trans (min_le_left _ _) (min_le_right _ _)) N le_rfl
    rw [k2Mul_comm x (k2Mul y z), k2Mul_comm y z,
      k2Mul_comm (cut x) (k2Mul (cut y) (cut z)), k2Mul_comm (cut y) (cut z)]
    exact this
  have hfin_eq : (k2Mul (k2Mul (cut x) (cut y)) (cut z)).coeff i =
      (k2Mul (cut x) (k2Mul (cut y) (cut z))).coeff i := by
    set S : Finset ℤ := Finset.Icc M N
    set S2 : Finset ℤ := Finset.Icc (2 * M) (2 * N)
    have hsupp : ∀ w : K2, ∀ t, t ∉ S → (cut w).coeff t = 0 := fun w t ht => by
      simp only [S, Finset.mem_Icc] at ht; simp [cut, ht]
    have hfm : ∀ (T : Finset ℤ) (u v : K2), (∀ t, t ∉ T → u.coeff t = 0) →
        ∀ r, (k2Mul u v).coeff r = ∑ j ∈ T, u.coeff j * v.coeff (r - j) := fun T u v hu r =>
      tsum_eq_sum fun j hj => by simp [hu j hj]
    have hsupp2 : ∀ t, t ∉ S2 → (k2Mul (cut x) (cut y)).coeff t = 0 := fun t ht => by
      simp only [S2, Finset.mem_Icc] at ht
      refine tsum_zero_of _ fun j => ?_
      by_cases hj : j ∈ S
      · have h2 : t - j ∉ S := by simp only [S, Finset.mem_Icc] at hj ⊢; omega
        simp [hsupp y (t - j) h2]
      · simp [hsupp x j hj]
    rw [hfm S2 _ _ hsupp2 i, hfm S _ _ (hsupp x) i]
    simp_rw [hfm S (cut x) (cut y) (hsupp x), Finset.sum_mul,
      hfm S (cut y) (cut z) (hsupp y), Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp_rw [mul_assoc]
    symm
    refine Finset.sum_bij_ne_zero (fun b _ _ => a + b) ?_ ?_ ?_ ?_
    · intro b hb _; simp only [S, S2, Finset.mem_Icc] at ha hb ⊢; omega
    · intro b₁ _ _ b₂ _ _ h; omega
    · intro r hr hne
      refine ⟨r - a, ?_, fun h0 => hne (by simpa [show i - a - (r - a) = i - r by omega] using h0),
        by omega⟩
      by_contra hns
      exact hne (by simp [hsupp y (r - a) hns])
    · intro b _ _; simp [show i - a - b = i - (a + b) by omega]
  rw [hfin_eq] at hbL
  have htot : ε ≤ ε / 2 := by
    simpa [ε] using (q2_norm_sub_le
      ((k2Mul (k2Mul x y) z).coeff i - (k2Mul (cut x) (k2Mul (cut y) (cut z))).coeff i)
      ((k2Mul x (k2Mul y z)).coeff i -
        (k2Mul (cut x) (k2Mul (cut y) (cut z))).coeff i)).trans (max_le hbL hbR)
  linarith

private instance k2ZeroInst : Zero K2 := ⟨k2Zero⟩
private instance k2OneInst : One K2 := ⟨k2One⟩
private instance k2AddInst : Add K2 := ⟨k2Add⟩
private instance k2NegInst : Neg K2 := ⟨k2Neg⟩
private instance k2MulInst : Mul K2 := ⟨k2Mul⟩

private instance k2CommRing : CommRing K2 where
  add := (· + ·)
  zero := 0
  neg := Neg.neg
  mul := (· * ·)
  one := 1
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := K2.ext fun i => add_assoc _ _ _
  zero_add a := K2.ext fun i => zero_add _
  add_zero a := K2.ext fun i => add_zero _
  add_comm a b := K2.ext fun i => add_comm _ _
  neg_add_cancel a := K2.ext fun i => neg_add_cancel _
  left_distrib := k2Mul_add
  right_distrib := k2Add_mul
  zero_mul a := K2.ext fun i => tsum_zero_of _ fun j => zero_mul (a.coeff (i - j))
  mul_zero a := K2.ext fun i => tsum_zero_of _ fun j => mul_zero (a.coeff j)
  mul_assoc := k2Mul_assoc
  one_mul := k2One_mul
  mul_one := k2Mul_one
  mul_comm := k2Mul_comm

private lemma k2_zero_coeff (i : ℤ) : (0 : K2).coeff i = 0 := rfl
private lemma k2_one_coeff (i : ℤ) : (1 : K2).coeff i = if i = 0 then 1 else 0 := rfl
private lemma k2_add_coeff (x y : K2) (i : ℤ) : (x + y).coeff i = x.coeff i + y.coeff i := rfl
private lemma k2_neg_coeff (x : K2) (i : ℤ) : (-x).coeff i = -x.coeff i := rfl
private lemma k2_sub_coeff (x y : K2) (i : ℤ) : (x - y).coeff i = x.coeff i - y.coeff i := by
  simp [sub_eq_add_neg, k2_add_coeff, k2_neg_coeff]

private lemma k2Norm_eq_zero_iff {x : K2} : k2Norm x = 0 ↔ x = 0 := by
  refine ⟨fun h => K2.ext fun i => norm_eq_zero.1
    (le_antisymm ((norm_coeff_le x i).trans h.le) (norm_nonneg _)), fun h => ?_⟩
  subst h; simp [k2Norm, k2_zero_coeff]

private lemma k2Norm_one : k2Norm 1 = 1 := by
  apply le_antisymm
  · exact (k2Norm_le_iff zero_le_one).2 fun i => by
      rw [k2_one_coeff]; split_ifs <;> simp
  · simpa [k2_one_coeff] using norm_coeff_le 1 0

private lemma k2_attains_norm {x : K2} (hx : x ≠ 0) :
    ∃ m : ℤ, ∃ i₀ : ℤ, k2Norm x = (2 : ℝ) ^ m ∧ ‖x.coeff i₀‖ = k2Norm x ∧
      ∀ i < i₀, ‖x.coeff i‖ < k2Norm x := by
  have hj_ex : ∃ j : ℤ, x.coeff j ≠ 0 := by
    by_contra h; push Not at h; exact hx (K2.ext h)
  obtain ⟨j₁, hj₁⟩ := hj_ex
  obtain ⟨m₁, hm₁⟩ := q2_norm_zpow (x.coeff j₁) hj₁
  have hbdd_m : ∃ U : ℤ, ∀ m : ℤ, (∃ i : ℤ, ‖x.coeff i‖ = (2 : ℝ) ^ m) → m ≤ U := by
    refine ⟨Nat.ceil (k2Norm x), fun m ⟨i, hi⟩ => ?_⟩
    by_cases hm : m ≤ 0
    · exact hm.trans (Int.natCast_nonneg _)
    · push Not at hm
      have h2m : (m : ℝ) ≤ (2 : ℝ) ^ m := by
        lift m to ℕ using hm.le
        exact_mod_cast Nat.lt_two_pow_self (n := m) |>.le
      have : (m : ℝ) ≤ (Nat.ceil (k2Norm x) : ℝ) :=
        h2m.trans ((hi ▸ norm_coeff_le x i).trans (Nat.le_ceil _))
      exact_mod_cast this
  obtain ⟨U, hU⟩ := hbdd_m
  have hex_max : ∃ m₀ : ℤ, (∃ i : ℤ, ‖x.coeff i‖ = (2 : ℝ) ^ m₀) ∧
      ∀ m : ℤ, (∃ i : ℤ, ‖x.coeff i‖ = (2 : ℝ) ^ m) → m ≤ m₀ := by
    classical
    let P : ℕ → Prop := fun d => ∃ i : ℤ, ‖x.coeff i‖ = (2 : ℝ) ^ (U - (d : ℤ))
    have hP : ∃ d : ℕ, P d := ⟨Int.toNat (U - m₁), j₁, by
      have := hU m₁ ⟨j₁, hm₁⟩
      have he : U - (Int.toNat (U - m₁) : ℤ) = m₁ := by omega
      rwa [he]⟩
    refine ⟨U - (Nat.find hP : ℤ), Nat.find_spec hP, fun m hm => ?_⟩
    have hmU := hU m hm
    have hle : Nat.find hP ≤ Int.toNat (U - m) :=
      Nat.find_min' hP (by
        show ∃ i : ℤ, ‖x.coeff i‖ = (2 : ℝ) ^ (U - (Int.toNat (U - m) : ℤ))
        rw [show U - (Int.toNat (U - m) : ℤ) = m by omega]; exact hm)
    have : (Nat.find hP : ℤ) ≤ Int.toNat (U - m) := Int.ofNat_le.2 hle
    omega
  obtain ⟨m₀, ⟨i₁, hi₁⟩, hm₀⟩ := hex_max
  have hnorm_eq : k2Norm x = (2 : ℝ) ^ m₀ := by
    apply le_antisymm
    · refine (k2Norm_le_iff (by positivity)).2 fun i => ?_
      by_cases h0 : x.coeff i = 0
      · simp [h0]; positivity
      · obtain ⟨m, hm⟩ := q2_norm_zpow (x.coeff i) h0
        rw [hm]
        exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (hm₀ m ⟨i, hm⟩)
    · exact hi₁ ▸ norm_coeff_le x i₁
  obtain ⟨L, hL⟩ := k2_eventually_atBot (x := x) (show 0 < (2 : ℝ) ^ m₀ by positivity)
  classical
  let Q : ℕ → Prop := fun d => ‖x.coeff (L + (d : ℤ))‖ = (2 : ℝ) ^ m₀
  have hQ : ∃ d : ℕ, Q d := by
    have hLi : L < i₁ := by
      by_contra hge; exact (hL i₁ (le_of_not_gt hge)).ne hi₁
    refine ⟨Int.toNat (i₁ - L), ?_⟩
    show ‖x.coeff (L + (Int.toNat (i₁ - L) : ℤ))‖ = (2 : ℝ) ^ m₀
    rw [show L + (Int.toNat (i₁ - L) : ℤ) = i₁ by omega]; exact hi₁
  set i₀ : ℤ := L + (Nat.find hQ : ℤ)
  refine ⟨m₀, i₀, hnorm_eq, (Nat.find_spec hQ).trans hnorm_eq.symm, fun i hi => ?_⟩
  rw [hnorm_eq]
  refine lt_of_le_of_ne (hnorm_eq ▸ norm_coeff_le x i) fun heq => ?_
  by_cases hiL : i ≤ L
  · exact (hL i hiL).ne heq
  · have hmin : Nat.find hQ ≤ Int.toNat (i - L) :=
      Nat.find_min' hQ (by
        show ‖x.coeff (L + (Int.toNat (i - L) : ℤ))‖ = (2 : ℝ) ^ m₀
        rw [show L + (Int.toNat (i - L) : ℤ) = i by omega]; exact heq)
    have : (Nat.find hQ : ℤ) ≤ Int.toNat (i - L) := Int.ofNat_le.2 hmin
    dsimp only [i₀] at hi; omega

private lemma k2Norm_mul (x y : K2) : k2Norm (x * y) = k2Norm x * k2Norm y := by
  by_cases hx : x = 0
  · rw [hx, zero_mul, k2Norm_eq_zero_iff.2 rfl, zero_mul]
  by_cases hy : y = 0
  · rw [hy, mul_zero, k2Norm_eq_zero_iff.2 rfl, mul_zero]
  apply le_antisymm (k2Norm_mul_le x y)
  obtain ⟨_, i₁, _, hi₁, hlt₁⟩ := k2_attains_norm hx
  obtain ⟨_, i₂, _, hi₂, hlt₂⟩ := k2_attains_norm hy
  have hpos₁ : 0 < k2Norm x := lt_of_le_of_ne (k2Norm_nonneg x)
    (fun h => hx (k2Norm_eq_zero_iff.1 h.symm))
  have hpos₂ : 0 < k2Norm y := lt_of_le_of_ne (k2Norm_nonneg y)
    (fun h => hy (k2Norm_eq_zero_iff.1 h.symm))
  have hpeak : ‖(x * y).coeff (i₁ + i₂)‖ = k2Norm x * k2Norm y := by
    have hsum := (k2_mul_summable x y (i₁ + i₂)).hasSum
    have heq := q2_norm_hasSum_eq hsum i₁ fun j hj => by
      rw [norm_mul, norm_mul, show i₁ + i₂ - i₁ = i₂ by omega, hi₁, hi₂]
      rcases lt_or_gt_of_ne hj with hlt | hgt
      · exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_left (norm_coeff_le y _) (norm_nonneg _))
          (mul_lt_mul_of_pos_right (hlt₁ j hlt) hpos₂)
      · exact lt_of_le_of_lt
          (mul_le_mul_of_nonneg_right (norm_coeff_le x j) (norm_nonneg _))
          (mul_lt_mul_of_pos_left (hlt₂ (i₁ + i₂ - j) (by omega)) hpos₁)
    exact heq.trans (by rw [norm_mul, add_sub_cancel_left, hi₁, hi₂])
  exact hpeak ▸ norm_coeff_le (x * y) (i₁ + i₂)

private lemma k2Norm_pow (x : K2) (n : ℕ) : k2Norm (x ^ n) = k2Norm x ^ n := by
  induction n with
  | zero => simp [k2Norm_one]
  | succ n ih => rw [pow_succ, k2Norm_mul, ih, pow_succ]

private instance k2MetricSpace : MetricSpace K2 where
  dist x y := k2Norm (x - y)
  dist_self x := by show k2Norm (x - x) = 0; rw [sub_self]; exact k2Norm_eq_zero_iff.2 rfl
  dist_comm x y := by
    show k2Norm (x - y) = k2Norm (y - x)
    rw [← neg_sub y x]; exact k2Norm_neg (y - x)
  dist_triangle x y z := by
    show k2Norm (x - z) ≤ k2Norm (x - y) + k2Norm (y - z)
    rw [show x - z = (x - y) + (y - z) by ring]
    exact (k2Norm_add_le _ _).trans
      (max_le_add_of_nonneg (k2Norm_nonneg _) (k2Norm_nonneg _))
  eq_of_dist_eq_zero h := sub_eq_zero.1 (k2Norm_eq_zero_iff.1 h)

private instance k2Ultrametric : IsUltrametricDist K2 :=
  ⟨fun x y z => by
    show k2Norm (x - z) ≤ max (k2Norm (x - y)) (k2Norm (y - z))
    rw [show x - z = (x - y) + (y - z) by ring]
    exact k2Norm_add_le _ _⟩

private instance k2CompleteSpace : CompleteSpace K2 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  rw [Metric.cauchySeq_iff] at hu
  have hci : ∀ i : ℤ, CauchySeq (fun n : ℕ => (u n).coeff i) := fun i => by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => lt_of_le_of_lt ?_ (hN m hm n hn)⟩
    rw [dist_eq_norm, ← k2_sub_coeff]; exact norm_coeff_le (u m - u n) i
  choose a ha using fun i => cauchySeq_tendsto_of_complete (hci i)
  have hunif : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ i : ℤ, ‖(u n).coeff i - a i‖ ≤ ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn i => ?_⟩
    have ht : Tendsto (fun m => ‖(u n).coeff i - (u m).coeff i‖) atTop
        (nhds ‖(u n).coeff i - a i‖) :=
      ((tendsto_const_nhds.sub (ha i)).norm)
    exact le_of_tendsto ht ((eventually_ge_atTop N).mono fun m hm =>
      (lt_of_le_of_lt (by
        rw [← k2_sub_coeff]; exact norm_coeff_le (u n - u m) i) (hN n hn m hm)).le)
  have hser : IsTwoDimSeries ℚ_[2] a := by
    refine ⟨?_, ?_⟩
    · obtain ⟨N, hN⟩ := hunif 1 zero_lt_one
      refine ⟨k2Norm (u N) + 1, fun i => ?_⟩
      have := q2_norm_sub_le ((u N).coeff i) ((u N).coeff i - a i)
      rw [sub_sub_cancel] at this
      exact this.trans (max_le ((norm_coeff_le _ i).trans (by linarith))
        ((hN N le_rfl i).trans (by linarith [k2Norm_nonneg (u N)])))
    · rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
      obtain ⟨M, hM⟩ := k2_eventually_atBot (x := u N) (half_pos hε)
      rw [eventually_atBot]
      refine ⟨M, fun i hi => ?_⟩
      simp only [dist_zero_right]
      have := q2_norm_sub_le ((u N).coeff i) ((u N).coeff i - a i)
      rw [sub_sub_cancel] at this
      exact lt_of_le_of_lt (this.trans (max_le (hM i hi).le (hN N le_rfl i)))
        (half_lt_self hε)
  refine ⟨⟨a, hser⟩, Metric.tendsto_atTop.2 fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hunif (ε / 2) (half_pos hε)
  exact ⟨N, fun n hn => lt_of_le_of_lt
    ((k2Norm_le_iff (half_pos hε).le).2 fun i => by
      rw [k2_sub_coeff]; exact hN n hn i) (half_lt_self hε)⟩

private lemma k2_geom_small {w : K2} (hw : k2Norm w < 1) : ∃ q : K2, q * (1 - w) = 1 := by
  let S : ℕ → K2 := fun n => ∑ k ∈ Finset.range n, w ^ k
  have hcau : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun n : ℕ => k2Norm w ^ n) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (k2Norm_nonneg w) hw
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hstep : ∀ a b : ℕ, N ≤ a → a ≤ b → dist (S b) (S a) < ε := by
      intro a b ha hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => simp [hε]
      | succ d ih =>
        have hd1 : dist (S (a + (d + 1))) (S (a + d)) < ε := by
          show k2Norm (S (a + d + 1) - S (a + d)) < ε
          simp only [S, Finset.sum_range_succ, add_sub_cancel_left, k2Norm_pow]
          have hlt := hN (a + d) (by omega)
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (k2Norm_nonneg w) _)] at hlt
          simpa only [Nat.add_assoc] using hlt
        exact lt_of_le_of_lt (dist_triangle_max _ (S (a + d)) _) (max_lt hd1 (ih (by omega)))
    rcases le_total m n with hmn | hnm
    · rw [dist_comm]; exact hstep m n hm hmn
    · exact hstep n m hn hnm
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨q, ?_⟩
  have h1 : Tendsto (fun n => S n * (1 - w)) atTop (nhds (q * (1 - w))) := by
    rw [Metric.tendsto_atTop] at hq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hq (ε / (k2Norm (1 - w) + 1))
      (div_pos hε (by linarith [k2Norm_nonneg (1 - w)]))
    refine ⟨N, fun n hn => ?_⟩
    show k2Norm (S n * (1 - w) - q * (1 - w)) < ε
    rw [← sub_mul, k2Norm_mul]
    calc k2Norm (S n - q) * k2Norm (1 - w)
        ≤ k2Norm (S n - q) * (k2Norm (1 - w) + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (k2Norm_nonneg _)
      _ < (ε / (k2Norm (1 - w) + 1)) * (k2Norm (1 - w) + 1) :=
          mul_lt_mul_of_pos_right (hN n hn) (by linarith [k2Norm_nonneg (1 - w)])
      _ = ε := div_mul_cancel₀ _ (by linarith [k2Norm_nonneg (1 - w)])
  have h2 : Tendsto (fun n => S n * (1 - w)) atTop (nhds 1) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (k2Norm_nonneg w) hw
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ht ε hε
    refine ⟨N, fun n hn => ?_⟩
    show k2Norm (S n * (1 - w) - 1) < ε
    have hgeom : S n * (1 - w) - 1 = -(w ^ n) := by
      have hg := geom_sum_mul_neg w n; dsimp only [S]; linear_combination hg
    rw [hgeom, show k2Norm (-(w ^ n)) = k2Norm (w ^ n) from k2Norm_neg _, k2Norm_pow]
    have hlt := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (k2Norm_nonneg w) _)] at hlt
  exact tendsto_nhds_unique h1 h2

private lemma k2_pow_pos_vanish {s : K2} (hs : ∀ i ≤ 0, s.coeff i = 0) :
    ∀ (k : ℕ) (i : ℤ), i < (k : ℤ) → (s ^ k).coeff i = 0
  | 0, i, hi => by rw [pow_zero]; exact if_neg hi.ne
  | k + 1, i, hi => by
    rw [pow_succ]
    refine tsum_zero_of _ fun j => ?_
    by_cases hj : j < (k : ℤ)
    · simp [k2_pow_pos_vanish hs k j hj]
    · simp [hs (i - j) (by omega)]

private lemma k2_geom_pos {s : K2} (hnorm : k2Norm s ≤ 1) (hs : ∀ i ≤ 0, s.coeff i = 0) :
    ∃ v : K2, k2Norm v ≤ 1 ∧ v * (1 - s) = 1 := by
  let a : ℤ → ℚ_[2] := fun i =>
    if i < 0 then 0 else ∑ k ∈ Finset.range (i.toNat + 1), (s ^ k).coeff i
  have hbd : ∀ i : ℤ, ‖a i‖ ≤ 1 := fun i => by
    dsimp [a]; split_ifs
    · simp
    · refine q2_norm_finset_sum_le _ _ zero_le_one fun k _ => ?_
      exact (norm_coeff_le _ i).trans ((k2Norm_pow s k).le.trans (pow_le_one₀ (k2Norm_nonneg s)
        hnorm))
  let v : K2 := ⟨a, ⟨1, hbd⟩,
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0 : ℤ)).mono fun i hi => by  simp [a, hi])⟩
  refine ⟨v, (k2Norm_le_iff zero_le_one).2 hbd, K2.ext fun i => ?_⟩
  by_cases hi : i < 0
  · rw [k2_one_coeff, if_neg hi.ne]
    refine tsum_zero_of _ fun j => ?_
    by_cases hj : j < 0
    · simp [v, a, hj]
    · have hc : (1 - s).coeff (i - j) = 0 := by
        have hlt : i - j < 0 := by linarith [le_of_not_gt hj]
        rw [k2_sub_coeff, k2_one_coeff, if_neg hlt.ne, hs (i - j) hlt.le, sub_zero]
      simp [hc]
  · set N : ℕ := i.toNat + 1
    let vN : K2 := ∑ k ∈ Finset.range N, s ^ k
    have hvN_coeff : ∀ j ≤ i, v.coeff j = vN.coeff j := by
      intro j hj
      have hsum_c : vN.coeff j = ∑ k ∈ Finset.range N, (s ^ k).coeff j := by
        dsimp [vN]
        induction N with
        | zero => simp [k2_zero_coeff]
        | succ m ihm => simp [Finset.sum_range_succ, k2_add_coeff, ihm]
      rw [hsum_c]; dsimp [v, a]
      split_ifs with hj0
      · symm; exact Finset.sum_eq_zero fun k _ => k2_pow_pos_vanish hs k j (by omega)
      · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnk => ?_
        simp only [Finset.mem_range] at hk hnk
        exact k2_pow_pos_vanish hs k j (by omega)
    have hmul_eq : (v * (1 - s)).coeff i = (vN * (1 - s)).coeff i := by
      refine tsum_congr fun j => ?_
      by_cases hj : j ≤ i
      · rw [hvN_coeff j hj]
      · have hc : (1 - s).coeff (i - j) = 0 := by
          have hlt : i - j < 0 := by linarith [lt_of_not_ge hj]
          rw [k2_sub_coeff, k2_one_coeff, if_neg hlt.ne, hs (i - j) hlt.le, sub_zero]
        simp [hc]
    rw [hmul_eq]
    have hgeom : vN * (1 - s) = 1 - s ^ N := by
      have := geom_sum_mul_neg s N; dsimp [vN]; linear_combination this
    rw [hgeom, k2_sub_coeff, k2_pow_pos_vanish hs N i (by omega), sub_zero]

private lemma k2_exists_inv {x : K2} (hx : x ≠ 0) : ∃ y : K2, y * x = 1 := by
  obtain ⟨_, i₀, _, hi₀, hlt₀⟩ := k2_attains_norm hx
  have hc0 : x.coeff i₀ ≠ 0 := fun h => by
    rw [h, norm_zero] at hi₀; exact hx (k2Norm_eq_zero_iff.1 hi₀.symm)
  let c : K2 := k2Monomial (-i₀) (x.coeff i₀)⁻¹
  let u : K2 := c * x
  have hu_coeff : ∀ i : ℤ, u.coeff i = (x.coeff i₀)⁻¹ * x.coeff (i + i₀) := fun i => by
    change (∑' j : ℤ, c.coeff j * x.coeff (i - j)) = _
    rw [tsum_eq_single (-i₀)]
    · simp [c, k2Monomial, sub_neg_eq_add]
    · intro j hj; simp [c, k2Monomial, hj]
  have hu0 : u.coeff 0 = 1 := by simp [hu_coeff, inv_mul_cancel₀ hc0]
  have hu_le : ∀ i : ℤ, ‖u.coeff i‖ ≤ 1 := fun i => by
    rw [hu_coeff, norm_mul, norm_inv, hi₀]
    exact (inv_mul_le_iff₀ (hi₀ ▸ norm_pos_iff.2 hc0)).2 (by simpa using norm_coeff_le x (i + i₀))
  have hu_neg : ∀ i < 0, ‖u.coeff i‖ ≤ (2 : ℝ)⁻¹ := fun i hi => by
    apply q2_norm_le_half_of_lt_one
    rw [hu_coeff, norm_mul, norm_inv, hi₀]
    exact (inv_mul_lt_iff₀ (hi₀ ▸ norm_pos_iff.2 hc0)).2
      (by simpa using hlt₀ (i + i₀) (by omega))
  let s : K2 := ⟨fun i => if 0 < i then -u.coeff i else 0,
    ⟨1, fun i => by dsimp only; split_ifs <;> simp [hu_le]⟩,
    tendsto_const_nhds.congr' ((eventually_lt_atBot (0 : ℤ)).mono fun i hi => by  simp [not_lt.2
      hi.le])⟩
  let r : K2 := ⟨fun i => if i < 0 then -u.coeff i else 0,
    ⟨(2 : ℝ)⁻¹, fun i => by dsimp only; split_ifs with h; simpa using hu_neg i h; norm_num⟩,
    (u.hseries.2.neg).congr' ((eventually_lt_atBot (0 : ℤ)).mono fun i hi => by  simp [hi])⟩
  have hur : u = (1 - s) - r := K2.ext fun i => by
    simp only [k2_sub_coeff, k2_one_coeff, s, r]
    rcases lt_trichotomy i 0 with hlt | rfl | hgt
    · rw [if_neg hlt.ne, if_neg (not_lt.2 hlt.le), if_pos hlt]; ring
    · rw [if_pos rfl, hu0]; norm_num
    · rw [if_neg hgt.ne', if_pos hgt, if_neg (not_lt.2 hgt.le)]; ring
  obtain ⟨v, hv_norm, hv⟩ := k2_geom_pos (s := s)
    ((k2Norm_le_iff zero_le_one).2 fun i => by
      change ‖if 0 < i then -u.coeff i else 0‖ ≤ 1; split_ifs <;> simp [hu_le])
    (fun i hi => if_neg (not_lt.2 hi))
  have hvr : k2Norm (v * r) < 1 := by
    rw [k2Norm_mul]
    have hr : k2Norm r ≤ (2 : ℝ)⁻¹ := (k2Norm_le_iff (by norm_num)).2 fun i => by
      dsimp [r]; split_ifs with h; simpa using hu_neg i h; norm_num
    nlinarith [k2Norm_nonneg v, k2Norm_nonneg r]
  obtain ⟨q, hq⟩ := k2_geom_small hvr
  refine ⟨q * v * c, ?_⟩
  calc q * v * c * x = q * (v * u) := by ring
    _ = q * (v * (1 - s) - v * r) := by rw [hur]; ring
    _ = q * (1 - v * r) := by rw [hv]
    _ = 1 := hq

private def k2Inv (x : K2) : K2 := by
  classical
  exact if hx : x = 0 then 0 else Classical.choose (k2_exists_inv hx)

private instance k2Field : Field K2 where
  toCommRing := k2CommRing
  inv := k2Inv
  exists_pair_ne := ⟨0, 1, fun h => by
    have := congrArg (fun w : K2 => w.coeff 0) h
    simp [k2_zero_coeff, k2_one_coeff] at this⟩
  mul_inv_cancel x hx := by
    classical
    change x * k2Inv x = 1
    rw [mul_comm]; unfold k2Inv; rw [dif_neg hx]
    exact Classical.choose_spec (k2_exists_inv hx)
  inv_zero := by classical change k2Inv 0 = 0; unfold k2Inv; simp
  nnqsmul := _
  nnqsmul_def _ _ := rfl
  qsmul := _
  qsmul_def _ _ := rfl

private instance k2NormedField : NontriviallyNormedField K2 where
  toField := k2Field
  toMetricSpace := k2MetricSpace
  norm := k2Norm
  dist_eq x y := by
    show k2Norm (x - y) = k2Norm (-x + y)
    rw [show -x + y = -(x - y) by ring]; exact (k2Norm_neg _).symm
  norm_mul := k2Norm_mul
  non_trivial := ⟨k2Monomial 0 (2⁻¹ : ℚ_[2]), by
    have : ‖(2⁻¹ : ℚ_[2])‖ ≤ k2Norm (k2Monomial 0 (2⁻¹ : ℚ_[2])) := by
      simpa [k2Monomial] using norm_coeff_le (k2Monomial 0 (2⁻¹ : ℚ_[2])) 0
    rw [norm_inv, q2_norm_two] at this
    change 1 < k2Norm _; linarith⟩

private def q2ToK2 : ℚ_[2] →+* K2 where
  toFun c := k2Monomial 0 c
  map_zero' := K2.ext fun i => by dsimp [k2Monomial]; rw [k2_zero_coeff]; split_ifs <;> rfl
  map_one' := K2.ext fun i => rfl
  map_add' a b := K2.ext fun i => by rw [k2_add_coeff]; dsimp [k2Monomial]; split_ifs <;> simp
  map_mul' a b := K2.ext fun i => by
    show (if i = 0 then a * b else 0) = ∑' j : ℤ, (k2Monomial 0 a).coeff j *
      (k2Monomial 0 b).coeff (i - j)
    rw [tsum_eq_single 0]
    · simp [k2Monomial]
    · intro j hj; simp [k2Monomial, hj]

private instance k2AlgebraQ2 : Algebra ℚ_[2] K2 := q2ToK2.toAlgebra

private lemma k2_algebraMap_coeff (c : ℚ_[2]) (i : ℤ) :
    (algebraMap ℚ_[2] K2 c).coeff i = if i = 0 then c else 0 := rfl

private lemma k2_norm_algebraMap (c : ℚ_[2]) : ‖algebraMap ℚ_[2] K2 c‖ = ‖c‖ := by
  apply le_antisymm
  · exact (k2Norm_le_iff (norm_nonneg c)).2 fun i => by
      rw [k2_algebraMap_coeff]; split_ifs <;> simp [norm_nonneg]
  · have := norm_coeff_le (algebraMap ℚ_[2] K2 c) 0
    rwa [k2_algebraMap_coeff, if_pos rfl] at this

private def D2 : TwoDimLocalFieldData ℚ_[2] K2 where
  coeff x := x.coeff
  coeff_series x := x.hseries
  coeff_injective _ _ h := K2.ext (congrFun h)
  coeff_surjective a ha := ⟨⟨a, ha⟩, rfl⟩
  coeff_zero _ := rfl
  coeff_add _ _ _ := rfl
  coeff_mul x y i := (k2_mul_summable x y i).hasSum
  coeff_algebraMap _ _ := rfl
  norm_eq _ := rfl

/-! ### Section 3: Parshin convergence of `xSeq n = 2 T^n` in `μ_{K2}` -/

private def xSeq (n : ℕ) : K2 := k2Monomial (n : ℤ) (2 : ℚ_[2])

private lemma xSeq_mem_muK (n : ℕ) : xSeq n ∈ muK D2 := by
  intro i
  dsimp [D2, maxIdeal, xSeq, k2Monomial]
  split_ifs
  · rw [q2_norm_two]; norm_num
  · simp

private lemma xSeq_norm (n : ℕ) : ‖xSeq n‖ = (2 : ℝ)⁻¹ := by
  apply le_antisymm
  · refine (k2Norm_le_iff (by norm_num)).2 fun i => ?_
    dsimp [xSeq, k2Monomial]; split_ifs
    · rw [q2_norm_two]
    · norm_num
  · have h : ‖(xSeq n).coeff (n : ℤ)‖ ≤ ‖xSeq n‖ := norm_coeff_le (xSeq n) (n : ℤ)
    simpa [xSeq, k2Monomial, q2_norm_two] using h

private lemma isParshinBasicZero_inter {V₁ V₂ : Set K2}
    (h₁ : IsParshinBasicZero D2 V₁) (h₂ : IsParshinBasicZero D2 V₂) :
    IsParshinBasicZero D2 (V₁ ∩ V₂) := by
  obtain ⟨U₁, hn₁, hr₁, ⟨s₁, hs₁⟩, rfl⟩ := h₁
  obtain ⟨U₂, hn₂, hr₂, ⟨s₂, hs₂⟩, rfl⟩ := h₂
  refine ⟨fun i => U₁ i ∩ U₂ i, fun i => Filter.inter_mem (hn₁ i) (hn₂ i),
    fun r => ((hr₁ r).and (hr₂ r)).mono fun i hi => subset_inter hi.1 hi.2,
    ⟨max s₁ s₂, fun i => subset_inter ?_ ?_⟩, ?_⟩
  · refine fun a ha => hs₁ i fun π hπ => (ha π hπ).trans ?_
    rw [q2_norm_uniformizer hπ]
    exact zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) (le_max_left _ _)
  · refine fun a ha => hs₂ i fun π hπ => (ha π hπ).trans ?_
    rw [q2_norm_uniformizer hπ]
    exact zpow_le_zpow_right_of_le_one₀ (by norm_num) (by norm_num) (le_max_right _ _)
  · ext x; simp [forall_and]

private lemma isParshinOpen_univ : IsParshinOpen D2 univ := fun x _ =>
  ⟨univ, ⟨fun _ => univ, fun _ => univ_mem, fun _ => Eventually.of_forall fun _ => subset_univ _,
    ⟨0, fun _ => subset_univ _⟩, by ext; simp⟩, fun _ _ => trivial⟩

private lemma isParshinOpen_inter {S₁ S₂ : Set K2}
    (h₁ : IsParshinOpen D2 S₁) (h₂ : IsParshinOpen D2 S₂) : IsParshinOpen D2 (S₁ ∩ S₂) := by
  rintro x ⟨hx₁, hx₂⟩
  obtain ⟨V₁, hV₁, hs₁⟩ := h₁ x hx₁
  obtain ⟨V₂, hV₂, hs₂⟩ := h₂ x hx₂
  exact ⟨V₁ ∩ V₂, isParshinBasicZero_inter hV₁ hV₂, fun y hy => ⟨hs₁ y hy.1, hs₂ y hy.2⟩⟩

private lemma exists_xSeq_mem_parshin {W : Set K2} (hW : W ∈ parshinNhdsZero D2) :
    ∃ n : ℕ, xSeq (n + 1) ∈ W := by
  let idx := {S : Set K2 // IsParshinOpen D2 S ∧ (0 : K2) ∈ S}
  have heq : parshinNhdsZero D2 = ⨅ t : idx, principal t.1 := by
    unfold parshinNhdsZero
    apply le_antisymm
    · exact le_iInf fun t => iInf_le_of_le t.1 (iInf_le_of_le t.2.1 (iInf_le (fun _ => principal
      t.1) t.2.2))
    · exact le_iInf fun S => le_iInf fun hS => le_iInf fun h0 =>
        iInf_le (fun t : idx => principal t.1) ⟨S, hS, h0⟩
  rw [heq] at hW
  have hne : Nonempty idx := ⟨⟨univ, isParshinOpen_univ, trivial⟩⟩
  have hdir : Directed (· ≥ ·) (fun t : idx => principal t.1) := fun a b => by
    exact Exists.intro (Subtype.mk (a.1 ∩ b.1) (And.intro (isParshinOpen_inter a.2.1 b.2.1)
      (And.intro a.2.2 b.2.2)))
      (And.intro (principal_mono.2 inter_subset_left) (principal_mono.2 inter_subset_right))
  obtain ⟨t, ht⟩ := (mem_iInf_of_directed hdir W).1 hW
  simp only [mem_principal] at ht
  obtain ⟨V, ⟨U, hU0, hUr, _, rfl⟩, hVS⟩ := t.2.1 0 t.2.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hUr 1)
  set n : ℕ := Int.toNat N
  refine ⟨n, ht ?_⟩
  simpa using hVS (xSeq (n + 1)) fun i => by
    dsimp [D2, xSeq, k2Monomial]
    split_ifs with hi
    · apply hN i (by omega)
      intro π hπ
      rw [q2_norm_two, q2_norm_uniformizer hπ, zpow_one]
    · exact mem_of_mem_nhds (hU0 i)

/-! ### Section 4: Multiplicative Lubin-Tate formal group `F_m` over `ℤ_[2]` -/

private def Fm : MvPowerSeries (Fin 2) ℤ_[2] :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1

private def invFm : PowerSeries ℤ_[2] :=
  PowerSeries.mk fun k => if k = 0 then 0 else (-1 : ℤ_[2]) ^ k

private lemma hasSubst_pair {τ : Type*} (a b : MvPowerSeries τ ℤ_[2])
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.HasSubst ![a, b] :=
  MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by fin_cases i <;> simpa

private lemma subst_Fm {τ : Type*} (a b : MvPowerSeries τ ℤ_[2])
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    MvPowerSeries.subst ![a, b] Fm = a + b + a * b := by
  have hs := hasSubst_pair a b ha hb
  simp [Fm, MvPowerSeries.subst_add hs, MvPowerSeries.subst_mul hs, MvPowerSeries.subst_X hs]

private lemma constCoeff_Fm : MvPowerSeries.constantCoeff Fm = 0 := by
  simp [Fm]

private lemma isFormalGroupLaw_Fm : IsFormalGroupLaw Fm := by
  refine ⟨constCoeff_Fm, ?_, ?_, ?_, ?_⟩
  · rw [subst_Fm _ _ PowerSeries.constantCoeff_X (map_zero _)]; ring
  · rw [subst_Fm _ _ (map_zero _) PowerSeries.constantCoeff_X]; ring
  · rw [subst_Fm _ _ (MvPowerSeries.constantCoeff_X _) (MvPowerSeries.constantCoeff_X _)]
    dsimp [Fm]; ring
  · have h0 : MvPowerSeries.constantCoeff
        (MvPowerSeries.X (0 : Fin 3) : MvPowerSeries (Fin 3) ℤ_[2]) = 0 :=
      MvPowerSeries.constantCoeff_X _
    have h1 : MvPowerSeries.constantCoeff
        (MvPowerSeries.X (1 : Fin 3) : MvPowerSeries (Fin 3) ℤ_[2]) = 0 :=
      MvPowerSeries.constantCoeff_X _
    have h2 : MvPowerSeries.constantCoeff
        (MvPowerSeries.X (2 : Fin 3) : MvPowerSeries (Fin 3) ℤ_[2]) = 0 :=
      MvPowerSeries.constantCoeff_X _
    have hs01 := subst_Fm _ _ h0 h1
    have hs12 := subst_Fm _ _ h1 h2
    have hc01 : MvPowerSeries.constantCoeff
        (MvPowerSeries.subst
          ![(MvPowerSeries.X (0 : Fin 3) : MvPowerSeries (Fin 3) ℤ_[2]), MvPowerSeries.X 1] Fm) =
        0 := by simp [hs01, h0, h1]
    have hc12 : MvPowerSeries.constantCoeff
        (MvPowerSeries.subst
          ![(MvPowerSeries.X (1 : Fin 3) : MvPowerSeries (Fin 3) ℤ_[2]), MvPowerSeries.X 2] Fm) =
        0 := by simp [hs12, h1, h2]
    rw [subst_Fm _ _ hc01 h2, subst_Fm _ _ h0 hc12, hs01, hs12]; ring

private lemma formalMul_two_Fm :
    formalMul Fm 2 = 2 * (PowerSeries.X : PowerSeries ℤ_[2]) + PowerSeries.X ^ 2 := by
  have h1 : formalMul Fm 1 = PowerSeries.X := by
    change MvPowerSeries.subst ![PowerSeries.X, 0] Fm = PowerSeries.X
    rw [subst_Fm _ _ PowerSeries.constantCoeff_X (map_zero _)]; ring
  change MvPowerSeries.subst ![PowerSeries.X, formalMul Fm 1] Fm = _
  rw [h1, subst_Fm _ _ PowerSeries.constantCoeff_X PowerSeries.constantCoeff_X]; ring

private lemma isLubinTate_Fm : IsLubinTateFormalGroup Fm := by
  refine ⟨isFormalGroupLaw_Fm, 2 * PowerSeries.X + PowerSeries.X ^ 2, ?_, ?_, ?_, ?_⟩
  · simp
  · have hc : PowerSeries.coeff 1
        (2 * (PowerSeries.X : PowerSeries ℤ_[2]) + PowerSeries.X ^ 2) = 2 := by
      rw [two_mul, map_add, map_add, PowerSeries.coeff_one_X, PowerSeries.coeff_X_pow,
        if_neg (by norm_num : (1 : ℕ) ≠ 2), add_zero, one_add_one_eq_two]
    rw [hc]; exact q2_norm_two
  · have hsub_e : ∀ (u : MvPowerSeries (Fin 2) ℤ_[2]),
        MvPowerSeries.constantCoeff u = 0 →
        PowerSeries.subst u (2 * (PowerSeries.X : PowerSeries ℤ_[2]) + PowerSeries.X ^ 2) =
          2 * u + u ^ 2 := fun u hu => by
      have hs : PowerSeries.HasSubst u := PowerSeries.HasSubst.of_constantCoeff_zero hu
      rw [two_mul, two_mul, PowerSeries.subst_add hs, PowerSeries.subst_add hs,
        PowerSeries.subst_pow hs, PowerSeries.subst_X hs]
    have h0 := hsub_e (MvPowerSeries.X 0) (MvPowerSeries.constantCoeff_X _)
    have h1 := hsub_e (MvPowerSeries.X 1) (MvPowerSeries.constantCoeff_X _)
    have hc0 : MvPowerSeries.constantCoeff
        (2 * (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[2]) +
          MvPowerSeries.X 0 ^ 2) = 0 := by simp [two_mul]
    have hc1 : MvPowerSeries.constantCoeff
        (2 * (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[2]) +
          MvPowerSeries.X 1 ^ 2) = 0 := by simp [two_mul]
    rw [hsub_e Fm constCoeff_Fm, h0, h1, subst_Fm _ _ hc0 hc1]
    dsimp [Fm]; ring
  · intro k
    rw [Ideal.mem_span_singleton, two_mul]
    rw [map_add, map_add, PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
    rcases k with _ | _ | _ | k
    · simp
    · simp [one_add_one_eq_two]
    · simp
    · simp

private lemma isFormalInverse_Fm : IsFormalInverse Fm invFm := by
  have hc0 : PowerSeries.constantCoeff invFm = 0 := by simp [invFm]
  refine ⟨hc0, ?_⟩
  rw [subst_Fm _ _ PowerSeries.constantCoeff_X hc0]
  ext k
  rcases k with _ | _ | k
  · simp [invFm]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, invFm]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_X, invFm, pow_succ]

private abbrev AK2 := AlgebraicClosure K2

private lemma ak2_snorm_def (x : AK2) :
    spectralNorm K2 AK2 x = spectralMulAlgNorm K2 AK2 x := rfl

private lemma ak2_snorm_zero : spectralNorm K2 AK2 0 = 0 := map_zero (spectralMulAlgNorm K2 AK2)
private lemma ak2_snorm_one : spectralNorm K2 AK2 1 = 1 := map_one (spectralMulAlgNorm K2 AK2)
private lemma ak2_snorm_nonneg (x : AK2) : 0 ≤ spectralNorm K2 AK2 x :=
  apply_nonneg (spectralMulAlgNorm K2 AK2) x
private lemma ak2_snorm_mul (x y : AK2) :
    spectralNorm K2 AK2 (x * y) = spectralNorm K2 AK2 x * spectralNorm K2 AK2 y :=
  map_mul (spectralMulAlgNorm K2 AK2) x y
private lemma ak2_snorm_pow (x : AK2) (n : ℕ) :
    spectralNorm K2 AK2 (x ^ n) = spectralNorm K2 AK2 x ^ n :=
  map_pow (spectralMulAlgNorm K2 AK2) x n
private lemma ak2_snorm_neg (x : AK2) : spectralNorm K2 AK2 (-x) = spectralNorm K2 AK2 x :=
  map_neg_eq_map (spectralMulAlgNorm K2 AK2) x
private lemma ak2_snorm_add_le (x y : AK2) :
    spectralNorm K2 AK2 (x + y) ≤ max (spectralNorm K2 AK2 x) (spectralNorm K2 AK2 y) :=
  isNonarchimedean_spectralNorm x y
private lemma ak2_snorm_eq_zero {x : AK2} : spectralNorm K2 AK2 x = 0 ↔ x = 0 :=
  map_eq_zero_iff_eq_zero (spectralMulAlgNorm K2 AK2)

private lemma ak2_eq_of_tendsto_const {a b : AK2}
    (ha : Tendsto (fun _ : ℕ => spectralNorm K2 AK2 (a - b)) atTop (nhds 0)) : a = b :=
  sub_eq_zero.1 (ak2_snorm_eq_zero.1 (tendsto_nhds_unique tendsto_const_nhds ha))

private lemma hasSeriesEval_unique {φ : PowerSeries ℤ_[2]} {z v₁ v₂ : AK2}
    (h₁ : HasSeriesEval (K := K2) φ z v₁) (h₂ : HasSeriesEval (K := K2) φ z v₂) : v₁ = v₂ := by
  apply sub_eq_zero.1; apply ak2_snorm_eq_zero.1
  refine le_antisymm ?_ (ak2_snorm_nonneg _)
  have hm : Tendsto (fun N => max (spectralNorm K2 AK2
      ((∑ k ∈ Finset.range N, algebraMap K2 AK2 (algebraMap ℚ_[2] K2
        ((PowerSeries.coeff k φ : ℤ_[2]) : ℚ_[2])) * z ^ k) - v₂))
      (spectralNorm K2 AK2
      ((∑ k ∈ Finset.range N, algebraMap K2 AK2 (algebraMap ℚ_[2] K2
        ((PowerSeries.coeff k φ : ℤ_[2]) : ℚ_[2])) * z ^ k) - v₁))) atTop (nhds 0) := by
    simpa using h₂.max h₁
  refine ge_of_tendsto hm (Eventually.of_forall fun N => ?_)
  set sN := ∑ k ∈ Finset.range N,
    algebraMap K2 AK2 (algebraMap ℚ_[2] K2 ((PowerSeries.coeff k φ : ℤ_[2]) : ℚ_[2])) * z ^ k
  rw [show v₁ - v₂ = (sN - v₂) + -(sN - v₁) by ring]
  have h := ak2_snorm_add_le (sN - v₂) (-(sN - v₁))
  rwa [ak2_snorm_neg] at h

private lemma hasSeriesEval_mulTwo_iff {z val : AK2} :
    HasSeriesEval (K := K2) (formalMul Fm 2) z val ↔ 2 * z + z ^ 2 = val := by
  have hev : ∀ᶠ N : ℕ in atTop,
      (∑ k ∈ Finset.range N, algebraMap K2 AK2
        (algebraMap ℚ_[2] K2 ((PowerSeries.coeff k (formalMul Fm 2) : ℤ_[2]) : ℚ_[2])) *
          z ^ k) = 2 * z + z ^ 2 := by
    refine (eventually_ge_atTop 3).mono fun N hN => ?_
    rw [← Finset.sum_subset (Finset.range_mono hN)]
    · have hc0 : PowerSeries.coeff 0 (formalMul Fm 2) = 0 := by
        rw [formalMul_two_Fm, two_mul]; simp
      have hc1 : PowerSeries.coeff 1 (formalMul Fm 2) = 2 := by
        rw [formalMul_two_Fm, two_mul, map_add, map_add, PowerSeries.coeff_one_X,
          PowerSeries.coeff_X_pow]; simp [one_add_one_eq_two]
      have hc2 : PowerSeries.coeff 2 (formalMul Fm 2) = 1 := by
        rw [formalMul_two_Fm, two_mul, map_add, map_add, PowerSeries.coeff_X,
          PowerSeries.coeff_X_pow]; simp
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hc0, hc1, hc2,
        pow_zero, pow_one]
      have h2c : algebraMap K2 AK2 (algebraMap ℚ_[2] K2 ((2 : ℤ_[2]) : ℚ_[2])) = 2 := by
        change algebraMap K2 AK2 (algebraMap ℚ_[2] K2 2) = 2
        rw [map_ofNat, map_ofNat]
      rw [h2c]; push_cast; ring
    · intro k _ hk
      simp only [Finset.mem_range, not_lt] at hk
      have hc : PowerSeries.coeff k (formalMul Fm 2) = 0 := by
        rw [formalMul_two_Fm, two_mul, map_add, map_add, PowerSeries.coeff_X,
          PowerSeries.coeff_X_pow]
        simp [show k ≠ 1 by omega, show k ≠ 2 by omega]
      rw [hc]; push_cast; simp
  unfold HasSeriesEval
  have hcongr : (fun N : ℕ => spectralNorm K2 AK2
      ((∑ k ∈ Finset.range N, algebraMap K2 AK2
        (algebraMap ℚ_[2] K2 ((PowerSeries.coeff k (formalMul Fm 2) : ℤ_[2]) : ℚ_[2])) *
          z ^ k) - val)) =ᶠ[atTop]
      fun _ : ℕ => spectralNorm K2 AK2 (2 * z + z ^ 2 - val) :=
    hev.mono fun N hN => by dsimp only; rw [hN]
  rw [tendsto_congr' hcongr]
  refine ⟨ak2_eq_of_tendsto_const, fun h => by simp [h, ak2_snorm_zero]⟩

private lemma torsion_in_Q2 (z : AK2) (_ : spectralNorm K2 AK2 z < 1)
    (hz : HasSeriesEval (K := K2) (formalMul Fm 2) z 0) :
    ∃ c : ℚ_[2], algebraMap K2 AK2 (algebraMap ℚ_[2] K2 c) = z := by
  have h := hasSeriesEval_mulTwo_iff.1 hz
  have hfac : z * (z + 2) = 0 := by linear_combination h
  rcases mul_eq_zero.1 hfac with rfl | h2
  · exact ⟨0, by simp⟩
  · exact ⟨-2, by rw [map_neg, map_ofNat, map_neg, map_ofNat]; linear_combination -h2⟩

private lemma hasSeriesEval_invFm {w : AK2} (hw : spectralNorm K2 AK2 w < 1) :
    HasSeriesEval (K := K2) invFm w (-w / (1 + w)) := by
  have h1w_ne : 1 + w ≠ 0 := fun h => by
    have : (1 : ℝ) = spectralNorm K2 AK2 w := by
      calc (1 : ℝ) = spectralNorm K2 AK2 1 := ak2_snorm_one.symm
        _ = spectralNorm K2 AK2 (-w) := by congr 1; linear_combination h
        _ = spectralNorm K2 AK2 w := ak2_snorm_neg w
    linarith
  have h1w_norm : spectralNorm K2 AK2 (1 + w) = 1 := by
    apply le_antisymm
    · exact (ak2_snorm_add_le 1 w).trans (max_le (by rw [ak2_snorm_one]) hw.le)
    · have := ak2_snorm_add_le (1 + w) (-w)
      rw [add_neg_cancel_right, ak2_snorm_one, ak2_snorm_neg] at this
      exact (le_max_iff.1 this).resolve_right (not_le_of_gt hw)
  have hinv_norm : spectralNorm K2 AK2 (1 + w)⁻¹ = 1 := by
    have := ak2_snorm_mul (1 + w) (1 + w)⁻¹
    rw [mul_inv_cancel₀ h1w_ne, ak2_snorm_one, h1w_norm, one_mul] at this
    exact this.symm
  have hgeom : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.range N,
        algebraMap K2 AK2 (algebraMap ℚ_[2] K2 ((PowerSeries.coeff k invFm : ℤ_[2]) : ℚ_[2])) *
          w ^ k) - (-w / (1 + w)) = -((-w) ^ N) * (1 + w)⁻¹ := by
    intro N hN
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    induction m with
    | zero =>
      rw [Finset.sum_range_one, invFm, PowerSeries.coeff_mk, if_pos rfl]
      push_cast; field_simp [h1w_ne]; ring
    | succ m ihm =>
      rw [Finset.sum_range_succ, add_sub_right_comm, ihm (Nat.succ_pos m)]
      have hc : algebraMap K2 AK2
          (algebraMap ℚ_[2] K2 ((PowerSeries.coeff (m + 1) invFm : ℤ_[2]) : ℚ_[2])) *
          w ^ (m + 1) = (-w) ^ (m + 1) := by
        rw [invFm, PowerSeries.coeff_mk, if_neg (Nat.succ_ne_zero m)]
        push_cast; rw [neg_pow]; ring
      rw [hc]
      have hstep : -((-w) ^ (m + 1)) * (1 + w)⁻¹ + (-w) ^ (m + 1) =
          -((-w) ^ (m + 1) * (-w)) * (1 + w)⁻¹ := by field_simp [h1w_ne]; ring
      simpa only [pow_succ] using hstep
  unfold HasSeriesEval
  have hcongr : (fun N : ℕ => spectralNorm K2 AK2
      ((∑ k ∈ Finset.range N, algebraMap K2 AK2
        (algebraMap ℚ_[2] K2 ((PowerSeries.coeff k invFm : ℤ_[2]) : ℚ_[2])) * w ^ k) -
          (-w / (1 + w)))) =ᶠ[atTop]
      fun N : ℕ => spectralNorm K2 AK2 w ^ N := by
    refine (eventually_ge_atTop 1).mono fun N hN => ?_
    dsimp only
    rw [hgeom N hN, ak2_snorm_mul, ak2_snorm_neg, ak2_snorm_pow, ak2_snorm_neg, hinv_norm, mul_one]
  rw [tendsto_congr' hcongr]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (ak2_snorm_nonneg w) hw

private lemma not_hasFormalSub_Fm_zero {z y : AK2} (hy : y ≠ 0) (hz : z = y - 1)
    (hzw : spectralNorm K2 AK2 z < 1) :
    ¬ HasFormalSub (K := K2) Fm invFm (-y - 1) z 0 := by
  rintro ⟨negW, _, hnegW, hF⟩
  have h1z : 1 + z = y := by rw [hz]; ring
  have hnw_eq : negW = -z / y := by
    have := hasSeriesEval_unique hnegW (hasSeriesEval_invFm hzw)
    rwa [h1z] at this
  have hsum : ∀ᶠ N : ℕ in atTop,
      (∑ d ∈ Finset.range N ×ˢ Finset.range N,
        algebraMap K2 AK2 (algebraMap ℚ_[2] K2
          ((MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![d.1, d.2]) Fm : ℤ_[2]) : ℚ_[2])) *
            (-y - 1) ^ d.1 * negW ^ d.2) = -2 := by
    refine (eventually_ge_atTop 2).mono fun N hN => ?_
    have hsub : Finset.range 2 ×ˢ Finset.range 2 ⊆ Finset.range N ×ˢ Finset.range N :=
      Finset.product_subset_product (Finset.range_mono hN) (Finset.range_mono hN)
    rw [← Finset.sum_subset hsub]
    · have hcoeff : ∀ a b : ℕ,
          MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) Fm =
            (if a = 1 ∧ b = 0 then 1 else 0) + (if a = 0 ∧ b = 1 then 1 else 0) +
            (if a = 1 ∧ b = 1 then 1 else 0) := fun a b => by
        simp only [Fm, map_add, MvPowerSeries.coeff_X,
          show (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[2]) * MvPowerSeries.X 1 =
            MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
              rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul],
          MvPowerSeries.coeff_monomial]
        congr 1; congr 1
        · by_cases h : a = 1 ∧ b = 0
          · rw [if_pos h, if_pos]; ext i; fin_cases i <;> simp [h.1, h.2]
          · rw [if_neg h, if_neg]; intro he; apply h
            have h0 := Finsupp.ext_iff.1 he 0; have h1 := Finsupp.ext_iff.1 he 1
            simp at h0 h1; exact ⟨h0, h1⟩
        · by_cases h : a = 0 ∧ b = 1
          · rw [if_pos h, if_pos]; ext i; fin_cases i <;> simp [h.1, h.2]
          · rw [if_neg h, if_neg]; intro he; apply h
            have h0 := Finsupp.ext_iff.1 he 0; have h1 := Finsupp.ext_iff.1 he 1
            simp at h0 h1; exact ⟨h0, h1⟩
        · by_cases h : a = 1 ∧ b = 1
          · rw [if_pos h, if_pos]; ext i; fin_cases i <;> simp [h.1, h.2]
          · rw [if_neg h, if_neg]; intro he; apply h
            have h0 := Finsupp.ext_iff.1 he 0; have h1 := Finsupp.ext_iff.1 he 1
            simp at h0 h1; exact ⟨h0, h1⟩
      simp only [Finset.sum_product, Finset.sum_range_succ, Finset.sum_range_zero, hcoeff]
      simp only [zero_add, add_zero, if_true, if_false, and_self, and_false, false_and,
        Nat.one_ne_zero, Nat.zero_ne_one, pow_zero, pow_one]
      push_cast
      rw [hnw_eq, hz]; field_simp [hy]; ring
    · rintro ⟨a, b⟩ _ hab
      simp only [Finset.mem_product, Finset.mem_range] at hab
      have hc : MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) Fm = 0 := by
        simp only [Fm, map_add, MvPowerSeries.coeff_X,
          show (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) ℤ_[2]) * MvPowerSeries.X 1 =
            MvPowerSeries.monomial (Finsupp.single 0 1 + Finsupp.single 1 1) 1 by
              rw [MvPowerSeries.X, MvPowerSeries.X, MvPowerSeries.monomial_mul_monomial, one_mul],
          MvPowerSeries.coeff_monomial]
        rw [if_neg, if_neg, if_neg, add_zero, add_zero]
        · intro he
          have h0 := Finsupp.ext_iff.1 he 0; have h1 := Finsupp.ext_iff.1 he 1
          simp at h0 h1; omega
        · intro he
          have h0 := Finsupp.ext_iff.1 he 0; have h1 := Finsupp.ext_iff.1 he 1
          simp at h0 h1; omega
        · intro he
          have h0 := Finsupp.ext_iff.1 he 0; have h1 := Finsupp.ext_iff.1 he 1
          simp at h0 h1; omega
      simp [hc]
  have h2eq : (-2 : AK2) = 0 := ak2_eq_of_tendsto_const
    (hF.congr' (hsum.mono fun N hN => by rw [hN]))
  have hchar : (2 : AK2) ≠ 0 := by
    intro h20
    have := congrArg (spectralNorm K2 AK2) h20
    rw [ak2_snorm_zero,
      show (2 : AK2) = algebraMap K2 AK2 (algebraMap ℚ_[2] K2 2) by rw [map_ofNat, map_ofNat],
      spectralNorm_extends, k2_norm_algebraMap, q2_norm_two] at this
    norm_num at this
  exact hchar (neg_eq_zero.1 h2eq)

/-! ### Section 5: Quadratic independence in `K2` and construction of `g ∈ G_{K2}^ab` -/

private lemma k2_finset_sum_coeff {ι : Type*} (S : Finset ι) (f : ι → K2) (i : ℤ) :
    (∑ j ∈ S, f j).coeff i = ∑ j ∈ S, (f j).coeff i := by
  classical
  induction S using Finset.induction_on with
  | empty => rfl
  | @insert j T hj iht => rw [Finset.sum_insert hj, Finset.sum_insert hj, k2_add_coeff, iht]

private lemma k2_norm_add_le (x y : K2) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ := k2Norm_add_le x y

private def aSeq (n : ℕ) : K2 := 1 + xSeq (n + 1)

private lemma prod_aSeq_expand (S : Finset ℕ) :
    ∃ r : K2, ‖r‖ ≤ 1 ∧
      ∏ j ∈ S, aSeq j = 1 + (∑ j ∈ S, xSeq (j + 1)) + algebraMap ℚ_[2] K2 4 * r := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp⟩
  | @insert m S hm ih =>
    obtain ⟨r, hr, hprod⟩ := ih
    let sSum : K2 := ∑ j ∈ S, xSeq (j + 1)
    let t1 : K2 := k2Monomial ((m + 1 : ℕ) : ℤ) (2⁻¹ : ℚ_[2])
    have hx_eq : xSeq (m + 1) = algebraMap ℚ_[2] K2 4 * t1 := K2.ext fun i => by
      change (if i = ((m + 1 : ℕ) : ℤ) then (2 : ℚ_[2]) else 0) =
        ∑' j : ℤ, (if j = 0 then (4 : ℚ_[2]) else 0) *
          (if i - j = ((m + 1 : ℕ) : ℤ) then (2⁻¹ : ℚ_[2]) else 0)
      rw [tsum_eq_single 0]
      · dsimp; split_ifs with h1 h2 h2
        · norm_num
        · omega
        · omega
        · norm_num
      · intro j hj; simp [hj]
    have ht1_norm : ‖t1‖ = 2 := by
      apply le_antisymm
      · refine (k2Norm_le_iff (by norm_num)).2 fun i => ?_
        dsimp [t1, k2Monomial]; split_ifs
        · rw [norm_inv, q2_norm_two]; norm_num
        · norm_num
      · have h := norm_coeff_le t1 ((m + 1 : ℕ) : ℤ)
        have hc : t1.coeff ((m + 1 : ℕ) : ℤ) = (2⁻¹ : ℚ_[2]) := if_pos rfl
        rw [hc, norm_inv, q2_norm_two, inv_inv] at h; exact h
    have hs_norm : ‖sSum‖ ≤ (2 : ℝ)⁻¹ :=
      (k2Norm_le_iff (by norm_num : (0 : ℝ) ≤ 2⁻¹)).2 fun i => by
        rw [k2_finset_sum_coeff]
        exact q2_norm_finset_sum_le S _ (by norm_num) fun j _ =>
          (norm_coeff_le _ i).trans (xSeq_norm (j + 1)).le
    let r' : K2 := r + t1 * sSum + xSeq (m + 1) * r
    refine ⟨r', ?_, ?_⟩
    · refine (k2_norm_add_le _ _).trans (max_le ((k2_norm_add_le _ _).trans (max_le hr ?_)) ?_)
      · rw [norm_mul, ht1_norm]; nlinarith [norm_nonneg sSum]
      · rw [norm_mul, xSeq_norm]; nlinarith [norm_nonneg r]
    · rw [Finset.prod_insert hm, Finset.sum_insert hm, hprod]
      dsimp [aSeq, r', sSum]
      have h4 : algebraMap ℚ_[2] K2 4 = 4 := map_ofNat _ 4
      rw [h4] at hx_eq ⊢
      linear_combination sSum * hx_eq

private lemma not_isSquare_prod_aSeq {S : Finset ℕ} (hS : S.Nonempty) :
    ¬ ∃ u : K2, u ^ 2 = ∏ j ∈ S, aSeq j := by
  rintro ⟨u, hu⟩
  obtain ⟨r, hr, hexp⟩ := prod_aSeq_expand S
  have hsum_le : ‖∑ j ∈ S, xSeq (j + 1)‖ ≤ (2 : ℝ)⁻¹ :=
    (k2Norm_le_iff (by norm_num : (0 : ℝ) ≤ 2⁻¹)).2 fun i => by
      rw [k2_finset_sum_coeff]
      refine q2_norm_finset_sum_le S _ (by norm_num) fun j _ => ?_
      exact (norm_coeff_le _ i).trans (xSeq_norm (j + 1)).le
  have h4r : ‖algebraMap ℚ_[2] K2 4 * r‖ ≤ (4 : ℝ)⁻¹ := by
    rw [norm_mul, k2_norm_algebraMap, q2_norm_four]; nlinarith [norm_nonneg r]
  have hp_sub : ‖(∏ j ∈ S, aSeq j) - 1‖ ≤ (2 : ℝ)⁻¹ := by
    rw [show (∏ j ∈ S, aSeq j) - 1 = (∑ j ∈ S, xSeq (j + 1)) + algebraMap ℚ_[2] K2 4 * r by
      linear_combination hexp]
    exact (k2_norm_add_le _ _).trans (max_le hsum_le (by linarith))
  have hu_le : ‖u‖ ≤ 1 := by
    have hu2 : ‖u‖ ^ 2 ≤ 1 := by
      rw [← norm_pow, hu, show ∏ j ∈ S, aSeq j = 1 + ((∏ j ∈ S, aSeq j) - 1) by ring]
      exact (k2_norm_add_le _ _).trans (max_le (by exact k2Norm_one.le) (by linarith))
    nlinarith [norm_nonneg u]
  have hw_le : ‖u - 1‖ ≤ (2 : ℝ)⁻¹ := by
    by_cases hw0 : u - 1 = 0
    · simp [hw0]
    · obtain ⟨m, _, hm, _, _⟩ := k2_attains_norm hw0
      have hw1 : ‖u - 1‖ ≤ 1 := (k2_norm_add_le u (-1)).trans
        (max_le hu_le (by rw [norm_neg]; exact k2Norm_one.le))
      have hw2 : ‖u - 1‖ ^ 2 ≤ (2 : ℝ)⁻¹ := by
        rw [← norm_pow, show (u - 1) ^ 2 = (u ^ 2 - 1) + -(algebraMap ℚ_[2] K2 2 * (u - 1)) by
          have : algebraMap ℚ_[2] K2 2 = 2 := map_ofNat _ 2
          rw [this]; ring]
        refine (k2_norm_add_le _ _).trans (max_le (by rwa [hu]) ?_)
        rw [norm_neg, norm_mul, k2_norm_algebraMap, q2_norm_two]; linarith
      have hm2 : (2 : ℝ) ^ (2 * m) ≤ (2 : ℝ) ^ (-1 : ℤ) := by
        have hsq : ((2 : ℝ) ^ m) ^ 2 = (2 : ℝ) ^ (2 * m) := by
          rw [← zpow_natCast, ← zpow_mul]; ring_nf
        have hm' : ‖u - 1‖ = (2 : ℝ) ^ m := hm
        calc (2 : ℝ) ^ (2 * m) = ‖u - 1‖ ^ 2 := by rw [← hsq, hm']
          _ ≤ (2 : ℝ)⁻¹ := hw2
          _ = (2 : ℝ) ^ (-1 : ℤ) := by norm_num
      have hmi : 2 * m ≤ -1 := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hm2
      have hm1 : m ≤ -1 := by omega
      calc ‖u - 1‖ = (2 : ℝ) ^ m := hm
        _ ≤ (2 : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm1
        _ = (2 : ℝ)⁻¹ := by norm_num
  have hu2_sub : ‖u ^ 2 - 1‖ ≤ (4 : ℝ)⁻¹ := by
    set w : K2 := u - 1
    have heq : u ^ 2 - 1 = w ^ 2 + algebraMap ℚ_[2] K2 2 * w := by
      have : algebraMap ℚ_[2] K2 2 = 2 := map_ofNat _ 2
      rw [this]; dsimp [w]; ring
    rw [heq]
    refine (k2_norm_add_le _ _).trans (max_le ?_ ?_)
    · rw [norm_pow]; nlinarith [norm_nonneg w]
    · rw [norm_mul, k2_norm_algebraMap, q2_norm_two]; linarith
  have hsum_quarter : ‖∑ j ∈ S, xSeq (j + 1)‖ ≤ (4 : ℝ)⁻¹ := by
    rw [show ∑ j ∈ S, xSeq (j + 1) = (u ^ 2 - 1) + -(algebraMap ℚ_[2] K2 4 * r) by
      rw [hu]; linear_combination -hexp]
    exact (k2_norm_add_le _ _).trans (max_le hu2_sub (by rwa [norm_neg]))
  obtain ⟨j₀, hj₀⟩ := hS
  have hcj : (∑ j ∈ S, xSeq (j + 1)).coeff ((j₀ + 1 : ℕ) : ℤ) = 2 := by
    rw [k2_finset_sum_coeff, Finset.sum_eq_single j₀]
    · simp [xSeq, k2Monomial]
    · intro j _ hne; exact if_neg (by omega)
    · intro h; exact (h hj₀).elim
  have hle : (2 : ℝ)⁻¹ ≤ (4 : ℝ)⁻¹ := by
    rw [← q2_norm_two, ← hcj]
    exact (norm_coeff_le _ _).trans hsum_quarter
  norm_num at hle

private lemma aSeq_ne_zero (n : ℕ) : aSeq n ≠ 0 := fun h => by
  have : ‖xSeq (n + 1)‖ = 1 := by
    rw [show xSeq (n + 1) = aSeq n - 1 by dsimp [aSeq]; ring, h, zero_sub, norm_neg]
    exact k2Norm_one
  rw [xSeq_norm] at this; norm_num at this

private lemma exists_sq_root_aSeq (n : ℕ) : ∃ y : AK2, y ^ 2 = algebraMap K2 AK2 (aSeq n) := by
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 -
    Polynomial.C (algebraMap K2 AK2 (aSeq n))) (by
      rw [Polynomial.degree_X_pow_sub_C (by norm_num)]; norm_num)
  refine ⟨y, ?_⟩
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hy
  exact hy

private def ySeq (n : ℕ) : AK2 := Classical.choose (exists_sq_root_aSeq n)

private lemma ySeq_sq (n : ℕ) : ySeq n ^ 2 = algebraMap K2 AK2 (aSeq n) :=
  Classical.choose_spec (exists_sq_root_aSeq n)

private lemma ySeq_ne_zero (n : ℕ) : ySeq n ≠ 0 := fun h => by
  have := ySeq_sq n; rw [h, zero_pow (by norm_num), eq_comm, map_eq_zero] at this
  exact aSeq_ne_zero n this

private lemma charZero_K2 : CharZero K2 :=
  ⟨fun a b h => by
    have := congrArg (fun w : K2 => w.coeff 0) h
    have hc : ∀ n : ℕ, (n : K2).coeff 0 = (n : ℚ_[2]) := fun n => by
      induction n with
      | zero => simp [k2_zero_coeff]
      | succ n ih => simp [k2_add_coeff, k2_one_coeff, ih]
    rw [hc, hc] at this
    exact Nat.cast_injective this⟩

private def tower : ℕ → IntermediateField K2 AK2
  | 0 => ⊥
  | m + 1 => IntermediateField.adjoin K2 ((tower m : Set AK2) ∪ {ySeq m})

private lemma tower_mono_step (m : ℕ) : tower m ≤ tower (m + 1) := fun _ hx =>
  IntermediateField.subset_adjoin K2 _ (mem_union_left _ hx)

private lemma tower_mono {a b : ℕ} (h : a ≤ b) : tower a ≤ tower b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact (ih (Nat.le_add_right a d)).trans (tower_mono_step (a + d))

private lemma ySeq_mem_tower (m : ℕ) : ySeq m ∈ tower (m + 1) :=
  IntermediateField.subset_adjoin K2 _ (mem_union_right _ (mem_singleton _))

private lemma tower_succ_decomp (m : ℕ) {w : AK2} (hw : w ∈ tower (m + 1)) :
    ∃ p ∈ tower m, ∃ q ∈ tower m, w = p + q * ySeq m := by
  let S : Subfield AK2 :=
    { carrier := {w : AK2 | ∃ p ∈ tower m, ∃ q ∈ tower m, w = p + q * ySeq m}
      zero_mem' := ⟨0, (tower m).zero_mem, 0, (tower m).zero_mem, by simp⟩
      one_mem' := ⟨1, (tower m).one_mem, 0, (tower m).zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
        exact ⟨p₁ + p₂, (tower m).add_mem hp₁ hp₂, q₁ + q₂, (tower m).add_mem hq₁ hq₂, by ring⟩
      neg_mem' := by
        rintro _ ⟨p, hp, q, hq, rfl⟩
        exact ⟨-p, (tower m).neg_mem hp, -q, (tower m).neg_mem hq, by ring⟩
      mul_mem' := by
        rintro _ _ ⟨p₁, hp₁, q₁, hq₁, rfl⟩ ⟨p₂, hp₂, q₂, hq₂, rfl⟩
        refine ⟨p₁ * p₂ + q₁ * q₂ * algebraMap K2 AK2 (aSeq m),
          (tower m).add_mem ((tower m).mul_mem hp₁ hp₂)
            ((tower m).mul_mem ((tower m).mul_mem hq₁ hq₂) ((tower m).algebraMap_mem _)),
          p₁ * q₂ + q₁ * p₂,
          (tower m).add_mem ((tower m).mul_mem hp₁ hq₂) ((tower m).mul_mem hq₁ hp₂), ?_⟩
        linear_combination q₁ * q₂ * ySeq_sq m
      inv_mem' := by
        rintro x ⟨p, hp, q, hq, rfl⟩
        by_cases h0 : p + q * ySeq m = 0
        · rw [h0, inv_zero]; exact ⟨0, (tower m).zero_mem, 0, (tower m).zero_mem, by simp⟩
        · set d : AK2 := p ^ 2 - q ^ 2 * algebraMap K2 AK2 (aSeq m)
          have hd_mem : d ∈ tower m := (tower m).sub_mem (pow_mem hp 2)
            ((tower m).mul_mem (pow_mem hq 2) ((tower m).algebraMap_mem _))
          have hfac : (p + q * ySeq m) * (p - q * ySeq m) = d := by
            dsimp [d]; linear_combination -(q ^ 2) * ySeq_sq m
          by_cases hconj : p - q * ySeq m = 0
          · have h2p : p = q * ySeq m := sub_eq_zero.1 hconj
            have hpq : p + q * ySeq m = 2 * q * ySeq m := by rw [h2p]; ring
            have hq0 : q ≠ 0 := fun h => h0 (by rw [hpq, h]; ring)
            have ha_mem : (algebraMap K2 AK2 (aSeq m))⁻¹ ∈ tower m :=
              (tower m).inv_mem ((tower m).algebraMap_mem _)
            refine ⟨0, (tower m).zero_mem,
              (2 * q * algebraMap K2 AK2 (aSeq m))⁻¹,
              (tower m).inv_mem ((tower m).mul_mem
                ((tower m).mul_mem (by
                  have h1 := (tower m).add_mem (tower m).one_mem (tower m).one_mem
                  rwa [one_add_one_eq_two] at h1) hq) ((tower
                    m).algebraMap_mem _)), ?_⟩
            have h2ne : (2 : AK2) ≠ 0 := by
              let _ := charZero_K2; let _ := (algebraMap K2 AK2).charZero; exact two_ne_zero
            have hane : algebraMap K2 AK2 (aSeq m) ≠ 0 := by simp [aSeq_ne_zero m]
            rw [hpq, zero_add]
            apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero h2ne hq0) (ySeq_ne_zero m))
            rw [mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero h2ne hq0) (ySeq_ne_zero m))]
            symm
            calc 2 * q * ySeq m * ((2 * q * algebraMap K2 AK2 (aSeq m))⁻¹ * ySeq m)
                = (2 * q * ySeq m ^ 2) * (2 * q * algebraMap K2 AK2 (aSeq m))⁻¹ := by ring
              _ = 1 := by
                  rw [ySeq_sq m]
                  exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero h2ne hq0) hane)
          · have hd0 : d ≠ 0 := hfac ▸ mul_ne_zero h0 hconj
            refine ⟨p * d⁻¹, (tower m).mul_mem hp ((tower m).inv_mem hd_mem),
              -(q * d⁻¹), (tower m).neg_mem ((tower m).mul_mem hq ((tower m).inv_mem hd_mem)), ?_⟩
            apply mul_left_cancel₀ h0
            rw [mul_inv_cancel₀ h0]
            symm
            calc (p + q * ySeq m) * (p * d⁻¹ + -(q * d⁻¹) * ySeq m)
                = ((p + q * ySeq m) * (p - q * ySeq m)) * d⁻¹ := by ring
              _ = 1 := by rw [hfac, mul_inv_cancel₀ hd0] }
  let F : IntermediateField K2 AK2 :=
    { S with algebraMap_mem' := fun c =>
        ⟨algebraMap K2 AK2 c, (tower m).algebraMap_mem c, 0, (tower m).zero_mem, by simp⟩ }
  have hle : tower (m + 1) ≤ F := IntermediateField.adjoin_le_iff.2 (by
    rintro x (hx | rfl)
    · exact ⟨x, hx, 0, (tower m).zero_mem, by simp⟩
    · exact ⟨0, (tower m).zero_mem, 1, (tower m).one_mem, by simp⟩)
  exact hle hw

private lemma not_isSquare_tower (m : ℕ) : ∀ {S : Finset ℕ}, S.Nonempty → (∀ j ∈ S, m ≤ j) →
    ¬ ∃ u ∈ tower m, u ^ 2 = ∏ j ∈ S, algebraMap K2 AK2 (aSeq j) := by
  induction m with
  | zero =>
    intro S hS _
    rintro ⟨u, hu, hsq⟩
    obtain ⟨c, rfl⟩ := IntermediateField.mem_bot.1 hu
    apply not_isSquare_prod_aSeq hS
    refine ⟨c, (algebraMap K2 AK2).injective ?_⟩
    rw [map_pow, map_prod]; exact hsq
  | succ m ih_tw =>
    intro S hS hm
    rintro ⟨u, hu, hsq⟩
    obtain ⟨p, hp, q, hq, rfl⟩ := tower_succ_decomp m hu
    have hy_not : ySeq m ∉ tower m := fun hym =>
      ih_tw (Finset.singleton_nonempty m) (by simp)
        ⟨ySeq m, hym, by simp [ySeq_sq]⟩
    have h2ne : (2 : AK2) ≠ 0 := by
      let _ := charZero_K2; let _ := (algebraMap K2 AK2).charZero; exact two_ne_zero
    set B : AK2 := ∏ j ∈ S, algebraMap K2 AK2 (aSeq j)
    have hB_mem : B ∈ tower m := Subfield.prod_mem (tower m).toSubfield fun j _ =>
      (tower m).algebraMap_mem _
    have hexp : (2 * p * q) * ySeq m = B - p ^ 2 - q ^ 2 * algebraMap K2 AK2 (aSeq m) := by
      linear_combination hsq - q ^ 2 * ySeq_sq m
    have hpq0 : p = 0 ∨ q = 0 := by
      by_contra h
      push Not at h
      have hc_ne : 2 * p * q ≠ 0 := mul_ne_zero (mul_ne_zero h2ne h.1) h.2
      have hrhs_mem : B - p ^ 2 - q ^ 2 * algebraMap K2 AK2 (aSeq m) ∈ tower m :=
        (tower m).sub_mem ((tower m).sub_mem hB_mem (pow_mem hp 2))
          ((tower m).mul_mem (pow_mem hq 2) ((tower m).algebraMap_mem _))
      have h2m : (2 : AK2) ∈ tower m :=
        one_add_one_eq_two (R := AK2) ▸ (tower m).add_mem (tower m).one_mem (tower m).one_mem
      have hc_mem : 2 * p * q ∈ tower m := (tower m).mul_mem ((tower m).mul_mem h2m hp) hq
      have : ySeq m = (2 * p * q)⁻¹ * (B - p ^ 2 - q ^ 2 * algebraMap K2 AK2 (aSeq m)) := by
        rw [← hexp, inv_mul_cancel_left₀ hc_ne]
      exact hy_not (this ▸ (tower m).mul_mem ((tower m).inv_mem hc_mem) hrhs_mem)
    rcases hpq0 with rfl | rfl
    · have hm_not : m ∉ S := fun hms => by have := hm m hms; omega
      apply ih_tw (Finset.insert_nonempty m S)
        (fun j hj => by
          rcases Finset.mem_insert.1 hj with rfl | hjs
          · exact le_rfl
          · exact (Nat.le_succ m).trans (hm j hjs))
      refine ⟨q * algebraMap K2 AK2 (aSeq m),
        (tower m).mul_mem hq ((tower m).algebraMap_mem _), ?_⟩
      rw [Finset.prod_insert hm_not]
      change (q * algebraMap K2 AK2 (aSeq m)) ^ 2 = algebraMap K2 AK2 (aSeq m) * B
      have hq2 : q ^ 2 * algebraMap K2 AK2 (aSeq m) = B := by
        simpa [ySeq_sq, mul_pow] using hsq
      linear_combination algebraMap K2 AK2 (aSeq m) * hq2
    · exact ih_tw hS (fun j hj => (Nat.le_succ m).trans (hm j hj))
        ⟨p, hp, by simpa using hsq⟩

private lemma ySeq_not_mem_tower (m : ℕ) : ySeq m ∉ tower m := fun h =>
  not_isSquare_tower m (Finset.singleton_nonempty m) (by simp) ⟨ySeq m, h, by simp [ySeq_sq]⟩

private lemma tower_decomp_unique (m : ℕ) {p₁ q₁ p₂ q₂ : AK2}
    (hp₁ : p₁ ∈ tower m) (hq₁ : q₁ ∈ tower m) (hp₂ : p₂ ∈ tower m) (hq₂ : q₂ ∈ tower m)
    (heq : p₁ + q₁ * ySeq m = p₂ + q₂ * ySeq m) : p₁ = p₂ ∧ q₁ = q₂ := by
  have hq : q₁ = q₂ := by
    by_contra hne
    have hsub : q₁ - q₂ ≠ 0 := sub_ne_zero.2 hne
    have hy : ySeq m = (q₁ - q₂)⁻¹ * (p₂ - p₁) := by
      apply mul_left_cancel₀ hsub
      rw [mul_inv_cancel_left₀ hsub]; linear_combination heq
    exact ySeq_not_mem_tower m (hy ▸ (tower m).mul_mem
      ((tower m).inv_mem ((tower m).sub_mem hq₁ hq₂)) ((tower m).sub_mem hp₂ hp₁))
  exact ⟨by subst hq; linear_combination heq, hq⟩

private lemma extend_step (m : ℕ) (σ : tower m →ₐ[K2] AK2)
    (hclosed : ∀ x : tower m, σ x ∈ tower m) :
    ∃ σ' : tower (m + 1) →ₐ[K2] AK2,
      (∀ x : tower (m + 1), σ' x ∈ tower (m + 1)) ∧
      (∀ (x : AK2) (hx : x ∈ tower m), σ' ⟨x, tower_mono_step m hx⟩ = σ ⟨x, hx⟩) ∧
      σ' ⟨ySeq m, ySeq_mem_tower m⟩ = -ySeq m := by
  let pOf : (x : tower (m + 1)) → AK2 := fun x =>
    Classical.choose (tower_succ_decomp m x.2)
  have hpOf : ∀ x, pOf x ∈ tower m := fun x =>
    (Classical.choose_spec (tower_succ_decomp m x.2)).1
  let qOf : (x : tower (m + 1)) → AK2 := fun x =>
    Classical.choose (Classical.choose_spec (tower_succ_decomp m x.2)).2
  have hqOf : ∀ x, qOf x ∈ tower m := fun x =>
    (Classical.choose_spec (Classical.choose_spec (tower_succ_decomp m x.2)).2).1
  have heqOf : ∀ x : tower (m + 1), (x : AK2) = pOf x + qOf x * ySeq m := fun x =>
    (Classical.choose_spec (Classical.choose_spec (tower_succ_decomp m x.2)).2).2
  let f : tower (m + 1) → AK2 := fun x =>
    σ ⟨pOf x, hpOf x⟩ - σ ⟨qOf x, hqOf x⟩ * ySeq m
  have hf_spec : ∀ (x : tower (m + 1)) (p q : AK2) (hp : p ∈ tower m) (hq : q ∈ tower m),
      (x : AK2) = p + q * ySeq m → f x = σ ⟨p, hp⟩ - σ ⟨q, hq⟩ * ySeq m := by
    intro x p q hp hq hx
    obtain ⟨ep, eq⟩ := tower_decomp_unique m (hpOf x) (hqOf x) hp hq ((heqOf x).symm.trans hx)
    dsimp [f]; rw [show (⟨pOf x, hpOf x⟩ : tower m) = ⟨p, hp⟩ from Subtype.ext ep,
      show (⟨qOf x, hqOf x⟩ : tower m) = ⟨q, hq⟩ from Subtype.ext eq]
  let σ' : tower (m + 1) →ₐ[K2] AK2 :=
    { toFun := f
      map_zero' := by
        rw [hf_spec 0 0 0 (tower m).zero_mem (tower m).zero_mem (by simp)]
        simp [show (⟨0, (tower m).zero_mem⟩ : tower m) = 0 from rfl]
      map_one' := by
        rw [hf_spec 1 1 0 (tower m).one_mem (tower m).zero_mem (by simp)]
        simp [show (⟨1, (tower m).one_mem⟩ : tower m) = 1 from rfl,
          show (⟨0, (tower m).zero_mem⟩ : tower m) = 0 from rfl]
      map_add' := fun x y => by
        rw [hf_spec (x + y) (pOf x + pOf y) (qOf x + qOf y)
          ((tower m).add_mem (hpOf x) (hpOf y)) ((tower m).add_mem (hqOf x) (hqOf y))
          (by change (x : AK2) + y = _; rw [heqOf x, heqOf y]; ring)]
        have hp : (⟨pOf x + pOf y, (tower m).add_mem (hpOf x) (hpOf y)⟩ : tower m) =
            ⟨pOf x, hpOf x⟩ + ⟨pOf y, hpOf y⟩ := rfl
        have hq : (⟨qOf x + qOf y, (tower m).add_mem (hqOf x) (hqOf y)⟩ : tower m) =
            ⟨qOf x, hqOf x⟩ + ⟨qOf y, hqOf y⟩ := rfl
        dsimp [f]; rw [hp, hq, map_add, map_add]; ring
      map_mul' := fun x y => by
        let pm := pOf x * pOf y + qOf x * qOf y * algebraMap K2 AK2 (aSeq m)
        let qm := pOf x * qOf y + qOf x * pOf y
        have hpm : pm ∈ tower m := (tower m).add_mem ((tower m).mul_mem (hpOf x) (hpOf y))
          ((tower m).mul_mem ((tower m).mul_mem (hqOf x) (hqOf y)) ((tower m).algebraMap_mem _))
        have hqm : qm ∈ tower m := (tower m).add_mem ((tower m).mul_mem (hpOf x) (hqOf y))
          ((tower m).mul_mem (hqOf x) (hpOf y))
        rw [hf_spec (x * y) pm qm hpm hqm (by
          change (x : AK2) * y = _; rw [heqOf x, heqOf y]; dsimp [pm, qm]
          linear_combination qOf x * qOf y * ySeq_sq m)]
        have hsp : σ ⟨pm, hpm⟩ = σ ⟨pOf x, hpOf x⟩ * σ ⟨pOf y, hpOf y⟩ +
            σ ⟨qOf x, hqOf x⟩ * σ ⟨qOf y, hqOf y⟩ * algebraMap K2 AK2 (aSeq m) := by
          have : (⟨pm, hpm⟩ : tower m) = ⟨pOf x, hpOf x⟩ * ⟨pOf y, hpOf y⟩ +
              ⟨qOf x, hqOf x⟩ * ⟨qOf y, hqOf y⟩ * algebraMap K2 (tower m) (aSeq m) := rfl
          rw [this, map_add, map_mul, map_mul, map_mul, AlgHom.commutes]
        have hsq' : σ ⟨qm, hqm⟩ = σ ⟨pOf x, hpOf x⟩ * σ ⟨qOf y, hqOf y⟩ +
            σ ⟨qOf x, hqOf x⟩ * σ ⟨pOf y, hpOf y⟩ := by
          have : (⟨qm, hqm⟩ : tower m) = ⟨pOf x, hpOf x⟩ * ⟨qOf y, hqOf y⟩ +
              ⟨qOf x, hqOf x⟩ * ⟨pOf y, hpOf y⟩ := rfl
          rw [this, map_add, map_mul, map_mul]
        dsimp [f]; rw [hsp, hsq']
        linear_combination -(σ ⟨qOf x, hqOf x⟩ * σ ⟨qOf y, hqOf y⟩) * ySeq_sq m
      commutes' := fun c => by
        rw [hf_spec (algebraMap K2 _ c) (algebraMap K2 AK2 c) 0
          ((tower m).algebraMap_mem c) (tower m).zero_mem (by simp)]
        have hc : (⟨algebraMap K2 AK2 c, (tower m).algebraMap_mem c⟩ : tower m) =
            algebraMap K2 (tower m) c := rfl
        rw [hc, AlgHom.commutes, show (⟨0, (tower m).zero_mem⟩ : tower m) = 0 from rfl,
          map_zero, zero_mul, sub_zero] }
  refine ⟨σ', fun x => (tower (m + 1)).sub_mem
    (tower_mono_step m (hclosed _))
    ((tower (m + 1)).mul_mem (tower_mono_step m (hclosed _)) (ySeq_mem_tower m)),
    fun x hx => ?_, ?_⟩
  · change f ⟨x, _⟩ = _
    rw [hf_spec _ x 0 hx (tower m).zero_mem (by simp)]
    simp [show (⟨0, (tower m).zero_mem⟩ : tower m) = 0 from rfl]
  · change f ⟨ySeq m, _⟩ = _
    rw [hf_spec _ 0 1 (tower m).zero_mem (tower m).one_mem (by simp)]
    simp [show (⟨0, (tower m).zero_mem⟩ : tower m) = 0 from rfl,
      show (⟨1, (tower m).one_mem⟩ : tower m) = 1 from rfl]

private def sigmaChain : (m : ℕ) →
    {σ : tower m →ₐ[K2] AK2 // ∀ x : tower m, σ x ∈ tower m}
  | 0 => ⟨(tower 0).val, fun x => x.2⟩
  | m + 1 =>
    let prev := sigmaChain m
    let h := extend_step m prev.1 prev.2
    ⟨Classical.choose h, (Classical.choose_spec h).1⟩

private lemma sigmaChain_step (m : ℕ) (x : AK2) (hx : x ∈ tower m) :
    (sigmaChain (m + 1)).1 ⟨x, tower_mono_step m hx⟩ = (sigmaChain m).1 ⟨x, hx⟩ :=
  (Classical.choose_spec (extend_step m (sigmaChain m).1 (sigmaChain m).2)).2.1 x hx

private lemma sigmaChain_compat {a b : ℕ} (hab : a ≤ b) (x : AK2) (hx : x ∈ tower a) :
    (sigmaChain b).1 ⟨x, tower_mono hab hx⟩ = (sigmaChain a).1 ⟨x, hx⟩ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => rfl
  | succ d ih => exact (sigmaChain_step (a +
    d) x (tower_mono (Nat.le_add_right a d) hx)).trans (ih (Nat.le_add_right a d))

private lemma sigmaChain_ySeq (m : ℕ) :
    (sigmaChain (m + 1)).1 ⟨ySeq m, ySeq_mem_tower m⟩ = -ySeq m :=
  (Classical.choose_spec (extend_step m (sigmaChain m).1 (sigmaChain m).2)).2.2

private lemma exists_global_aut : ∃ τ : AK2 ≃ₐ[K2] AK2, ∀ n : ℕ, τ (ySeq n) = -ySeq n := by
  let Tinf : IntermediateField K2 AK2 := ⨆ m : ℕ, tower m
  have hmem_iff : ∀ x : AK2, x ∈ Tinf ↔ ∃ m : ℕ, x ∈ tower m := fun x => by
    refine ⟨fun hx => ?_, fun ⟨m, hm⟩ => (le_iSup tower m) hm⟩
    let U : IntermediateField K2 AK2 :=
      { carrier := {w : AK2 | ∃ m : ℕ, w ∈ tower m}
        zero_mem' := ⟨0, (tower 0).zero_mem⟩
        one_mem' := ⟨0, (tower 0).one_mem⟩
        add_mem' := by rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨max a b,
          (tower _).add_mem (tower_mono (le_max_left a b) ha) (tower_mono (le_max_right a b) hb)⟩
        mul_mem' := by rintro _ _ ⟨a, ha⟩ ⟨b, hb⟩; exact ⟨max a b,
          (tower _).mul_mem (tower_mono (le_max_left a b) ha) (tower_mono (le_max_right a b) hb)⟩
        inv_mem' := by rintro _ ⟨a, ha⟩; exact ⟨a, (tower a).inv_mem ha⟩
        algebraMap_mem' := fun c => ⟨0, (tower 0).algebraMap_mem c⟩ }
    exact (iSup_le (fun m => (fun _ hw => ⟨m, hw⟩ : tower m ≤ U)) : Tinf ≤ U) hx
  let idxOf : (x : Tinf) → ℕ := fun x => Classical.choose ((hmem_iff x.1).1 x.2)
  have hidxOf : ∀ x : Tinf, x.1 ∈ tower (idxOf x) := fun x =>
    Classical.choose_spec ((hmem_iff x.1).1 x.2)
  let φfun : Tinf → AK2 := fun x => (sigmaChain (idxOf x)).1 ⟨x.1, hidxOf x⟩
  have hφ : ∀ (x : Tinf) (m : ℕ) (hm : x.1 ∈ tower m),
      φfun x = (sigmaChain m).1 ⟨x.1, hm⟩ := fun x m hm => by
    dsimp [φfun]
    rw [← sigmaChain_compat (le_max_left (idxOf x) m) x.1 (hidxOf x),
      ← sigmaChain_compat (le_max_right (idxOf x) m) x.1 hm]
  let φ : Tinf →ₐ[K2] AK2 :=
    { toFun := φfun
      map_zero' := by
        rw [hφ 0 0 (tower 0).zero_mem]
        exact map_zero (sigmaChain 0).1
      map_one' := by
        rw [hφ 1 0 (tower 0).one_mem]
        exact map_one (sigmaChain 0).1
      map_add' := fun x y => by
        set m := max (idxOf x) (idxOf y)
        have hx : x.1 ∈ tower m := tower_mono (le_max_left (idxOf x) (idxOf y)) (hidxOf x)
        have hy : y.1 ∈ tower m := tower_mono (le_max_right (idxOf x) (idxOf y)) (hidxOf y)
        have hxy : (x + y).1 ∈ tower m := (tower m).add_mem hx hy
        rw [hφ x m hx, hφ y m hy, hφ (x + y) m hxy]
        exact map_add (sigmaChain m).1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      map_mul' := fun x y => by
        set m := max (idxOf x) (idxOf y)
        have hx : x.1 ∈ tower m := tower_mono (le_max_left (idxOf x) (idxOf y)) (hidxOf x)
        have hy : y.1 ∈ tower m := tower_mono (le_max_right (idxOf x) (idxOf y)) (hidxOf y)
        have hxy : (x * y).1 ∈ tower m := (tower m).mul_mem hx hy
        rw [hφ x m hx, hφ y m hy, hφ (x * y) m hxy]
        exact map_mul (sigmaChain m).1 ⟨x.1, hx⟩ ⟨y.1, hy⟩
      commutes' := fun c => by
        rw [hφ (algebraMap K2 Tinf c) 0 ((tower 0).algebraMap_mem c)]
        exact (sigmaChain 0).1.commutes c }
  -- Extend `φ : Tinf →ₐ[K2] AK2` to `ψ : AK2 →ₐ[K2] AK2` via `IsAlgClosed.lift`
  have heLift : ∃ f : AK2 →+* AK2, ∀ x : Tinf, f x.1 = φ x := by
    have halgT : Algebra.IsAlgebraic Tinf AK2 :=
      Algebra.IsAlgebraic.tower_top (K := K2) (A := AK2) Tinf
    let algM : Algebra Tinf AK2 := φ.toRingHom.toAlgebra
    have htf : @Module.IsTorsionFree Tinf AK2 _ _ algM.toModule :=
      (@Module.isTorsionFree_iff_algebraMap_injective Tinf AK2 _ _ algM).2
        φ.toRingHom.injective
    let h : @AlgHom Tinf AK2 AK2 _ _ _ Tinf.instAlgebraSubtypeMem algM :=
      @IsAlgClosed.lift AK2 _ _ Tinf _ _ AK2 Field.toCommRing _
        Tinf.instAlgebraSubtypeMem algM _ htf halgT
    exact ⟨@AlgHom.toRingHom Tinf AK2 AK2 _ _ _ Tinf.instAlgebraSubtypeMem algM h,
      fun x => @AlgHom.commutes Tinf AK2 AK2 _ _ _ Tinf.instAlgebraSubtypeMem algM h x⟩
  let liftHom : AK2 →+* AK2 := Classical.choose heLift
  have hlift : ∀ x : Tinf, liftHom x.1 = φ x := Classical.choose_spec heLift
  let ψ : AK2 →ₐ[K2] AK2 :=
    { toRingHom := liftHom
      commutes' := fun c => (hlift (algebraMap K2 Tinf c)).trans (φ.commutes c) }
  have hψ_ext : ∀ x : Tinf, ψ x.1 = φ x := hlift
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨ψ.toRingHom.injective, fun y => ?_⟩
    classical
    let p : Polynomial K2 := minpoly K2 y
    have hp0 : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
    let R : Finset AK2 := (p.map (algebraMap K2 AK2)).roots.toFinset
    have hmap : ∀ r ∈ R, ψ r ∈ R := by
      intro r hr
      simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def] at hr ⊢
      have ha := Polynomial.aeval_algHom_apply ψ r p
      rwa [hr, map_zero] at ha
    have hsub : R.image ψ ⊆ R := fun _ hw => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hw; exact hmap r hr
    have heq : R.image ψ = R := Finset.eq_of_subset_of_card_le hsub
      (Finset.card_image_of_injective R ψ.toRingHom.injective).ge
    have hyR : y ∈ R := by
      simp only [R, Multiset.mem_toFinset, Polynomial.mem_roots (Polynomial.map_ne_zero hp0),
        Polynomial.IsRoot, Polynomial.eval_map, ← Polynomial.aeval_def]
      exact minpoly.aeval K2 y
    obtain ⟨x, _, hxy⟩ := Finset.mem_image.1 (heq.symm ▸ hyR)
    exact ⟨x, hxy⟩
  refine ⟨AlgEquiv.ofBijective ψ hψ_bij, fun n => ?_⟩
  have hyn : ySeq n ∈ Tinf := (hmem_iff _).2 ⟨n + 1, ySeq_mem_tower n⟩
  exact (hψ_ext ⟨ySeq n, hyn⟩).trans
    ((hφ ⟨ySeq n, hyn⟩ (n + 1) (ySeq_mem_tower n)).trans (sigmaChain_ySeq n))

private lemma restrict_to_maxAbelian (τ : AK2 ≃ₐ[K2] AK2) :
    ∃ g : maxAbelianExt K2 AK2 ≃ₐ[K2] maxAbelianExt K2 AK2,
      ∀ x : maxAbelianExt K2 AK2, ((g x : maxAbelianExt K2 AK2) : AK2) = τ x.1 := by
  have hmap : ∀ (ρ : AK2 ≃ₐ[K2] AK2) (x : AK2),
      x ∈ maxAbelianExt K2 AK2 → ρ x ∈ maxAbelianExt K2 AK2 := by
    intro ρ
    let pre : IntermediateField K2 AK2 :=
      { carrier := {x : AK2 | ρ x ∈ maxAbelianExt K2 AK2}
        zero_mem' := by simp
        one_mem' := by simp
        add_mem' := fun {a b} ha hb => show ρ (a +
          b) ∈ maxAbelianExt K2 AK2 from (map_add ρ a b).symm ▸ (maxAbelianExt K2 AK2).add_mem ha
            hb
        mul_mem' := fun {a b} ha hb => show ρ (a * b) ∈ maxAbelianExt K2 AK2 from (map_mul ρ a
          b).symm ▸ (maxAbelianExt K2 AK2).mul_mem ha hb
        inv_mem' := fun {a} ha => show ρ a⁻¹ ∈ maxAbelianExt K2 AK2 from (map_inv₀ ρ a).symm ▸
          (maxAbelianExt K2 AK2).inv_mem ha
        algebraMap_mem' :=
          fun c => show ρ (algebraMap K2 AK2 c) ∈ maxAbelianExt K2 AK2 from (ρ.commutes c).symm ▸
            (maxAbelianExt K2 AK2).algebraMap_mem c }
    change maxAbelianExt K2 AK2 ≤ pre
    unfold maxAbelianExt
    refine iSup_le fun M => iSup_le fun hfd => iSup_le fun hgal => iSup_le fun hcomm => ?_
    intro x hx
    have hle : M ≤ maxAbelianExt K2 AK2 := by
      unfold maxAbelianExt
      exact le_iSup_of_le M (le_iSup_of_le hfd (le_iSup_of_le hgal
        (le_iSup (fun _ : ∀ σ τ : M ≃ₐ[K2] M, σ * τ = τ * σ => M) hcomm)))
    apply hle
    have hnorm : Normal K2 M := hgal.to_normal
    let mx : M := ⟨x, hx⟩
    have hsp := hnorm.splits mx
    have hmin_eq : minpoly K2 x = minpoly K2 mx := minpoly.algebraMap_eq M.val.injective mx
    have haev : Polynomial.aeval (ρ x) (minpoly K2 mx) = 0 := by
      rw [← hmin_eq]
      simpa [minpoly.aeval K2 x] using Polynomial.aeval_algHom_apply ρ.toAlgHom x (minpoly K2 x)
    obtain ⟨s, hs⟩ := Polynomial.splits_iff_exists_multiset.1 hsp
    have heval := congrArg (Polynomial.eval (ρ x) ∘ Polynomial.map M.val.toRingHom) hs
    simp only [Function.comp_apply, Polynomial.map_map,
      show M.val.toRingHom.comp (algebraMap K2 M) = algebraMap K2 AK2 from rfl,
      Polynomial.eval_map, ← Polynomial.aeval_def, haev,
      Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_multiset_prod] at heval
    have hlc : M.val ((minpoly K2 mx).map (algebraMap K2 M)).leadingCoeff ≠ 0 := by
      rw [map_ne_zero, Polynomial.leadingCoeff_ne_zero, Polynomial.map_ne_zero_iff
        (algebraMap K2 M).injective]
      exact minpoly.ne_zero (hnorm.isIntegral mx)
    have hprod0 := Multiset.prod_eq_zero_iff.1 ((mul_eq_zero.1 heval.symm).resolve_left hlc)
    obtain ⟨r, _, hr0⟩ := Multiset.mem_map.1 hprod0
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hr0
    exact hr0 ▸ r.2
  refine ⟨{
    toFun := fun x => ⟨τ x.1, hmap τ x.1 x.2⟩
    invFun := fun x => ⟨τ.symm x.1, hmap τ.symm x.1 x.2⟩
    left_inv := fun x => Subtype.ext (τ.symm_apply_apply x.1)
    right_inv := fun x => Subtype.ext (τ.apply_symm_apply x.1)
    map_mul' := fun x y => Subtype.ext (map_mul τ x.1 y.1)
    map_add' := fun x y => Subtype.ext (map_add τ x.1 y.1)
    commutes' := fun c => Subtype.ext (τ.commutes c) }, fun _ => rfl⟩

private lemma ySeq_mem_maxAbelian (n : ℕ) : ySeq n ∈ maxAbelianExt K2 AK2 := by
  let M : IntermediateField K2 AK2 := IntermediateField.adjoin K2 {ySeq n}
  have hint : IsIntegral K2 (ySeq n) :=
    ⟨Polynomial.X ^ 2 - Polynomial.C (aSeq n), Polynomial.monic_X_pow_sub_C _ (by norm_num),
      by rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C,
        ySeq_sq, sub_self]⟩
  have hfd : FiniteDimensional K2 M := IntermediateField.adjoin.finiteDimensional hint
  have haev0 : Polynomial.aeval (ySeq n) (Polynomial.X ^ 2 - Polynomial.C (aSeq n)) = 0 := by
    rw [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, ySeq_sq, sub_self]
  have hpne : (Polynomial.X ^ 2 - Polynomial.C (aSeq n) : Polynomial K2) ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (aSeq n) (by exact two_ne_zero)).ne_zero
  have hdeg : (minpoly K2 (ySeq n)).natDegree ≤ 2 :=
    (Polynomial.natDegree_le_of_dvd (minpoly.dvd K2 (ySeq n) haev0) hpne).trans
      (by rw [Polynomial.natDegree_X_pow_sub_C])
  have hfr : Module.finrank K2 M ≤ 2 := by
    rwa [IntermediateField.adjoin.finrank hint]
  have hgal : IsGalois K2 M := by
    let _ := charZero_K2
    let ym : M := ⟨ySeq n, IntermediateField.mem_adjoin_simple_self K2 (ySeq n)⟩
    have hym2 : ym ^ 2 = algebraMap K2 M (aSeq n) := Subtype.ext (ySeq_sq n)
    have hdecomp : ∀ w : M, ∃ a b : K2, w = algebraMap K2 M a + algebraMap K2 M b * ym := by
      have hsub : M ≤
          { carrier := {z : AK2 | ∃ a b : K2,
              z = algebraMap K2 AK2 a + algebraMap K2 AK2 b * ySeq n}
            zero_mem' := ⟨0, 0, by simp⟩
            one_mem' := ⟨1, 0, by simp⟩
            add_mem' := by
              rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
              exact ⟨a₁ + a₂, b₁ + b₂, by simp only [map_add]; ring⟩
            mul_mem' := by
              rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
              refine ⟨a₁ * a₂ + b₁ * b₂ * aSeq n, a₁ * b₂ + b₁ * a₂, ?_⟩
              simp only [map_add, map_mul]
              linear_combination algebraMap K2 AK2 b₁ * algebraMap K2 AK2 b₂ * ySeq_sq n
            inv_mem' := by
              rintro _ ⟨a, b, rfl⟩
              by_cases hb : b = 0
              · refine ⟨a⁻¹, 0, ?_⟩
                simp only [hb, map_zero, zero_mul, add_zero, map_inv₀]
              · have hd : a ^ 2 - b ^ 2 * aSeq n ≠ 0 := fun h0 =>
                  not_isSquare_prod_aSeq (Finset.singleton_nonempty n)
                    ⟨a * b⁻¹, by
                      rw [Finset.prod_singleton, mul_pow]
                      have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
                      field_simp [hb2]; linear_combination h0⟩
                refine ⟨a * (a ^ 2 - b ^ 2 * aSeq n)⁻¹, -(b * (a ^ 2 - b ^ 2 * aSeq n)⁻¹), ?_⟩
                have hdA : algebraMap K2 AK2 (a ^ 2 - b ^ 2 * aSeq n) ≠ 0 :=
                  fun h => hd ((algebraMap K2 AK2).injective (h.trans (map_zero _).symm))
                have hfac : (algebraMap K2 AK2 a + algebraMap K2 AK2 b * ySeq n) *
                    (algebraMap K2 AK2 a - algebraMap K2 AK2 b * ySeq n) =
                    algebraMap K2 AK2 (a ^ 2 - b ^ 2 * aSeq n) := by
                  simp only [map_sub, map_mul, map_pow]
                  linear_combination -(algebraMap K2 AK2 b ^ 2) * ySeq_sq n
                refine inv_eq_of_mul_eq_one_right (G := AK2) ?_
                simp only [map_mul, map_neg, map_inv₀]
                calc (algebraMap K2 AK2 a + algebraMap K2 AK2 b * ySeq n) *
                      (algebraMap K2 AK2 a * (algebraMap K2 AK2 (a ^ 2 - b ^ 2 * aSeq n))⁻¹ +
                        -(algebraMap K2 AK2 b * (algebraMap K2 AK2 (a ^ 2 - b ^ 2 * aSeq n))⁻¹) *
                          ySeq n)
                    = ((algebraMap K2 AK2 a + algebraMap K2 AK2 b * ySeq n) *
                        (algebraMap K2 AK2 a - algebraMap K2 AK2 b * ySeq n)) *
                        (algebraMap K2 AK2 (a ^ 2 - b ^ 2 * aSeq n))⁻¹ := by ring
                  _ = 1 := by rw [hfac, mul_inv_cancel₀ hdA]
            algebraMap_mem' := fun c => ⟨c, 0, by simp⟩ } :=
        IntermediateField.adjoin_le_iff.2 (by rintro _ rfl; exact ⟨0, 1, by simp⟩)
      intro w
      obtain ⟨a, b, hab⟩ := hsub w.2
      exact ⟨a, b, Subtype.ext hab⟩
    have hnorm : Normal K2 M := Normal.mk (fun w => by
      obtain ⟨a, b, rfl⟩ := hdecomp w
      let q : Polynomial K2 := Polynomial.X ^ 2 - Polynomial.C (2 * a) * Polynomial.X +
        Polynomial.C (a ^ 2 - b ^ 2 * aSeq n)
      let w1 : M := algebraMap K2 M a + algebraMap K2 M b * ym
      let w2 : M := algebraMap K2 M a - algebraMap K2 M b * ym
      have hqmap : q.map (algebraMap K2 M) =
          (Polynomial.X - Polynomial.C w1) * (Polynomial.X - Polynomial.C w2) := by
        dsimp only [q, w1, w2]
        simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
          Polynomial.map_X, Polynomial.map_C, Polynomial.map_ofNat, map_ofNat, map_mul, map_sub,
          map_pow, ← hym2, map_add]
        ring
      have hqne : q.map (algebraMap K2 M) ≠ 0 := by
        rw [hqmap]
        exact mul_ne_zero (Polynomial.X_sub_C_ne_zero w1) (Polynomial.X_sub_C_ne_zero w2)
      have hqsp : (q.map (algebraMap K2 M)).Splits := by
        rw [hqmap]; exact (Polynomial.Splits.X_sub_C w1).mul (Polynomial.Splits.X_sub_C w2)
      have hdvd : (minpoly K2 w1).map (algebraMap K2 M) ∣ q.map (algebraMap K2 M) :=
        Polynomial.map_dvd (algebraMap K2 M) (minpoly.dvd K2 w1 (by
          rw [Polynomial.aeval_def, ← Polynomial.eval_map, hqmap]
          simp [w1]))
      exact hqsp.of_dvd hqne hdvd)
    exact { to_isSeparable := Algebra.IsSeparable.of_integral K2 M, to_normal := hnorm }
  have hcomm : ∀ σ τ : M ≃ₐ[K2] M, σ * τ = τ * σ := by
    intro σ τ
    have hcard : Nat.card (M ≃ₐ[K2] M) ≤ 2 := by
      rwa [IsGalois.card_aut_eq_finrank K2 M]
    have hsq1 : ∀ ρ : M ≃ₐ[K2] M, ρ * ρ = 1 := fun ρ => by
      have ho : orderOf ρ ∣ Nat.card (M ≃ₐ[K2] M) := orderOf_dvd_natCard ρ
      have hpos : 0 < Nat.card (M ≃ₐ[K2] M) := Nat.card_pos
      have h12 : orderOf ρ = 1 ∨ orderOf ρ = 2 := by
        have hle : orderOf ρ ≤ 2 := (Nat.le_of_dvd hpos ho).trans hcard
        have hop : 0 < orderOf ρ := orderOf_pos_iff.2 (isOfFinOrder_of_finite ρ)
        omega
      rcases h12 with h1 | h2
      · rw [orderOf_eq_one_iff.1 h1, mul_one]
      · have hp := pow_orderOf_eq_one ρ; rwa [h2, pow_two] at hp
    have h2 := congrArg (fun u => σ * u) (hsq1 (σ * τ))
    simp only [← mul_assoc, hsq1 σ, one_mul, mul_one] at h2
    have h3 := congrArg (fun u => τ * u) h2
    simpa only [← mul_assoc, hsq1 τ, one_mul, mul_one] using h3
  unfold maxAbelianExt
  have hle : M ≤ maxAbelianExt K2 AK2 := le_iSup_of_le M (le_iSup_of_le hfd
    (le_iSup_of_le hgal (le_iSup (fun _ : ∀ σ τ : M ≃ₐ[K2] M, σ * τ = τ * σ => M) hcomm)))
  exact hle (IntermediateField.mem_adjoin_simple_self K2 (ySeq n))

private lemma zSeq_snorm_lt_one (n : ℕ) : spectralNorm K2 AK2 (ySeq n - 1) < 1 := by
  set z : AK2 := ySeq n - 1
  have heq : 2 * z + z ^ 2 = algebraMap K2 AK2 (xSeq (n + 1)) := by
    have : ySeq n ^ 2 = 1 + algebraMap K2 AK2 (xSeq (n + 1)) := by
      simpa [aSeq] using ySeq_sq n
    dsimp [z]; linear_combination this
  have hnorm_rhs : spectralNorm K2 AK2 (2 * z + z ^ 2) = (2 : ℝ)⁻¹ := by
    rw [heq, spectralNorm_extends, xSeq_norm]
  have hnorm2 : spectralNorm K2 AK2 2 = (2 : ℝ)⁻¹ := by
    rw [show (2 : AK2) = algebraMap K2 AK2 (algebraMap ℚ_[2] K2 2) by rw [map_ofNat, map_ofNat],
      spectralNorm_extends, k2_norm_algebraMap, q2_norm_two]
  by_contra hge
  push Not at hge
  have hlt : spectralNorm K2 AK2 (2 * z) < spectralNorm K2 AK2 (z ^ 2) := by
    rw [ak2_snorm_mul, hnorm2, ak2_snorm_pow]; nlinarith
  have hmax := ak2_snorm_add_le (2 * z + z ^ 2) (-(2 * z))
  rw [show 2 * z + z ^ 2 + -(2 * z) = z ^ 2 by ring, ak2_snorm_neg, hnorm_rhs] at hmax
  have hz2 : spectralNorm K2 AK2 (z ^ 2) ≤ (2 : ℝ)⁻¹ :=
    (le_max_iff.1 hmax).resolve_right (not_le_of_gt hlt)
  rw [ak2_snorm_pow] at hz2
  nlinarith

/-! ### Section 6: Refutation of Question 1 -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_177395.main) := by
  intro hmain
  obtain ⟨τ, hτ⟩ := exists_global_aut
  obtain ⟨g, hg⟩ := restrict_to_maxAbelian τ
  have hev := @hmain 2 ⟨Nat.prime_two⟩ ℚ_[2] _ _ _ _ _ ⟨2, q2_isUniformizer_two⟩
    K2 _ _ _ _ _ (IsScalarTower.left ℚ_[2]) D2 Fm invFm
    isLubinTate_Fm isFormalInverse_Fm torsion_in_Q2 g
  obtain ⟨n, hn⟩ := exists_xSeq_mem_parshin hev
  let z : maxAbelianExt K2 AK2 :=
    ⟨ySeq n - 1, (maxAbelianExt K2 AK2).sub_mem (ySeq_mem_maxAbelian n)
      (maxAbelianExt K2 AK2).one_mem⟩
  have hz_lt : spectralNorm K2 AK2 (z : AK2) < 1 := zSeq_snorm_lt_one n
  have hz_eval : HasSeriesEval (K := K2) (formalMul Fm 2) (z : AK2)
      (algebraMap K2 AK2 (xSeq (n + 1))) := by
    rw [hasSeriesEval_mulTwo_iff]
    have : ySeq n ^ 2 = 1 + algebraMap K2 AK2 (xSeq (n + 1)) := by
      simpa [aSeq] using ySeq_sq n
    change 2 * (ySeq n - 1) + (ySeq n - 1) ^ 2 = _
    linear_combination this
  have hsub := hn (xSeq_mem_muK (n + 1)) z hz_lt hz_eval
  have hgz : ((g z : maxAbelianExt K2 AK2) : AK2) = -ySeq n - 1 := by
    rw [hg z]; change τ (ySeq n - 1) = _; rw [map_sub, map_one, hτ n]
  rw [hgz] at hsub
  exact not_hasFormalSub_Fm_zero (ySeq_ne_zero n) rfl hz_lt hsub

end
