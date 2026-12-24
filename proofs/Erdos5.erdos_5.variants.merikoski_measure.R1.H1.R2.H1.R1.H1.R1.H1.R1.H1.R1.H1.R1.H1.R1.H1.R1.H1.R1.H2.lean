import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Helper lemmas adapted from the merged E940.Siegel Abel-summation kit (LTS wiki).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Complex Real Filter Topology Finset BigOperators
open scoped ComplexOrder



/-- Partial sums of a nontrivial Dirichlet character are bounded by its modulus. -/
lemma norm_char_partialSum_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 N, χ k‖ ≤ (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  have hzero : ∑ j : ZMod q, χ j = 0 := χ.sum_eq_zero_of_ne_one hχ
  have hblock : ∀ m : ℕ, ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k = 0 := by
    intro m
    have hmq : (m + 1) * q = m * q + q := by ring
    have hbij : ∑ k ∈ Finset.Ico (m * q + 1) ((m + 1) * q + 1), χ k =
        ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) := by
      refine Finset.sum_bij (fun k _ => k - (m * q + 1)) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro r hr; rw [Finset.mem_range] at hr
        exact ⟨m * q + 1 + r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; rw [Finset.mem_Ico] at hk
        congr 1; congr 1; omega
    rw [hbij]
    have hshift : ∑ r ∈ Finset.range q, χ ((m * q + 1 + r : ℕ) : ZMod q) =
        ∑ j : ZMod q, χ j := by
      have heq : (fun r : ℕ => χ ((m * q + 1 + r : ℕ) : ZMod q)) =
          (fun r : ℕ => χ ((r + 1 : ℕ) : ZMod q)) := by
        ext r; congr 1; push_cast; simp [add_comm]
      rw [heq, ← Finset.sum_coe_sort (Finset.range q)]
      refine Fintype.sum_equiv
        (Equiv.ofBijective (fun r : Finset.range q => ((r.1 + 1 : ℕ) : ZMod q)) ?_)
        _ _ (fun _ => rfl)
      constructor
      · intro a b hab
        have ha := Finset.mem_range.mp a.2
        have hb := Finset.mem_range.mp b.2
        have hmod : (a.1 + 1) % q = (b.1 + 1) % q :=
          (ZMod.natCast_eq_natCast_iff' (a.1 + 1) (b.1 + 1) q).mp hab
        apply Subtype.ext
        by_cases ha1 : a.1 + 1 = q
        · by_cases hb1 : b.1 + 1 = q
          · omega
          · rw [ha1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
        · by_cases hb1 : b.1 + 1 = q
          · rw [hb1, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hmod; omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod; omega
      · intro z
        by_cases hz : z.val = 0
        · refine ⟨⟨q - 1, Finset.mem_range.mpr (by omega)⟩, ?_⟩
          dsimp only
          rw [show q - 1 + 1 = q by omega, ZMod.natCast_self]
          exact ((ZMod.val_eq_zero z).mp hz).symm
        · refine ⟨⟨z.val - 1, Finset.mem_range.mpr (by have := z.val_lt; omega)⟩, ?_⟩
          dsimp only
          rw [show z.val - 1 + 1 = z.val by omega, ZMod.natCast_zmod_val]
    rw [hshift, hzero]
  have hfull : ∀ M : ℕ, ∑ k ∈ Finset.Ico 1 (M * q + 1), χ k = 0 := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      have hmq : (M + 1) * q = M * q + q := by ring
      have hsplit : Finset.Ico 1 ((M + 1) * q + 1) =
          Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) ((M + 1) * q + 1) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      rw [hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) ((M + 1) * q + 1)),
        ih, hblock M, add_zero]
  set M := N / q with hMdef
  have hdiv : N = M * q + N % q := by
    rw [hMdef, mul_comm]
    exact (Nat.div_add_mod N q).symm
  have hmodlt : N % q < q := Nat.mod_lt N hqpos
  have hIcc : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
  have hsplit : Finset.Ico 1 (N + 1) = Finset.Ico 1 (M * q + 1) ∪ Finset.Ico (M * q + 1) (N + 1) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
  rw [hIcc, hsplit, Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive 1 (M * q + 1) (N + 1)),
    hfull M, zero_add]
  calc ‖∑ k ∈ Finset.Ico (M * q + 1) (N + 1), χ k‖
      ≤ ∑ k ∈ Finset.Ico (M * q + 1) (N + 1), ‖χ k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.Ico (M * q + 1) (N + 1), (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => χ.norm_le_one _
    _ = ((Finset.Ico (M * q + 1) (N + 1)).card : ℝ) := by simp
    _ ≤ (q : ℝ) := by
        rw [Nat.card_Ico]
        exact_mod_cast (show N + 1 - (M * q + 1) ≤ q by omega)

/-- Mean value bound on `((n+1):ℂ)^(-s) - ((n+2):ℂ)^(-s)`. -/
lemma norm_cpow_neg_sub_le (n : ℕ) (s : ℂ) (hs : 0 < s.re) :
    ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖ ≤
      ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
  let f : ℝ → ℂ := fun t => (t : ℂ) ^ (-s)
  have hsne : -s ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith
  have hdiff : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      HasDerivAt f ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    have h1 := hasDerivAt_ofReal_cpow_const (x := t) htpos.ne' (r := -s) hsne
    simpa [f, mul_comm] using h1
  have hbound : ∀ t ∈ Set.Icc ((n + 1 : ℝ)) ((n + 2 : ℝ)),
      ‖(-s) * (t : ℂ) ^ (-s - 1)‖ ≤ ‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1))) := by
    intro t ht
    have htpos : 0 < t := by linarith [ht.1, show (0 : ℝ) < (n + 1 : ℝ) by positivity]
    rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos htpos]
    simp only [sub_re, neg_re, one_re]
    have hexp : -s.re - 1 = -(s.re + 1) := by ring
    rw [hexp]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
    exact Real.rpow_le_rpow_of_nonpos (by positivity) ht.1 (by linarith)
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht => (hdiff t ht).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
    (Set.left_mem_Icc.mpr (by linarith : (n + 1 : ℝ) ≤ n + 2))
  have h1 : f (n + 1 : ℝ) = ((n + 1 : ℕ) : ℂ) ^ (-s) := by simp [f]
  have h2 : f (n + 2 : ℝ) = ((n + 2 : ℕ) : ℂ) ^ (-s) := by simp [f]
  rw [h1, h2] at hmvt
  have hdist : ‖(n + 1 : ℝ) - (n + 2 : ℝ)‖ = 1 := by
    rw [show (n + 1 : ℝ) - (n + 2 : ℝ) = -1 by ring, norm_neg, norm_one]
  rw [hdist, mul_one] at hmvt
  exact hmvt

/-- Partial sums of `S(n+1) * ((n+1)^(-s) - (n+2)^(-s))` telescope to `∑ χ(k)/k^s`. -/
lemma abel_partial_sum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ) (N : ℕ) :
    ∑ n ∈ Finset.range N, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) =
      (∑ k ∈ Finset.Icc 1 N, χ k * ((k : ℂ) ^ (-s))) -
        (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-s)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N + 1 ∉ Finset.Icc 1 N := by simp
    rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
    ring

/-- Helper: `∑ (n + 1 : ℝ)^(-p)` is summable for `p > 1`. -/
lemma summable_nat_add_one_rpow_neg {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-p))) := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-p))) := by
    rw [Real.summable_nat_rpow]; linarith
  have h2 := (summable_nat_add_iff 1).mpr h1
  simpa [Nat.cast_add, Nat.cast_one] using h2

/-- Helper: telescoping sum `∑ (n + 1 + c)⁻¹ - (n + 2 + c)⁻¹ = (c + 1)⁻¹`. -/
lemma hasSum_inv_sub_inv_shift (c : ℕ) :
    HasSum (fun n : ℕ => (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹))) (((c + 1 : ℝ)⁻¹)) := by
  have hnonneg : ∀ n : ℕ, 0 ≤ (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) := fun n =>
    sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (((n + c + 1 : ℝ)⁻¹) - ((n + c + 2 : ℝ)⁻¹)) =
      ((c + 1 : ℝ)⁻¹) - ((N + c + 1 : ℝ)⁻¹) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast; ring
  simp_rw [hpart]
  have hlim : Tendsto (fun N : ℕ => ((N + c + 1 : ℝ)⁻¹)) atTop (𝓝 0) := by
    refine tendsto_inv_atTop_zero.comp ?_
    have h1 : Tendsto (fun N : ℕ => (N : ℝ) + ((c : ℝ) + 1)) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    convert h1 using 1; ext N; ring
  simpa using tendsto_const_nhds.sub hlim

/-- The Abel-summed series equals `DirichletCharacter.LFunction χ s` for all `0 < s.re`. -/
lemma LFunction_eq_abel_tsum {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      ∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
        (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)) := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 (n + 1), χ k
  let term : ℕ → ℂ → ℂ := fun n z => S n * (((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z))
  let g : ℂ → ℂ := fun z => ∑' n : ℕ, term n z
  have hterm_bound : ∀ (n : ℕ) (z : ℂ), 0 < z.re →
      ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by
    intro n z hz
    dsimp only [term, S]
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n z hz
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-z) - ((n + 2 : ℕ) : ℂ) ^ (-z)‖
        ≤ (q : ℝ) * (‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) := by ring
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hUopen : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ n ∈ Finset.range N, term n z) g atTop U := by
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hUopen]
    intro K hKU hKcomp
    rcases K.eq_empty_or_nonempty with rfl | hKne
    · simp [tendstoUniformlyOn_empty]
    obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
    obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
    set δ := z₀.re
    have hδ : 0 < δ := hKU hz₀K
    set R := ‖z₁‖
    have hMsum : Summable (fun n : ℕ => (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1)))) :=
      (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
    refine tendstoUniformlyOn_tsum_nat hMsum fun n z hzK => ?_
    have hzδ : δ ≤ z.re := hz₀min hzK
    have hzR : ‖z‖ ≤ R := hz₁max hzK
    calc ‖term n z‖ ≤ (q : ℝ) * ‖z‖ * ((n + 1 : ℝ) ^ (-(z.re + 1))) :=
          hterm_bound n z (lt_of_lt_of_le hδ hzδ)
      _ ≤ (q : ℝ) * R * ((n + 1 : ℝ) ^ (-(δ + 1))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hzR (by positivity))
            (Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith))
            (by positivity) (by positivity)
  have hdiffN : ∀ N : ℕ, DifferentiableOn ℂ (fun z => ∑ n ∈ Finset.range N, term n z) U := by
    intro N
    refine DifferentiableOn.fun_sum fun n _ => ?_
    refine (differentiableOn_const _).mul (DifferentiableOn.sub ?_ ?_)
    · intro z _
      have h1 : 0 < (((n + 1 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h1)).differentiableWithinAt
    · intro z _
      have h2 : 0 < (((n + 2 : ℕ) : ℂ)).re := by simp; positivity
      exact ((differentiableAt_const _).cpow differentiableAt_id.neg (Or.inl h2)).differentiableWithinAt
  have hdiffg : DifferentiableOn ℂ g U :=
    hUnif.differentiableOn (Eventually.of_forall hdiffN) hUopen
  have heq_gt : ∀ z : ℂ, 1 < z.re → DirichletCharacter.LFunction χ z = g z := by
    intro z hz
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    have hsumL : Summable (LSeries.term (fun n : ℕ => χ n) z) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz
    have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z)) :=
      (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have hsumG : Summable (fun n : ℕ => term n z) :=
      Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ((q : ℝ) * ‖z‖))
        (fun n => hterm_bound n z (by linarith))
    have hrewrite : ∀ N : ℕ, ∑ n ∈ Finset.range N, term n z =
        (∑ k ∈ Finset.range (N + 1), LSeries.term (fun n : ℕ => χ n) z k) -
          (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)) := by
      intro N
      rw [abel_partial_sum χ z N]
      congr 1
      have h0 : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
      rw [h0, Finset.sum_insert (by simp), LSeries.term_zero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := by rw [Finset.mem_Icc] at hk; omega
      rw [LSeries.term_of_ne_zero hk0, cpow_neg, div_eq_mul_inv]
    have hrem : Tendsto (fun N : ℕ => (∑ k ∈ Finset.Icc 1 N, χ k) * (((N + 1 : ℕ) : ℂ) ^ (-z)))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun N : ℕ => (q : ℝ) * (((N + 1 : ℕ) : ℝ) ^ (-z.re)))
        (fun _ => norm_nonneg _) (fun N => ?_) ?_
      · rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos N), neg_re]
        exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ N) (by positivity)
      · have hpow : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) ^ (-z.re)) atTop (𝓝 0) :=
          (tendsto_rpow_neg_atTop (by linarith : 0 < z.re)).comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
        simpa using hpow.const_mul (q : ℝ)
    have hlimG' : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, term n z)
        atTop (𝓝 (LSeries (fun n : ℕ => χ n) z - 0)) := by
      simpa only [← hrewrite] using hlimL.sub hrem
    rw [sub_zero] at hlimG'
    exact tendsto_nhds_unique hlimG' hsumG.hasSum.tendsto_sum_nat
  have hUconn : IsPreconnected U := Convex.isPreconnected fun x hx y hy a b ha hb hab => by
    simp only [U, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at hx hy ⊢
    rcases lt_or_eq_of_le ha with ha' | rfl <;> nlinarith
  have hAnL : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hUopen
  have hAng : AnalyticOnNhd ℂ g U := hdiffg.analyticOnNhd hUopen
  have hEqOn : Set.EqOn (DirichletCharacter.LFunction χ) g U := by
    refine hAnL.eqOn_of_preconnected_of_eventuallyEq hAng hUconn (show (2 : ℂ) ∈ U by simp [U]) ?_
    have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    filter_upwards [hmem] with z hz
    exact heq_gt z hz
  exact hEqOn hs

/-- Elementary upper bound `∑' n : ℕ, (n + 1 : ℝ) ^ (-(3/2 : ℝ)) ≤ 3`. -/
lemma tsum_rpow_neg_three_halves_le :
    ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
  have hsum : Summable (fun n : ℕ => ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    summable_nat_add_one_rpow_neg (by norm_num)
  have hstep : ∀ n : ℕ, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
      2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
    intro n
    have ha : (0 : ℝ) < n + 1 := by positivity
    have hb : (0 : ℝ) < n + 2 := by positivity
    have hsq1 : 0 < Real.sqrt (n + 1) := Real.sqrt_pos.mpr ha
    have hsq2 : 0 < Real.sqrt (n + 2) := Real.sqrt_pos.mpr hb
    have hr1 : (n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 1))⁻¹ := by
      rw [Real.rpow_neg ha.le, Real.sqrt_eq_rpow]
    have hr2 : (n + 2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, Real.sqrt_eq_rpow]
    have hr3 : (n + 2 : ℝ) ^ (-(3 / 2 : ℝ)) = ((n + 2) * Real.sqrt (n + 2))⁻¹ := by
      rw [Real.rpow_neg hb.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hb, Real.rpow_one, Real.sqrt_eq_rpow]
    rw [hr1, hr2, hr3]
    have hdiff : (Real.sqrt (n + 1))⁻¹ - (Real.sqrt (n + 2))⁻¹ =
        1 / (Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))) := by
      have hsqdiff : Real.sqrt (n + 2) ^ 2 - Real.sqrt (n + 1) ^ 2 = 1 := by
        rw [Real.sq_sqrt hb.le, Real.sq_sqrt ha.le]; ring
      field_simp
      nlinarith [hsqdiff]
    rw [hdiff]
    have hle_sq : Real.sqrt (n + 1) ≤ Real.sqrt (n + 2) := Real.sqrt_le_sqrt (by linarith)
    have hden : Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤
        2 * ((n + 2) * Real.sqrt (n + 2)) := by
      have hs2 : Real.sqrt (n + 2) * Real.sqrt (n + 2) = n + 2 := Real.mul_self_sqrt hb.le
      have hprod : Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) ≤ 2 * (n + 2) := by
        have hs1 : Real.sqrt (n + 1) * Real.sqrt (n + 1) = n + 1 := Real.mul_self_sqrt ha.le
        nlinarith [hle_sq, hs1, hs2]
      calc Real.sqrt (n + 1) * Real.sqrt (n + 2) * (Real.sqrt (n + 1) + Real.sqrt (n + 2))
          = Real.sqrt (n + 1) * (Real.sqrt (n + 1) + Real.sqrt (n + 2)) * Real.sqrt (n + 2) := by ring
        _ ≤ 2 * (n + 2) * Real.sqrt (n + 2) := mul_le_mul_of_nonneg_right hprod hsq2.le
        _ = 2 * ((n + 2) * Real.sqrt (n + 2)) := by ring
    rw [inv_eq_one_div, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) ≤ 3 := by
    intro N
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_add, Real.one_rpow]
    have htele : ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) ≤
        2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
      calc ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ)))
          ≤ ∑ n ∈ Finset.range N, 2 * ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) :=
            Finset.sum_le_sum fun n _ => hstep n
        _ = 2 * ∑ n ∈ Finset.range N, ((n + 1 : ℝ) ^ (-(1 / 2 : ℝ)) - (n + 2 : ℝ) ^ (-(1 / 2 : ℝ))) := by
            rw [Finset.mul_sum]
        _ = 2 * (1 - ((N + 1 : ℝ) ^ (-(1 / 2 : ℝ)))) := by
            congr 1
            induction N with
            | zero => simp
            | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hnonneg : (0 : ℝ) ≤ (N + 1 : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    have hrew : ∑ k ∈ Finset.range N, (((k + 1 : ℕ) : ℝ) + 1) ^ (-(3 / 2 : ℝ)) =
        ∑ n ∈ Finset.range N, ((n + 2 : ℝ) ^ (-(3 / 2 : ℝ))) := by
      refine Finset.sum_congr rfl fun k _ => ?_; push_cast; ring_nf
    rw [hrew]; linarith
  exact le_of_tendsto ((hsum.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    (Eventually.of_forall hpart)

/-- Explicit bound on `‖LFunction χ s‖` for `1/2 ≤ s.re`. -/
lemma norm_LFunction_le_of_re_ge_half {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)
    {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 3 * (q : ℝ) * ‖s‖ := by
  rw [LFunction_eq_abel_tsum χ hχ (by linarith)]
  have hsum : Summable (fun n : ℕ => (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) :=
    (summable_nat_add_one_rpow_neg (by norm_num)).mul_left _
  have hbound : ∀ n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n s (by linarith)
    have h3 : ((n + 1 : ℝ) ^ (-(s.re + 1))) ≤ ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by linarith)
    calc ‖∑ k ∈ Finset.Icc 1 (n + 1), χ k‖ * ‖((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s)‖
        ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(s.re + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ (q : ℝ) * (‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ)))) := by gcongr
      _ = (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := by ring
  have hnorm_sum : Summable (fun n : ℕ => ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound hsum
  calc ‖∑' n : ℕ, (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖
      ≤ ∑' n : ℕ, ‖(∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
          (((n + 1 : ℕ) : ℂ) ^ (-s) - ((n + 2 : ℕ) : ℂ) ^ (-s))‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' n : ℕ, (q : ℝ) * ‖s‖ * ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) :=
        hnorm_sum.tsum_le_tsum hbound hsum
    _ = (q : ℝ) * ‖s‖ * ∑' n : ℕ, ((n + 1 : ℝ) ^ (-(3 / 2 : ℝ))) := tsum_mul_left
    _ ≤ (q : ℝ) * ‖s‖ * 3 := mul_le_mul_of_nonneg_left tsum_rpow_neg_three_halves_le (by positivity)
    _ = 3 * (q : ℝ) * ‖s‖ := by ring

/-- Harmonic sum upper bound `∑_{k=1}^N 1/k ≤ 1 + log N`. -/
lemma harmonic_le_one_add_log (N : ℕ) (hN : 0 < N) :
    ∑ k ∈ Finset.Icc 1 N, ((k : ℝ)⁻¹) ≤ 1 + Real.log (N : ℝ) := by
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hm : 0 < m + 1 := Nat.succ_pos m
      have hIcc : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have h1 := ih hm
      have hlog : ((m + 2 : ℝ)⁻¹) ≤ Real.log (m + 2 : ℝ) - Real.log (m + 1 : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hsub := Real.one_sub_inv_le_log_of_pos
          (div_pos (by positivity : (0 : ℝ) < m + 2) (by positivity : (0 : ℝ) < m + 1))
        have heq : 1 - ((m + 2 : ℝ) / (m + 1 : ℝ))⁻¹ = (m + 2 : ℝ)⁻¹ := by field_simp; ring
        linarith
      have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
      have hcast1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast]
      rw [hcast1] at h1
      linarith

/-- Logarithmic upper bound `‖LFunction χ 1‖ ≤ 3 + log q`. -/
lemma norm_LFunction_one_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ‖DirichletCharacter.LFunction χ 1‖ ≤ 3 + Real.log (q : ℝ) := by
  have hqpos : 0 < q := NeZero.pos q
  rw [LFunction_eq_abel_tsum χ hχ (by simp)]
  let f : ℕ → ℂ := fun n => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
    (((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)))
  have hf_bound : ∀ n : ℕ, ‖f n‖ ≤ (q : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
    intro n
    dsimp only [f]
    rw [norm_mul]
    have hdiff : ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(1 : ℂ)) =
        ((((n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ : ℝ)) : ℂ) := by
      simp only [cpow_neg_one, ofReal_sub, ofReal_inv, ofReal_add, ofReal_natCast, ofReal_one,
        Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      norm_num
    have hnn : 0 ≤ (n + 1 : ℝ)⁻¹ - (n + 2 : ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_anti₀ (by positivity) (by linarith))
    rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ (n + 1)) hnn
  have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
    simpa using hasSum_inv_sub_inv_shift 0
  have hf_sum : Summable f := Summable.of_norm_bounded (htele0.summable.mul_left _) hf_bound
  rw [← hf_sum.sum_add_tsum_nat_add q]
  have hhead : ∑ n ∈ Finset.range q, f n =
      (∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))) -
        (∑ k ∈ Finset.Icc 1 q, χ k) * (((q + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) :=
    abel_partial_sum χ 1 q
  have hhead_norm : ‖∑ n ∈ Finset.range q, f n‖ ≤ (1 + Real.log (q : ℝ)) + 1 := by
    rw [hhead]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · calc ‖∑ k ∈ Finset.Icc 1 q, χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖
          ≤ ∑ k ∈ Finset.Icc 1 q, ‖χ k * ((k : ℂ) ^ (-(1 : ℂ)))‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.Icc 1 q, ((k : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun k hk => ?_
            rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast]
            exact mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)
        _ ≤ 1 + Real.log (q : ℝ) := harmonic_le_one_add_log q hqpos
    · rw [norm_mul, cpow_neg_one, norm_inv, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
      calc ‖∑ k ∈ Finset.Icc 1 q, χ k‖ * ((q : ℝ) + 1)⁻¹
          ≤ (q : ℝ) * ((q : ℝ) + 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (norm_char_partialSum_le χ hχ q) (by positivity)
        _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  have htail_norm : ‖∑' n : ℕ, f (n + q)‖ ≤ 1 := by
    have hsum_shift : Summable (fun n : ℕ => f (n + q)) := (summable_nat_add_iff q).mpr hf_sum
    have htele_q := hasSum_inv_sub_inv_shift q
    have hbound_q : ∀ n : ℕ, ‖f (n + q)‖ ≤ (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) := by
      intro n
      have h := hf_bound (n + q)
      have he1 : ((n + q : ℕ) : ℝ) + 1 = (n : ℝ) + (q : ℝ) + 1 := by push_cast; ring
      have he2 : ((n + q : ℕ) : ℝ) + 2 = (n : ℝ) + (q : ℝ) + 2 := by push_cast; ring
      rwa [he1, he2] at h
    calc ‖∑' n : ℕ, f (n + q)‖
        ≤ ∑' n : ℕ, ‖f (n + q)‖ := norm_tsum_le_tsum_norm hsum_shift.norm
      _ ≤ ∑' n : ℕ, (q : ℝ) * (((n + q + 1 : ℝ)⁻¹) - ((n + q + 2 : ℝ)⁻¹)) :=
          hsum_shift.norm.tsum_le_tsum hbound_q (htele_q.summable.mul_left _)
      _ = (q : ℝ) * ((q + 1 : ℝ)⁻¹) := by rw [tsum_mul_left, htele_q.tsum_eq]
      _ ≤ 1 := by rw [mul_inv_le_iff₀ (by positivity)]; linarith
  calc ‖(∑ n ∈ Finset.range q, f n) + ∑' n : ℕ, f (n + q)‖
      ≤ ‖∑ n ∈ Finset.range q, f n‖ + ‖∑' n : ℕ, f (n + q)‖ := norm_add_le _ _
    _ ≤ ((1 + Real.log (q : ℝ)) + 1) + 1 := add_le_add hhead_norm htail_norm
    _ = 3 + Real.log (q : ℝ) := by ring


end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  refine ⟨19, by norm_num, ?_⟩
  intro N _ ψ hψ
  have h1 := OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.norm_LFunction_one_le ψ hψ
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (NeZero.pos N)
  have hlog : Real.log (N : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have hpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 16 : ℝ) := Real.one_le_rpow hN (by norm_num)
  have hdiv : (N : ℝ) ^ (1 / 16 : ℝ) / (1 / 16 : ℝ) = 16 * (N : ℝ) ^ (1 / 16 : ℝ) := by
    field_simp
  rw [hdiv] at hlog
  linarith
