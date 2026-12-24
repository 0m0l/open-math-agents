import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Helper lemmas adapted from the merged E940.Siegel Estermann kit (LTS wiki).

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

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

/-- Real characters take values in `{-1, 0, 1}` (in particular real values). -/
lemma real_char_im_eq_zero {q : ℕ} {χ : DirichletCharacter ℂ q} (hχ2 : χ ^ 2 = 1) (k : ZMod q) :
    (χ k).im = 0 ∧ ((χ k).re = 0 ∨ (χ k).re = 1 ∨ (χ k).re = -1) := by
  have hsq : χ k ^ 2 = 0 ∨ χ k ^ 2 = 1 := by
    by_cases hu : IsUnit k
    · right
      have h1 : (χ ^ 2) k = (1 : DirichletCharacter ℂ q) k := congrFun (congrArg DFunLike.coe hχ2) k
      rw [MulChar.pow_apply' χ (by norm_num : (2 : ℕ) ≠ 0), MulChar.one_apply hu] at h1
      exact h1
    · left
      rw [MulChar.map_nonunit χ hu]; simp
  rcases hsq with h0 | h1
  · have hz : χ k = 0 := sq_eq_zero_iff.mp h0
    simp [hz]
  · rcases sq_eq_one_iff.mp h1 with h | h <;> simp [h]

/-- For a real nontrivial character `χ`, `LFunction χ x` is real for real `x > 0`. -/
lemma LFunction_im_eq_zero_of_real {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 0 < x) :
    (DirichletCharacter.LFunction χ (x : ℂ)).im = 0 := by
  rw [LFunction_eq_abel_tsum χ hχ (by simpa using hx)]
  have hterm : ∀ n : ℕ, (((∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))))).im = 0 := by
    intro n
    have hS : (∑ k ∈ Finset.Icc 1 (n + 1), χ k).im = 0 := by
      rw [Complex.im_sum]
      exact Finset.sum_eq_zero fun k _ => (real_char_im_eq_zero hχ2 _).1
    have hc1 : (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    have hc2 : (((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ))).im = 0 := by
      rw [← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity), ofReal_im]
    rw [Complex.mul_im, Complex.sub_im, hS, hc1, hc2]; ring
  have hsum : Summable (fun n : ℕ => (∑ k ∈ Finset.Icc 1 (n + 1), χ k) *
      (((n + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((n + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))) := by
    refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ((q : ℝ) * ‖(x : ℂ)‖)) ?_
    intro n
    rw [norm_mul]
    have h1 := norm_char_partialSum_le χ hχ (n + 1)
    have h2 := norm_cpow_neg_sub_le n (x : ℂ) (by simpa using hx)
    simp only [ofReal_re] at h2
    calc _ ≤ (q : ℝ) * (‖(x : ℂ)‖ * ((n + 1 : ℝ) ^ (-(x + 1)))) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [Complex.im_tsum hsum]
  simp_rw [hterm]
  simp

/-- `LFunction χ x` is strictly positive for real `x ≥ 1` when `χ` is real and nontrivial. -/
lemma LFunction_re_pos_of_one_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (hχ2 : χ ^ 2 = 1) {x : ℝ} (hx : 1 ≤ x) :
    0 < (DirichletCharacter.LFunction χ (x : ℂ)).re := by
  have hpos3 : 0 < (DirichletCharacter.LFunction χ (3 : ℂ)).re := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ (by norm_num)]
    have hsum : Summable (LSeries.term (fun n : ℕ => χ n) 3) :=
      DirichletCharacter.LSeriesSummable_of_one_lt_re χ (by norm_num)
    rw [LSeries, ← hsum.sum_add_tsum_nat_add 2]
    have hhead : ∑ n ∈ Finset.range 2, LSeries.term (fun n : ℕ => χ n) 3 n = 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, LSeries.term_zero, zero_add,
        LSeries.term_of_ne_zero one_ne_zero]
      simp
    rw [hhead, add_re, one_re]
    have htail : ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤ 1 / 2 := by
      have hshift : Summable (fun n : ℕ => LSeries.term (fun n : ℕ => χ n) 3 (n + 2)) :=
        (summable_nat_add_iff 2).mpr hsum
      have htele0 : HasSum (fun n : ℕ => (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹))) 1 := by
        simpa using hasSum_inv_sub_inv_shift 0
      have hb : ∀ n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ ≤
          (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
        intro n
        rw [LSeries.term_of_ne_zero (by omega), norm_div, Complex.norm_natCast_cpow_of_pos (by omega)]
        have h3 : ((3 : ℂ).re) = 3 := by norm_num
        rw [h3]
        have h1 : ‖χ (n + 2 : ℕ)‖ ≤ 1 := χ.norm_le_one _
        have h2 : ((n + 2 : ℕ) : ℝ) ^ (3 : ℝ) = ((n + 2 : ℝ) ^ 3) := by
          push_cast; exact Real.rpow_natCast _ 3
        rw [h2]
        have hstep : (1 : ℝ) / ((n + 2 : ℝ) ^ 3) ≤ (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := by
          have hsub : ((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹) = 1 / ((n + 1 : ℝ) * (n + 2 : ℝ)) := by
            field_simp; ring
          rw [hsub, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have hcub : 2 * ((n + 1 : ℝ) * (n + 2)) ≤ (n + 2 : ℝ) ^ 3 := by
            have hsq : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
            have hnn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            nlinarith
          linarith
        exact (div_le_div_of_nonneg_right h1 (by positivity)).trans hstep
      calc ‖∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖
          ≤ ∑' n : ℕ, ‖LSeries.term (fun n : ℕ => χ n) 3 (n + 2)‖ := norm_tsum_le_tsum_norm hshift.norm
        _ ≤ ∑' n : ℕ, (1 / 2 : ℝ) * (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) :=
            hshift.norm.tsum_le_tsum hb (htele0.summable.mul_left _)
        _ = (1 / 2 : ℝ) * ∑' n : ℕ, (((n + 1 : ℝ)⁻¹) - ((n + 2 : ℝ)⁻¹)) := tsum_mul_left
        _ = 1 / 2 := by rw [htele0.tsum_eq, mul_one]
    have hre_le : |(∑' n : ℕ, LSeries.term (fun n : ℕ => χ n) 3 (n + 2)).re| ≤ 1 / 2 :=
      (Complex.abs_re_le_norm _).trans htail
    linarith [(abs_le.mp hre_le).1]
  have hne : ∀ t : ℝ, 1 ≤ t → (DirichletCharacter.LFunction χ (t : ℂ)).re ≠ 0 := by
    intro t ht hzero
    have him : (DirichletCharacter.LFunction χ (t : ℂ)).im = 0 :=
      LFunction_im_eq_zero_of_real hχ hχ2 (by linarith)
    have h0 : DirichletCharacter.LFunction χ (t : ℂ) = 0 := Complex.ext hzero him
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re (χ := χ) (Or.inl hχ) (by simpa using ht) h0
  by_contra hle
  push Not at hle
  have hlt : (DirichletCharacter.LFunction χ (x : ℂ)).re < 0 := lt_of_le_of_ne hle (hne x hx)
  let g : ℝ → ℝ := fun t => (DirichletCharacter.LFunction χ (t : ℂ)).re
  have hcont : Continuous g :=
    Complex.continuous_re.comp ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal)
  rcases le_total x 3 with hx3 | h3x
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc hx3 hcont.continuousOn h0mem
    exact hne t (le_trans hx ht.1) hgt
  · have h0mem : (0 : ℝ) ∈ Set.Icc (g x) (g 3) := ⟨hlt.le, hpos3.le⟩
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc' h3x hcont.continuousOn h0mem
    exact hne t (by linarith [ht.1]) hgt

/-- `riemannZeta x` is real and negative for `0 < x < 1`. -/
lemma riemannZeta_neg_of_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (riemannZeta (x : ℂ)).im = 0 ∧ (riemannZeta (x : ℂ)).re < 0 := by
  let Φ : ZMod 2 → ℂ := fun j => if j = 0 then -1 else 1
  have hsumΦ : ∑ j : ZMod 2, Φ j = 0 := by
    rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide, Finset.sum_pair (by decide)]
    simp [Φ]
  have hdiffΦ : Differentiable ℂ (ZMod.LFunction Φ) := fun s =>
    ZMod.differentiableAt_LFunction Φ s (Or.inr hsumΦ)
  have hrel : ∀ s : ℂ, 1 < s.re → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    intro s hs
    rw [ZMod.LFunction_eq_LSeries Φ hs, ← LSeries_one_eq_riemannZeta hs]
    have hsum1 : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
    have hterm_eq : ∀ n : ℕ, LSeries.term (fun k : ℕ => Φ k) s n =
        LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0) := by
      intro n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term_zero]
      · simp only [LSeries.term_of_ne_zero hn, Pi.one_apply, Φ]
        by_cases h2 : 2 ∣ n
        · have hz : (n : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff n 2).mpr h2
          simp [h2, hz]; ring
        · have hz : (n : ZMod 2) ≠ 0 := fun h => h2 ((ZMod.natCast_eq_zero_iff n 2).mp h)
          simp [h2, hz]
    have heven_sum : ∑' n : ℕ, (if 2 ∣ n then LSeries.term 1 s n else 0) =
        (2 : ℂ) ^ (-s) * LSeries 1 s := by
      have heq : (∑' n : ℕ, if 2 ∣ n then LSeries.term 1 s n else 0) =
          ∑' m : ℕ, LSeries.term 1 s (2 * m) := by
        refine tsum_eq_tsum_of_ne_zero_bij (fun m => 2 * m.1) ?_ ?_ ?_
        · intro a b hab; dsimp only at hab; exact Subtype.ext (by omega)
        · intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          by_cases h2 : 2 ∣ n
          · obtain ⟨m, rfl⟩ := h2
            have hm : LSeries.term 1 s (2 * m) ≠ 0 := by
              simpa [dvd_mul_right] using hn
            exact ⟨⟨m, hm⟩, rfl⟩
          · simp [h2] at hn
        · intro m; simp [dvd_mul_right]
      rw [heq, LSeries, ← tsum_mul_left]
      congr 1; ext m
      by_cases hm : m = 0
      · subst hm; simp [LSeries.term_zero]
      · rw [LSeries.term_of_ne_zero (by omega), LSeries.term_of_ne_zero hm]
        simp only [Pi.one_apply, Nat.cast_mul, Nat.cast_ofNat]
        have hcpow : ((2 : ℂ) * (m : ℂ)) ^ s = (2 : ℂ) ^ s * (m : ℂ) ^ s := by
          have := Complex.mul_cpow_ofReal_nonneg (a := (2 : ℝ)) (b := (m : ℝ)) (by norm_num) (by positivity) (r := s)
          simpa using this
        rw [hcpow, cpow_neg]
        ring
    have hsum_if : Summable (fun n : ℕ => if 2 ∣ n then LSeries.term 1 s n else 0) :=
      Summable.of_norm_bounded hsum1.norm (fun n => by split_ifs <;> simp)
    rw [LSeries, show (fun n => LSeries.term (fun k : ℕ => Φ k) s n) =
        (fun n => LSeries.term 1 s n - 2 * (if 2 ∣ n then LSeries.term 1 s n else 0)) from funext hterm_eq,
      hsum1.tsum_sub (hsum_if.mul_left 2), tsum_mul_left, heven_sum]
    have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (by norm_num), cpow_one]
    rw [h2pow, LSeries]; ring
  have hrel_all : ∀ s : ℂ, s ≠ 1 → ZMod.LFunction Φ s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
    let U : Set ℂ := {s : ℂ | s ≠ 1}
    have hUopen : IsOpen U := isOpen_ne
    have hUconn : IsPreconnected U :=
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (1 : ℂ)).isPreconnected
    have hAn1 : AnalyticOnNhd ℂ (ZMod.LFunction Φ) U := hdiffΦ.differentiableOn.analyticOnNhd hUopen
    have hAn2 : AnalyticOnNhd ℂ (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine DifferentiableOn.analyticOnNhd ?_ hUopen
      intro s hs
      have h1 : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) s :=
        (differentiableAt_const 1).sub ((differentiableAt_const (2 : ℂ)).cpow
          ((differentiableAt_const 1).sub differentiableAt_id) (Or.inl (by norm_num)))
      exact (h1.mul (differentiableAt_riemannZeta hs)).differentiableWithinAt
    have hEqOn : Set.EqOn (ZMod.LFunction Φ) (fun s => (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s) U := by
      refine hAn1.eqOn_of_preconnected_of_eventuallyEq hAn2 hUconn (show (2 : ℂ) ≠ 1 by norm_num) ?_
      have hmem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
        (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
      filter_upwards [hmem] with z hz
      exact hrel z hz
    exact fun s hs => hEqOn hs
  have heta_pos : (ZMod.LFunction Φ (x : ℂ)).im = 0 ∧ 0 < (ZMod.LFunction Φ (x : ℂ)).re := by
    let g : ℂ → ℂ := fun z => ∑' m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))
    let V : Set ℂ := {z : ℂ | 0 < z.re}
    have hVopen : IsOpen V := isOpen_lt continuous_const Complex.continuous_re
    have hterm_b : ∀ (m : ℕ) (z : ℂ), 0 < z.re →
        ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖ ≤
          ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := fun m z hz => by
      simpa [Nat.cast_add, Nat.cast_mul] using norm_cpow_neg_sub_le (2 * m) z hz
    have hUnif : TendstoLocallyUniformlyOn (fun N z => ∑ m ∈ Finset.range N,
        (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z))) g atTop V := by
      rw [tendstoLocallyUniformlyOn_iff_forall_isCompact hVopen]
      intro K hKV hKcomp
      rcases K.eq_empty_or_nonempty with rfl | hKne
      · simp [tendstoUniformlyOn_empty]
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hKcomp.exists_isMinOn hKne Complex.continuous_re.continuousOn
      obtain ⟨z₁, hz₁K, hz₁max⟩ := hKcomp.exists_isMaxOn hKne continuous_norm.continuousOn
      set δ := z₀.re
      have hδ : 0 < δ := hKV hz₀K
      have hMsum : Summable (fun m : ℕ => ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1)))) :=
        (summable_nat_add_one_rpow_neg (by linarith)).mul_left _
      refine tendstoUniformlyOn_tsum_nat hMsum fun m z hzK => ?_
      calc ‖((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)‖
          ≤ ‖z‖ * ((2 * m + 1 : ℝ) ^ (-(z.re + 1))) := hterm_b m z (lt_of_lt_of_le hδ (hz₀min hzK))
        _ ≤ ‖z₁‖ * ((m + 1 : ℝ) ^ (-(δ + 1))) := by
            refine mul_le_mul (hz₁max hzK) ?_ (by positivity) (norm_nonneg _)
            calc ((2 * m + 1 : ℝ) ^ (-(z.re + 1)))
                ≤ ((2 * m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) m])
                    (by have hle : z₀.re ≤ z.re := hz₀min hzK; dsimp only [δ]; linarith)
              _ ≤ ((m + 1 : ℝ) ^ (-(δ + 1))) :=
                  Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hdiffg : DifferentiableOn ℂ g V := by
      refine hUnif.differentiableOn (Eventually.of_forall fun N => ?_) hVopen
      refine DifferentiableOn.fun_sum fun m _ => DifferentiableOn.sub ?_ ?_
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 1 : ℕ) : ℂ)).re))).differentiableWithinAt
      · intro z _; exact ((differentiableAt_const _).cpow differentiableAt_id.neg
          (Or.inl (by simp; positivity : 0 < (((2 * m + 2 : ℕ) : ℂ)).re))).differentiableWithinAt
    have heq_gt : ∀ z : ℂ, 1 < z.re → ZMod.LFunction Φ z = g z := by
      intro z hz
      rw [ZMod.LFunction_eq_LSeries Φ hz]
      have hsumL := ZMod.LSeriesSummable_of_one_lt_re Φ hz
      have hlimL : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k)
          atTop (𝓝 (LSeries (fun n : ℕ => Φ n) z)) :=
        (hsumL.hasSum.tendsto_sum_nat).comp (tendsto_atTop_mono (fun N => show N ≤ 2 * N + 1 by omega) tendsto_id)
      have hsumG : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < z.re + 1)).mul_left ‖z‖) ?_
        intro m
        refine (hterm_b m z (by linarith)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg z))
        exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      have hpair : ∀ N : ℕ, ∑ k ∈ Finset.range (2 * N + 1), LSeries.term (fun n : ℕ => Φ n) z k =
          ∑ m ∈ Finset.range N, (((2 * m + 1 : ℕ) : ℂ) ^ (-z) - ((2 * m + 2 : ℕ) : ℂ) ^ (-z)) := by
        intro N
        induction N with
        | zero => simp [LSeries.term_zero]
        | succ N ih =>
          rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
          have h1 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1) = ((2 * N + 1 : ℕ) : ℂ) ^ (-z) := by
            rw [LSeries.term_of_ne_zero (by omega)]
            have hz1 : ((2 * N + 1 : ℕ) : ZMod 2) ≠ 0 := by
              rw [ne_eq, ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_neg hz1, cpow_neg, one_div]
          have h2 : LSeries.term (fun n : ℕ => Φ n) z (2 * N + 1 + 1) = -((2 * N + 2 : ℕ) : ℂ) ^ (-z) := by
            rw [show 2 * N + 1 + 1 = 2 * N + 2 by omega, LSeries.term_of_ne_zero (by omega)]
            have hz2 : ((2 * N + 2 : ℕ) : ZMod 2) = 0 := by
              rw [ZMod.natCast_eq_zero_iff]; omega
            dsimp only [Φ]
            rw [if_pos hz2, cpow_neg, neg_div, one_div]
          rw [h1, h2]; ring
      simp_rw [hpair] at hlimL
      exact tendsto_nhds_unique hlimL hsumG.hasSum.tendsto_sum_nat
    have hVconn : IsPreconnected V := Convex.isPreconnected fun a ha b hb u v hu hv huv => by
      simp only [V, Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] at ha hb ⊢
      rcases lt_or_eq_of_le hu with hu' | rfl <;> nlinarith
    have hEqV : ZMod.LFunction Φ (x : ℂ) = g (x : ℂ) := by
      have hEqOn := (hdiffΦ.differentiableOn.analyticOnNhd hVopen).eqOn_of_preconnected_of_eventuallyEq
        (hdiffg.analyticOnNhd hVopen) hVconn (show (2 : ℂ) ∈ V by simp [V])
        (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp))
          fun z hz => heq_gt z hz)
      exact hEqOn (show (x : ℂ) ∈ V by simpa [V] using hx0)
    rw [hEqV]
    have hsumx : Summable (fun m : ℕ => ((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) := by
      refine Summable.of_norm_bounded ((summable_nat_add_one_rpow_neg (by linarith : 1 < x + 1)).mul_left ‖(x : ℂ)‖) ?_
      intro m
      refine (hterm_b m (x : ℂ) (by simpa using hx0)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      simp only [ofReal_re]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have hreal_m : ∀ m : ℕ, (((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ))) =
        ((((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x) : ℝ)) : ℂ) := by
      intro m
      rw [← ofReal_natCast, ← ofReal_natCast, ← ofReal_neg, ← ofReal_cpow (by positivity),
        ← ofReal_cpow (by positivity), ← ofReal_sub]
      push_cast; rfl
    have hre_pos_m : ∀ m : ℕ, 0 < ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
      intro m
      rw [sub_pos]
      exact Real.rpow_lt_rpow_of_neg (by positivity) (by linarith) (by linarith)
    constructor
    · rw [Complex.im_tsum hsumx]
      simp_rw [hreal_m, ofReal_im]
      simp
    · rw [Complex.re_tsum hsumx]
      have hsum_re : Summable (fun m : ℕ => ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x))) := by
        have := Complex.reCLM.summable hsumx
        simp_rw [Complex.reCLM_apply, hreal_m, ofReal_re] at this
        exact this
      have htsum : (∑' m : ℕ, ((((2 * m + 1 : ℕ) : ℂ) ^ (-(x : ℂ)) - ((2 * m + 2 : ℕ) : ℂ) ^ (-(x : ℂ)))).re) =
          ∑' m : ℕ, ((2 * m + 1 : ℝ) ^ (-x) - (2 * m + 2 : ℝ) ^ (-x)) := by
        congr 1; ext m; rw [hreal_m, ofReal_re]
      rw [htsum]
      exact hsum_re.tsum_pos (fun m => (hre_pos_m m).le) 0 (hre_pos_m 0)
  have hxne : (x : ℂ) ≠ 1 := by exact_mod_cast hx1.ne
  have heq := hrel_all (x : ℂ) hxne
  have hfac : (1 - (2 : ℂ) ^ (1 - (x : ℂ))) = ((1 - (2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    rw [← ofReal_one, ← ofReal_sub, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2), ofReal_sub, ofReal_one]
  have hfac_neg : 1 - (2 : ℝ) ^ (1 - x) < 0 := by
    have : (1 : ℝ) < (2 : ℝ) ^ (1 - x) := Real.one_lt_rpow (by norm_num) (by linarith)
    linarith
  rw [hfac] at heq
  have him_eq := congrArg Complex.im heq
  have hre_eq := congrArg Complex.re heq
  simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, mul_re, sub_zero] at him_eq hre_eq
  rw [heta_pos.1] at him_eq
  have hzim : (riemannZeta (x : ℂ)).im = 0 := by
    rcases mul_eq_zero.mp him_eq.symm with h | h
    · linarith
    · exact h
  have hzre : (riemannZeta (x : ℂ)).re < 0 := by nlinarith [heta_pos.2]
  exact ⟨hzim, hzre⟩


/-- The entire function `z ↦ (z - 1) * riemannZeta z` updated to `1` at `z = 1`. -/
noncomputable def zetaTimesSubOne (z : ℂ) : ℂ :=
  Function.update (fun w : ℂ => (w - 1) * riemannZeta w) 1 1 z

lemma differentiable_zetaTimesSubOne : Differentiable ℂ zetaTimesSubOne := by
  have hcont : ContinuousAt zetaTimesSubOne 1 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hev : zetaTimesSubOne =ᶠ[𝓝[≠] (1 : ℂ)] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      exact Function.update_of_ne hw _ _
    have htend : Tendsto zetaTimesSubOne (𝓝[≠] (1 : ℂ)) (𝓝 1) :=
      riemannZeta_residue_one.congr' hev.symm
    rw [Metric.tendsto_nhdsWithin_nhds] at htend
    obtain ⟨δ, hδ, hball⟩ := htend ε hε
    refine ⟨δ, hδ, fun w hw => ?_⟩
    rw [show zetaTimesSubOne 1 = 1 from Function.update_self 1 1 _]
    by_cases h1 : w = 1
    · subst h1; simp [zetaTimesSubOne, hε]
    · exact hball h1 hw
  have hdiff_ne : DifferentiableOn ℂ zetaTimesSubOne (Set.univ \ {1}) := by
    intro z hz
    have hne : z ≠ 1 := by simpa using hz.2
    have hev : zetaTimesSubOne =ᶠ[𝓝 z] fun w => (w - 1) * riemannZeta w := by
      filter_upwards [isOpen_ne.mem_nhds hne] with w hw
      exact Function.update_of_ne hw _ _
    have hd : DifferentiableAt ℂ (fun w => (w - 1) * riemannZeta w) z :=
      (differentiableAt_id.sub (differentiableAt_const 1)).mul (differentiableAt_riemannZeta hne)
    exact (hd.congr_of_eventuallyEq hev).differentiableWithinAt
  have hdiffOn : DifferentiableOn ℂ zetaTimesSubOne Set.univ :=
    (Complex.differentiableOn_compl_singleton_and_continuousAt_iff Filter.univ_mem).mp ⟨hdiff_ne, hcont⟩
  exact differentiableOn_univ.mp hdiffOn

lemma zetaTimesSubOne_one : zetaTimesSubOne 1 = 1 := Function.update_self 1 1 _

lemma zetaTimesSubOne_ne_one {z : ℂ} (hz : z ≠ 1) :
    zetaTimesSubOne z = (z - 1) * riemannZeta z := Function.update_of_ne hz _ _

/-- Bound on `‖riemannZeta z‖` on the circle `‖z - 2‖ = 3/2`. -/
lemma exists_zeta_sphere_bound :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ), ‖riemannZeta z‖ ≤ C₀ := by
  have hcomp : IsCompact (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := isCompact_sphere _ _
  have hne : (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)).Nonempty :=
    NormedSpace.sphere_nonempty.mpr (by norm_num)
  have hcont : ContinuousOn (fun z => ‖riemannZeta z‖) (Metric.sphere (2 : ℂ) (3 / 2 : ℝ)) := by
    refine ContinuousOn.norm fun z hz => ?_
    have hz1 : z ≠ 1 := by
      intro h
      rw [h, Metric.mem_sphere, dist_eq_norm] at hz
      norm_num at hz
    exact (differentiableAt_riemannZeta hz1).continuousAt.continuousWithinAt
  obtain ⟨z₀, _, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  exact ⟨max 1 ‖riemannZeta z₀‖, le_max_left _ _, fun z hz => (hmax hz).trans (le_max_right _ _)⟩

/-- Convolution of four multiplicative functions with prime values `1, x, y, x*y` in `{-1, 0, 1}` is nonnegative. -/
lemma conv4_prime_pow_nonneg (x y : ℝ) (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1)
    (k : ℕ) :
    0 ≤ ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
      ∑ c ∈ Finset.range (k + 1 - a - b), x ^ a * y ^ b * (x * y) ^ c := by
  -- Helper: convolution of 1 and (-1) at m is 1 if even, 0 if odd, always ≥ 0
  have h1m1 : ∀ m : ℕ, 0 ≤ ∑ j ∈ Finset.range (m + 1), (-1 : ℝ) ^ j := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have : ∑ j ∈ Finset.range (r + r + 1 + 1), (-1 : ℝ) ^ j = 0 := by
          clear ih
          induction r with
          | zero => simp [Finset.sum_range_succ]
          | succ r ih' =>
            rw [show (r + 1) + (r + 1) + 1 + 1 = (r + r + 1 + 1) + 1 + 1 by omega,
              Finset.sum_range_succ, Finset.sum_range_succ, ih']
            have h1 : (-1 : ℝ) ^ (r + r + 1 + 1) = 1 := by
              rw [show r + r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (r + r + 1 + 1 + 1) = -1 := by
              rw [pow_succ, h1]; norm_num
            linarith
        linarith
      · rw [Finset.sum_range_succ]
        have h1 : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        linarith
  -- Helper: alternating triangular sum T(m) = ∑_{b=0}^m ∑_{c=0}^{m-b} (-1)^(b+c)
  have htri_val : ∀ m : ℕ,
      (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) =
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsplit : (∑ b ∈ Finset.range (m + 2), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c)) =
          (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
          ((m + 2 : ℕ) : ℝ) * (-1 : ℝ) ^ (m + 1) := by
        rw [Finset.sum_range_succ]
        have hlast : ∑ c ∈ Finset.range (m + 2 - (m + 1)), (-1 : ℝ) ^ ((m + 1) + c) = (-1 : ℝ) ^ (m + 1) := by
          rw [show m + 2 - (m + 1) = 1 by omega]; simp
        rw [hlast]
        have hinner : ∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 2 - b), (-1 : ℝ) ^ (b + c) =
            (∑ b ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m + 1 - b), (-1 : ℝ) ^ (b + c)) +
            ∑ _b ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun b hb => ?_
          rw [Finset.mem_range] at hb
          rw [show m + 2 - b = (m + 1 - b) + 1 by omega, Finset.sum_range_succ]
          congr 1; congr 1; omega
        rw [hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast; ring
      rw [hsplit, ih]
      rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · have hev : Even (r + r) := ⟨r, rfl⟩
        have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
        rw [if_pos hev, if_neg hnev]
        have hp : (-1 : ℝ) ^ (r + r + 1) = -1 := by
          rw [pow_succ, show r + r = 2 * r by omega, pow_mul]; norm_num
        rw [hp, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
        push_cast; ring
      · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
        have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
        rw [if_neg hnev, if_pos hev]
        have hp : (-1 : ℝ) ^ (2 * r + 1 + 1) = 1 := by
          rw [show 2 * r + 1 + 1 = 2 * (r + 1) by omega, pow_mul]; norm_num
        rw [hp, show (2 * r + 1) / 2 = r by omega, show (2 * r + 1 + 1) / 2 = r + 1 by omega]
        push_cast; ring
  have hsum_tri_nn : ∀ n : ℕ,
      0 ≤ ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
    intro n
    have hrew : (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
        ∑ c ∈ Finset.range (n + 1 - a - b), (-1 : ℝ) ^ (b + c)) =
        ∑ m ∈ Finset.range (n + 1),
          (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) := by
      rw [← Finset.sum_range_reflect (fun m =>
        if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ)) (n + 1)]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mem_range] at ha
      have hm : n + 1 - 1 - a = n - a := by omega
      rw [hm, ← htri_val (n - a)]
      have hlen : n - a + 1 = n + 1 - a := by omega
      rw [hlen]
    rw [hrew]
    have hval : ∀ n : ℕ, (∑ m ∈ Finset.range (n + 1),
        (if Even m then ((m / 2 + 1 : ℕ) : ℝ) else -((m / 2 + 1 : ℕ) : ℝ))) =
        if Even n then ((n / 2 + 1 : ℕ) : ℝ) else 0 := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        rcases Nat.even_or_odd m with ⟨r, rfl⟩ | ⟨r, rfl⟩
        · have hev : Even (r + r) := ⟨r, rfl⟩
          have hnev : ¬ Even (r + r + 1) := by intro ⟨t, ht⟩; omega
          simp only [hev, hnev, ↓reduceIte, show (r + r) / 2 = r by omega, show (r + r + 1) / 2 = r by omega]
          ring
        · have hnev : ¬ Even (2 * r + 1) := by intro ⟨t, ht⟩; omega
          have hev : Even (2 * r + 1 + 1) := ⟨r + 1, by omega⟩
          simp only [hev, hnev, ↓reduceIte]
          ring
    rw [hval n]
    split_ifs <;> positivity
  have hcube_tri : ∀ f : ℕ → ℕ → ℕ → ℝ,
      (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), f a b c) =
      ∑ p ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
        (fun p => p.1.1 + p.1.2 + p.2 ≤ k), f p.1.1 p.1.2 p.2 := by
    intro f
    rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [← Finset.sum_subset (show Finset.range (k + 1 - a) ⊆ Finset.range (k + 1) by
      intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
    · refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mem_range] at hb
      rw [← Finset.sum_subset (show Finset.range (k + 1 - a - b) ⊆ Finset.range (k + 1) by
        intro x hx; rw [Finset.mem_range] at hx ⊢; omega)]
      · refine Finset.sum_congr rfl fun c hc => ?_
        rw [Finset.mem_range] at hc
        dsimp only; rw [if_pos (by omega)]
      · intro c hc hnc
        rw [Finset.mem_range] at hc hnc
        dsimp only; rw [if_neg (by omega)]
    · intro b hb hnb
      rw [Finset.mem_range] at hb hnb
      refine Finset.sum_eq_zero fun c _ => by dsimp only; rw [if_neg (by omega)]
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (0 : ℝ) ^ a * (-1 : ℝ) ^ b * (0 * -1 : ℝ) ^ c) =
        ∑ b ∈ Finset.range (k + 1), (-1 : ℝ) ^ b := by
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, one_mul, Nat.sub_zero, zero_mul]
        refine Finset.sum_congr rfl fun b hb => ?_
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at hb ⊢; omega
      · intro a _ ha0
        refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ => by simp [zero_pow ha0]
      · intro h0; exfalso; exact h0 (Finset.mem_range.mpr (Nat.succ_pos k))
    rw [hrew]; exact h1m1 k
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · refine Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by positivity
  · -- (1, -1)
    convert hsum_tri_nn k using 1
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [one_pow, one_mul, one_mul, pow_add]
  · -- (-1, 0)
    have hrew : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (0 : ℝ) ^ b * (-1 * 0 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), (-1 : ℝ) ^ a := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.sum_eq_single 0]
      · simp only [pow_zero, mul_one, Nat.sub_zero, mul_zero]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro c _ hc0; simp [zero_pow hc0]
        · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
      · intro b _ hb0
        refine Finset.sum_eq_zero fun c _ => by simp [zero_pow hb0]
      · intro h0; exfalso; apply h0; rw [Finset.mem_range] at ha ⊢; omega
    rw [hrew]; exact h1m1 k
  · -- (-1, 1): swap (a, b, c) -> (b, a, c) on the cube filter
    have hswap : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (1 : ℝ) ^ b * (-1 * 1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.1.2, p.1.1), p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.1.1), q.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [pow_add]
    rw [hswap]; exact hsum_tri_nn k
  · -- (-1, -1): rotate (a, b, c) -> (c, a, b) on the cube filter
    have hrot : (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
        ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ a * (-1 : ℝ) ^ b * (-1 * -1 : ℝ) ^ c) =
        ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a),
          ∑ c ∈ Finset.range (k + 1 - a - b), (-1 : ℝ) ^ (b + c) := by
      rw [hcube_tri, hcube_tri]
      refine Finset.sum_bij (fun p _ => ((p.2, p.1.1), p.1.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢; omega
      · intro p₁ _ p₂ _ heq
        rcases p₁ with ⟨⟨a₁, b₁⟩, c₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, c₂⟩
        simp only [Prod.mk.injEq] at heq
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
        exact ⟨((q.1.2, q.2), q.1.1), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
      · intro p _; simp [show (-1 : ℝ) * -1 = 1 by norm_num, pow_add]
    rw [hrot]; exact hsum_tri_nn k

private noncomputable def charToAF {N : ℕ} (χ : DirichletCharacter ℂ N) : ArithmeticFunction ℂ :=
  ⟨fun n => if n = 0 then 0 else χ n, by simp⟩

private lemma charToAF_isMultiplicative {N : ℕ} (χ : DirichletCharacter ℂ N) :
    (charToAF χ).IsMultiplicative := by
  refine ⟨by simp [charToAF], fun {m n} _ => ?_⟩
  by_cases hm : m = 0
  · subst hm; simp [charToAF]
  · by_cases hn : n = 0
    · subst hn; simp [charToAF]
    · have hmn : m * n ≠ 0 := mul_ne_zero hm hn
      simp [charToAF, hm, hn, hmn, map_mul]

private lemma charToAF_LSeries_eq {N : ℕ} (χ : DirichletCharacter ℂ N) (z : ℂ) :
    LSeries (charToAF χ ·) z = LSeries (fun n : ℕ => χ n) z := by
  refine LSeries_congr ?_ z
  intro n hn
  simp [charToAF, hn]

private lemma charToAF_LSeriesSummable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    {z : ℂ} (hz : 1 < z.re) : LSeriesSummable (charToAF χ ·) z := by
  refine (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [charToAF, hn]

private noncomputable def estChi3 {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    DirichletCharacter ℂ (q₁ * q₂) :=
  DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
  DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂

private noncomputable def estConv {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    ArithmeticFunction ℂ :=
  (ArithmeticFunction.zeta : ArithmeticFunction ℂ) *
    charToAF χ₁ * charToAF χ₂ * charToAF (estChi3 χ₁ χ₂)

private lemma zetaAF_LSeriesSummable {z : ℂ} (hz : 1 < z.re) :
    LSeriesSummable (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z := by
  refine (LSeriesSummable_one_iff.mpr hz).congr fun n => ?_
  by_cases hn : n = 0
  · subst hn; simp [LSeries.term_zero]
  · simp [ArithmeticFunction.zeta_apply, hn, one_div]

private lemma zetaAF_LSeries_eq {z : ℂ} (hz : 1 < z.re) :
    LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z = riemannZeta z := by
  rw [← LSeries_one_eq_riemannZeta hz]
  refine LSeries_congr ?_ z
  intro n hn
  simp [ArithmeticFunction.zeta_apply, hn]

private lemma estChi3_prime {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    {p : ℕ} (hp : p.Prime) :
    estChi3 χ₁ χ₂ p = χ₁ p * χ₂ p := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  dsimp only [estChi3]
  rw [MulChar.mul_apply]
  by_cases h1 : p ∣ q₁
  · have hc1 : χ₁ p = 0 := χ₁.map_nonunit (by
      rw [ZMod.isUnit_iff_coprime]
      intro hcop
      have := Nat.dvd_gcd (dvd_refl p) h1
      rw [hcop] at this
      exact hp.not_dvd_one this)
    have hc3 : DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ p = 0 :=
      (DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁).map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_left h1 q₂)
        rw [hcop] at this
        exact hp.not_dvd_one this)
    rw [hc1, hc3, zero_mul, zero_mul]
  · by_cases h2 : p ∣ q₂
    · have hc2 : χ₂ p = 0 := χ₂.map_nonunit (by
        rw [ZMod.isUnit_iff_coprime]
        intro hcop
        have := Nat.dvd_gcd (dvd_refl p) h2
        rw [hcop] at this
        exact hp.not_dvd_one this)
      have hc3 : DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂ p = 0 :=
        (DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂).map_nonunit (by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have := Nat.dvd_gcd (dvd_refl p) (dvd_mul_of_dvd_right h2 q₁)
          rw [hcop] at this
          exact hp.not_dvd_one this)
      rw [hc2, hc3, mul_zero, mul_zero]
    · have hcop : Nat.Coprime p (q₁ * q₂) :=
        (hp.coprime_iff_not_dvd.mpr h1).mul_right (hp.coprime_iff_not_dvd.mpr h2)
      have hu : IsUnit ((p : ℕ) : ZMod (q₁ * q₂)) := (ZMod.isUnit_iff_coprime p (q₁ * q₂)).mpr hcop
      have hpeq : ((p : ℕ) : ZMod (q₁ * q₂)) = (hu.unit : ZMod (q₁ * q₂)) := hu.unit_spec.symm
      rw [hpeq, DirichletCharacter.changeLevel_eq_cast_of_dvd χ₁ (dvd_mul_right q₁ q₂) hu.unit,
        DirichletCharacter.changeLevel_eq_cast_of_dvd χ₂ (dvd_mul_left q₂ q₁) hu.unit,
        ← hpeq, ZMod.cast_natCast (dvd_mul_right q₁ q₂) p, ZMod.cast_natCast (dvd_mul_left q₂ q₁) p]

private lemma estConv_isMultiplicative {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂) :
    (estConv χ₁ χ₂).IsMultiplicative := by
  have hz : ((ArithmeticFunction.zeta : ArithmeticFunction ℂ)).IsMultiplicative := by
    refine ⟨by simp [ArithmeticFunction.zeta_apply], fun {m n} _ => ?_⟩
    by_cases hm : m = 0
    · subst hm; simp [ArithmeticFunction.zeta_apply]
    · by_cases hn : n = 0
      · subst hn; simp [ArithmeticFunction.zeta_apply]
      · simp [ArithmeticFunction.zeta_apply, hm, hn]
  exact ((hz.mul (charToAF_isMultiplicative χ₁)).mul
    (charToAF_isMultiplicative χ₂)).mul (charToAF_isMultiplicative (estChi3 χ₁ χ₂))

private lemma estConv_prime_pow_nonneg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    0 ≤ estConv χ₁ χ₂ (p ^ k) := by
  let χ₃ := estChi3 χ₁ χ₂
  have h1 : ∀ (f g : ArithmeticFunction ℂ) (m : ℕ),
      (f * g) (p ^ m) = ∑ i ∈ Finset.range (m + 1), f (p ^ i) * g (p ^ (m - i)) := by
    intro f g m
    rw [ArithmeticFunction.mul_apply]
    symm
    refine Finset.sum_bij (fun i _ => (p ^ i, p ^ (m - i))) ?_ ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mem_divisorsAntidiagonal]
      exact ⟨by rw [← pow_add, show i + (m - i) = m by omega], pow_ne_zero m hp.ne_zero⟩
    · intro i₁ _ i₂ _ heq
      have hfst : p ^ i₁ = p ^ i₂ := congrArg Prod.fst heq
      exact Nat.pow_right_injective hp.two_le hfst
    · intro x hx
      rw [Nat.mem_divisorsAntidiagonal] at hx
      obtain ⟨i, him, hx1⟩ := (Nat.dvd_prime_pow hp).mp ⟨x.2, hx.1.symm⟩
      have hx2 : x.2 = p ^ (m - i) := by
        apply mul_left_cancel₀ (pow_ne_zero i hp.ne_zero)
        rw [← hx1, hx.1, hx1, ← pow_add, show i + (m - i) = m by omega]
      exact ⟨i, Finset.mem_range.mpr (by omega), Prod.ext hx1.symm hx2.symm⟩
    · intro _ _; rfl
  have hval : ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (m : ℕ),
      charToAF χ (p ^ m) = (χ p) ^ m := fun {N} χ m => by
    simp [charToAF, hp.ne_zero, map_pow]
  have hstep1 : ∀ m : ℕ, ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ i := fun m => by
    rw [h1]
    have hrev : ∑ i ∈ Finset.range (m + 1), (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (p ^ i) *
        charToAF χ₁ (p ^ (m - i)) = ∑ i ∈ Finset.range (m + 1), (χ₁ p) ^ (m - i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hval]; simp [ArithmeticFunction.zeta_apply, hp.ne_zero]
    rw [hrev]; exact Finset.sum_range_reflect (fun i => (χ₁ p) ^ i) (m + 1)
  have hstep2 : ∀ m : ℕ, (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
      charToAF χ₂) (p ^ m) =
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j := fun m => by
    rw [h1]
    have hrev : ∑ j ∈ Finset.range (m + 1),
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
          charToAF χ₂ (p ^ (m - j)) =
        ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j := by
      have hr := Finset.sum_range_reflect (fun j =>
        ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
          charToAF χ₂ (p ^ j)) (m + 1)
      calc ∑ j ∈ Finset.range (m + 1),
            ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ j) *
              charToAF χ₂ (p ^ (m - j))
          = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - (m + 1 - 1 - j))) *
                charToAF χ₂ (p ^ (m + 1 - 1 - j)) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              rw [Finset.mem_range] at hj
              rw [show m + 1 - 1 - j = m - j by omega, show m - (m - j) = j by omega]
        _ = ∑ j ∈ Finset.range (m + 1),
              ((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) (p ^ (m - j)) *
                charToAF χ₂ (p ^ j) := hr
        _ = ∑ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m - j + 1), (χ₁ p) ^ i * (χ₂ p) ^ j :=
              Finset.sum_congr rfl fun j _ => by rw [hstep1, hval, Finset.sum_mul]
    rw [hrev, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨a₁, b₁⟩; rcases q₂ with ⟨a₂, b₂⟩
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq; obtain ⟨rfl, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_sigma, Finset.mem_range] at hq
      exact ⟨⟨q.2, q.1⟩, by simp only [Finset.mem_sigma, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  have hconv_val : estConv χ₁ χ₂ (p ^ k) =
      ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
    dsimp only [estConv]; rw [h1]
    have h3 : ∑ l ∈ Finset.range (k + 1),
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l)) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
          ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      have hr := Finset.sum_range_reflect (fun l =>
        (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
          charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l)) (k + 1)
      calc ∑ l ∈ Finset.range (k + 1),
            (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
              charToAF χ₂) (p ^ l) * charToAF χ₃ (p ^ (k - l))
          = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - (k + 1 - 1 - l))) * charToAF χ₃ (p ^ (k + 1 - 1 - l)) := by
              refine Finset.sum_congr rfl fun l hl => ?_
              rw [Finset.mem_range] at hl
              rw [show k + 1 - 1 - l = k - l by omega, show k - (k - l) = l by omega]
        _ = ∑ l ∈ Finset.range (k + 1),
              (((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * charToAF χ₁) *
                charToAF χ₂) (p ^ (k - l)) * charToAF χ₃ (p ^ l) := hr
        _ = ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
              ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l :=
              Finset.sum_congr rfl fun l _ => by
                rw [hstep2, hval, Finset.sum_mul]
                exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    rw [h3]
    have hcube : ∀ f : ℕ → ℕ → ℕ → ℂ,
        (∑ x ∈ Finset.range (k + 1), ∑ y ∈ Finset.range (k + 1 - x),
          ∑ z ∈ Finset.range (k + 1 - x - y), f x y z) =
        ∑ q ∈ ((Finset.range (k + 1) ×ˢ Finset.range (k + 1)) ×ˢ Finset.range (k + 1)).filter
          (fun q => q.1.1 + q.1.2 + q.2 ≤ k), f q.1.1 q.1.2 q.2 := by
      intro f
      rw [Finset.sum_filter, Finset.sum_product, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_range] at hx
      rw [← Finset.sum_subset (show Finset.range (k + 1 - x) ⊆ Finset.range (k + 1) by
        intro y hy; rw [Finset.mem_range] at hy ⊢; omega)]
      · refine Finset.sum_congr rfl fun y hy => ?_
        rw [Finset.mem_range] at hy
        rw [← Finset.sum_subset (show Finset.range (k + 1 - x - y) ⊆ Finset.range (k + 1) by
          intro z hz; rw [Finset.mem_range] at hz ⊢; omega)]
        · refine Finset.sum_congr rfl fun z hz => by rw [Finset.mem_range] at hz; dsimp only; rw [if_pos (by omega)]
        · intro z hz hnz; rw [Finset.mem_range] at hz hnz; dsimp only; rw [if_neg (by omega)]
      · intro y hy hny; rw [Finset.mem_range] at hy hny
        exact Finset.sum_eq_zero fun z _ => by dsimp only; rw [if_neg (by omega)]
    have hlhs_eq : (∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k - l + 1),
        ∑ j ∈ Finset.range (k - l + 1 - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l) =
        ∑ l ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1 - l),
          ∑ j ∈ Finset.range (k + 1 - l - i), (χ₁ p) ^ i * (χ₂ p) ^ j * (χ₃ p) ^ l := by
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mem_range] at hl
      rw [show k - l + 1 = k + 1 - l by omega]
    rw [hlhs_eq, hcube, hcube]
    refine Finset.sum_bij (fun q _ => ((q.1.2, q.2), q.1.1)) ?_ ?_ ?_ ?_
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq ⊢; omega
    · intro q₁ _ q₂ _ heq; rcases q₁ with ⟨⟨l₁, i₁⟩, j₁⟩; rcases q₂ with ⟨⟨l₂, i₂⟩, j₂⟩
      simp only [Prod.mk.injEq] at heq; obtain ⟨⟨rfl, rfl⟩, rfl⟩ := heq; rfl
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hq
      exact ⟨((q.2, q.1.1), q.1.2), by simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]; omega, rfl⟩
    · intro _ _; rfl
  rw [hconv_val, estChi3_prime χ₁ χ₂ hp]
  obtain ⟨hi1, hr1⟩ := real_char_im_eq_zero hχ₁₂ p
  obtain ⟨hi2, hr2⟩ := real_char_im_eq_zero hχ₂₂ p
  have hc1 : χ₁ p = ((χ₁ p).re : ℂ) := Complex.ext rfl (by simpa using hi1)
  have hc2 : χ₂ p = ((χ₂ p).re : ℂ) := Complex.ext rfl (by simpa using hi2)
  rw [hc1, hc2]
  have hcast : (∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
      ∑ l ∈ Finset.range (k + 1 - i - j),
        (((χ₁ p).re : ℂ) ^ i * ((χ₂ p).re : ℂ) ^ j * (((χ₁ p).re : ℂ) * ((χ₂ p).re : ℂ)) ^ l)) =
      (((∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k + 1 - i),
        ∑ l ∈ Finset.range (k + 1 - i - j),
          ((χ₁ p).re) ^ i * ((χ₂ p).re) ^ j * (((χ₁ p).re) * ((χ₂ p).re)) ^ l : ℝ)) : ℂ) := by
    push_cast; rfl
  rw [hcast, Complex.zero_le_real]
  exact conv4_prime_pow_nonneg _ _ hr1 hr2 k

/-- Helper 1 for Estermann: the 4-fold Dirichlet convolution `a = ζ * χ₁ * χ₂ * χ₃` is nonnegative,
has `a 1 = 1`, `LSeries a z = ζ(z) L₁(z) L₂(z) L₃(z)` for `Re z > 1`, and abscissa `≤ 1`. -/
private lemma estermann_conv_props {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
    (hχ₁₂ : χ₁ ^ 2 = 1) (hχ₂₂ : χ₂ ^ 2 = 1) :
    estConv χ₁ χ₂ 1 = 1 ∧ (∀ n : ℕ, 0 ≤ estConv χ₁ χ₂ n) ∧
      (∀ z : ℂ, 1 < z.re →
        LSeries (estConv χ₁ χ₂ ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
          DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction (estChi3 χ₁ χ₂) z) ∧
      LSeries.abscissaOfAbsConv (estConv χ₁ χ₂ ·) ≤ 1 := by
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  let χ₃ := estChi3 χ₁ χ₂
  let a := estConv χ₁ χ₂
  have ha_mult : a.IsMultiplicative := estConv_isMultiplicative χ₁ χ₂
  have ha1 : a 1 = 1 := ha_mult.1
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a]
    · rw [ha_mult.multiplicative_factorization a hn0]
      exact Finset.prod_nonneg fun p hp =>
        estConv_prime_pow_nonneg χ₁ χ₂ hχ₁₂ hχ₂₂
          (Nat.prime_of_mem_primeFactors (by simpa using hp)) (n.factorization p)
  have hLa_eq : ∀ z : ℂ, 1 < z.re →
      LSeries (a ·) z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z := by
    intro z hz
    have hsζ := zetaAF_LSeriesSummable hz
    have hs1 := charToAF_LSeriesSummable χ₁ hz
    have hs2 := charToAF_LSeriesSummable χ₂ hz
    have hs3 := charToAF_LSeriesSummable χ₃ hz
    have hmul1 := ArithmeticFunction.LSeriesSummable_mul hsζ hs1
    have hmul2 := ArithmeticFunction.LSeriesSummable_mul hmul1 hs2
    have h1 : LSeries (a ·) z =
        LSeries (fun n => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) n) z *
        LSeries (fun n => charToAF χ₁ n) z *
        LSeries (fun n => charToAF χ₂ n) z *
        LSeries (fun n => charToAF χ₃ n) z := by
      dsimp only [a, estConv]
      rw [ArithmeticFunction.LSeries_mul' hmul2 hs3, ArithmeticFunction.LSeries_mul' hmul1 hs2,
        ArithmeticFunction.LSeries_mul' hsζ hs1]
    rw [h1, zetaAF_LSeries_eq hz, charToAF_LSeries_eq, charToAF_LSeries_eq, charToAF_LSeries_eq,
      DirichletCharacter.LFunction_eq_LSeries χ₁ hz, DirichletCharacter.LFunction_eq_LSeries χ₂ hz,
      DirichletCharacter.LFunction_eq_LSeries χ₃ hz]
  have habs_le : LSeries.abscissaOfAbsConv (a ·) ≤ 1 := by
    refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun x hx => ?_
    have hz : 1 < (x : ℂ).re := by simpa using hx
    exact ArithmeticFunction.LSeriesSummable_mul
      (ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz) (charToAF_LSeriesSummable χ₁ hz))
        (charToAF_LSeriesSummable χ₂ hz))
      (charToAF_LSeriesSummable χ₃ hz)
  exact ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩

set_option maxHeartbeats 600000 in
/-- Core Estermann inequality for two real characters `χ₁` (mod `q₁`), `χ₂` (mod `q₂`) whose product `χ₃` (mod `q₁*q₂`) is nontrivial. -/
theorem estermann_ineq :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧
      ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
        (χ₁ : DirichletCharacter ℂ q₁) (χ₂ : DirichletCharacter ℂ q₂)
        (_hχ₁ : χ₁ ≠ 1) (_hχ₂ : χ₂ ≠ 1) (_hχ₁₂ : χ₁ ^ 2 = 1) (_hχ₂₂ : χ₂ ^ 2 = 1),
        letI : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
        let χ₃ : DirichletCharacter ℂ (q₁ * q₂) :=
          DirichletCharacter.changeLevel (dvd_mul_right q₁ q₂) χ₁ *
          DirichletCharacter.changeLevel (dvd_mul_left q₂ q₁) χ₂
        χ₃ ≠ 1 →
        ∀ β : ℝ, (7 / 8 : ℝ) ≤ β → β < 1 →
          let lam : ℝ := (DirichletCharacter.LFunction χ₁ 1 *
            DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1).re
          let Fβ : ℝ := (riemannZeta (β : ℂ) * DirichletCharacter.LFunction χ₁ (β : ℂ) *
            DirichletCharacter.LFunction χ₂ (β : ℂ) * DirichletCharacter.LFunction χ₃ (β : ℂ)).re
          ∀ M : ℕ, 1 ≤ M →
            1 - lam * ((2 - β) ^ M) / (1 - β) -
              4 * C₁ * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) ≤ Fβ := by
  obtain ⟨C₀, hC₀ge, hC₀⟩ := exists_zeta_sphere_bound
  refine ⟨1331 * C₀ + 54, by linarith, ?_⟩
  intro q₁ q₂ _ _ χ₁ χ₂ hχ₁ hχ₂ hχ₁₂ hχ₂₂ χ₃ hχ₃ β hβl hβu lam Fβ M hM1
  have : NeZero (q₁ * q₂) := ⟨mul_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hχ₃₂ : χ₃ ^ 2 = 1 := by
    dsimp only [χ₃]
    rw [mul_pow, ← map_pow, ← map_pow, hχ₁₂, hχ₂₂, map_one, map_one, one_mul]
  let a : ArithmeticFunction ℂ := estConv χ₁ χ₂
  obtain ⟨ha1, ha_nonneg, hLa_eq, habs_le⟩ := estermann_conv_props χ₁ χ₂ hχ₁₂ hχ₂₂
  -- Entire function H(z) = zetaTimesSubOne z * L₁ z * L₂ z * L₃ z, and G = dslope H 1
  let H : ℂ → ℂ := fun z => zetaTimesSubOne z * DirichletCharacter.LFunction χ₁ z *
    DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z
  have hHdiff : Differentiable ℂ H :=
    ((differentiable_zetaTimesSubOne.mul (DirichletCharacter.differentiable_LFunction hχ₁)).mul
      (DirichletCharacter.differentiable_LFunction hχ₂)).mul
      (DirichletCharacter.differentiable_LFunction hχ₃)
  let lamC : ℂ := DirichletCharacter.LFunction χ₁ 1 *
    DirichletCharacter.LFunction χ₂ 1 * DirichletCharacter.LFunction χ₃ 1
  have hH1 : H 1 = lamC := by simp [H, lamC, zetaTimesSubOne_one]
  let G : ℂ → ℂ := dslope H 1
  have hGdiff : Differentiable ℂ G := by
    have hOn := (Complex.differentiableOn_dslope (c := (1 : ℂ)) (s := Set.univ) Filter.univ_mem).mpr
      hHdiff.differentiableOn
    exact differentiableOn_univ.mp hOn
  have hG_ne : ∀ z : ℂ, z ≠ 1 →
      G z = riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z - lamC / (z - 1) := by
    intro z hz
    dsimp only [G]
    rw [dslope_of_ne _ hz, slope_def_field, hH1]
    dsimp only [H]
    rw [zetaTimesSubOne_ne_one hz]
    have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    field_simp
  -- lamC is real
  have hlam_im : lamC.im = 0 := by
    have h1 := LFunction_im_eq_zero_of_real hχ₁ hχ₁₂ one_pos
    have h2 := LFunction_im_eq_zero_of_real hχ₂ hχ₂₂ one_pos
    have h3 := LFunction_im_eq_zero_of_real hχ₃ hχ₃₂ one_pos
    simp only [lamC, ofReal_one] at h1 h2 h3 ⊢
    simp [Complex.mul_im, h1, h2, h3]
  have hlam_eq : lamC = (lam : ℂ) := Complex.ext rfl (by simpa using hlam_im)
  -- Sphere bound on G on |z - 2| = 3/2
  have hG_sphere : ∀ z ∈ Metric.sphere (2 : ℂ) (3 / 2 : ℝ),
      ‖G z‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) := by
    intro z hz
    have hdist : ‖z - 2‖ = 3 / 2 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hzre : (1 / 2 : ℝ) ≤ z.re := by
      have : |z.re - 2| ≤ 3 / 2 := by
        have := Complex.abs_re_le_norm (z - 2)
        simpa [hdist] using this
      linarith [(abs_le.mp this).1]
    have hznorm : ‖z‖ ≤ 7 / 2 := by
      calc ‖z‖ = ‖(z - 2) + 2‖ := by ring_nf
        _ ≤ ‖z - 2‖ + ‖(2 : ℂ)‖ := norm_add_le _ _
        _ = 3 / 2 + 2 := by rw [hdist]; norm_num
        _ = 7 / 2 := by norm_num
    have hz1norm : (1 / 2 : ℝ) ≤ ‖z - 1‖ := by
      have htri : ‖z - 2‖ ≤ ‖z - 1‖ + ‖(-1 : ℂ)‖ := by
        have : z - 2 = (z - 1) + (-1) := by ring
        rw [this]; exact norm_add_le _ _
      rw [hdist, norm_neg, norm_one] at htri
      linarith
    have hz1 : z ≠ 1 := by
      intro h; rw [h, sub_self, norm_zero] at hz1norm; linarith
    rw [hG_ne z hz1]
    have hbζ : ‖riemannZeta z‖ ≤ C₀ := hC₀ z hz
    have hb1 : ‖DirichletCharacter.LFunction χ₁ z‖ ≤ 11 * (q₁ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₁ hχ₁ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₁ by positivity])
    have hb2 : ‖DirichletCharacter.LFunction χ₂ z‖ ≤ 11 * (q₂ : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₂ hχ₂ hzre).trans (by nlinarith [show (0 : ℝ) ≤ q₂ by positivity])
    have hb3 : ‖DirichletCharacter.LFunction χ₃ z‖ ≤ 11 * ((q₁ * q₂ : ℕ) : ℝ) :=
      (norm_LFunction_le_of_re_ge_half χ₃ hχ₃ hzre).trans (by nlinarith [show (0 : ℝ) ≤ (q₁ * q₂ : ℕ) by positivity])
    have hbl1 : ‖DirichletCharacter.LFunction χ₁ 1‖ ≤ 3 * (q₁ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₁ hχ₁ (s := 1) (by norm_num)
    have hbl2 : ‖DirichletCharacter.LFunction χ₂ 1‖ ≤ 3 * (q₂ : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₂ hχ₂ (s := 1) (by norm_num)
    have hbl3 : ‖DirichletCharacter.LFunction χ₃ 1‖ ≤ 3 * ((q₁ * q₂ : ℕ) : ℝ) := by
      simpa using norm_LFunction_le_of_re_ge_half χ₃ hχ₃ (s := 1) (by norm_num)
    have hF : ‖riemannZeta z * DirichletCharacter.LFunction χ₁ z *
        DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z‖ ≤
        1331 * C₀ * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_mul, norm_mul, norm_mul]
      push_cast at hb3
      have h12 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ ≤ C₀ * (11 * q₁) :=
        mul_le_mul hbζ hb1 (norm_nonneg _) (by positivity)
      have h123 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ ≤ C₀ * (11 * q₁) * (11 * q₂) :=
        mul_le_mul h12 hb2 (norm_nonneg _) (by positivity)
      have h1234 : ‖riemannZeta z‖ * ‖DirichletCharacter.LFunction χ₁ z‖ *
          ‖DirichletCharacter.LFunction χ₂ z‖ * ‖DirichletCharacter.LFunction χ₃ z‖ ≤
          C₀ * (11 * q₁) * (11 * q₂) * (11 * (q₁ * q₂)) :=
        mul_le_mul h123 hb3 (norm_nonneg _) (by positivity)
      linarith
    have hL : ‖lamC / (z - 1)‖ ≤ 54 * ((q₁ * q₂ : ℝ) ^ 2) := by
      rw [norm_div]
      have hlam_b : ‖lamC‖ ≤ 27 * ((q₁ * q₂ : ℝ) ^ 2) := by
        dsimp only [lamC]; rw [norm_mul, norm_mul]; push_cast at hbl3
        have h12 := mul_le_mul hbl1 hbl2 (norm_nonneg _) (by positivity)
        have h123 := mul_le_mul h12 hbl3 (norm_nonneg _) (by positivity)
        linarith
      calc ‖lamC‖ / ‖z - 1‖ ≤ (27 * ((q₁ * q₂ : ℝ) ^ 2)) / (1 / 2) :=
            div_le_div₀ (by positivity) hlam_b (by norm_num) hz1norm
        _ = 54 * ((q₁ * q₂ : ℝ) ^ 2) := by ring
    exact (norm_sub_le _ _).trans (by linarith)
  -- Taylor series of G centered at 2 evaluated at β
  have hTaylor := Complex.hasSum_taylorSeries_of_entire hGdiff 2 (β : ℂ)
  -- Identify iteratedDeriv m G 2 using equality on {z | 1 < z.re}
  have hEqGt1 : Set.EqOn G (fun z => LSeries (a ·) z - lamC * (z - 1)⁻¹) {z : ℂ | 1 < z.re} := by
    intro z hz
    have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
    rw [hG_ne z hz1]
    exact congrArg (· - lamC * (z - 1)⁻¹) (hLa_eq z hz).symm |>.trans (by ring) |> fun h => by
      rw [div_eq_mul_inv]; exact h
  have hOpenGt1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have h2mem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by simp
  have hinv_deriv : ∀ m : ℕ, iteratedDeriv m (fun z : ℂ => lamC * (z - 1)⁻¹) (2 : ℂ) =
      lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    have hgen : ∀ m : ℕ, ∀ z : ℂ, z ≠ 1 →
        iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) z =
          lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (z - 1) ^ (-(m + 1 : ℤ))) := by
      intro m
      induction m with
      | zero => intro z _; simp
      | succ m ih =>
        intro z hz
        rw [iteratedDeriv_succ]
        have hev : iteratedDeriv m (fun w : ℂ => lamC * (w - 1)⁻¹) =ᶠ[𝓝 z]
            fun w => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))) := by
          filter_upwards [isOpen_ne.mem_nhds hz] with w hw
          exact ih w hw
        rw [hev.deriv_eq]
        have hd : HasDerivAt (fun w : ℂ => lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (w - 1) ^ (-(m + 1 : ℤ))))
            (lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ) * (((-(m + 1 : ℤ) : ℤ) : ℂ) * (z - 1) ^ (-(m + 1 : ℤ) - 1)))) z := by
          refine HasDerivAt.const_mul _ (HasDerivAt.const_mul _ ?_)
          have hsub : HasDerivAt (fun w : ℂ => w - 1) 1 z :=
            (hasDerivAt_id z).sub_const 1
          have hzpow := hasDerivAt_zpow (-(m + 1 : ℤ)) (z - 1) (Or.inl (sub_ne_zero.mpr hz))
          have hcomp := hzpow.comp z hsub
          simpa only [Function.comp_def, mul_one] using hcomp
        rw [hd.deriv]
        have hexp : (-(m + 1 : ℤ) - 1 : ℤ) = -((m + 1 : ℕ) + 1 : ℤ) := by omega
        rw [hexp, Nat.factorial_succ]
        push_cast
        ring
    intro m
    have h := hgen m 2 (by norm_num)
    rw [show (2 : ℂ) - 1 = 1 by norm_num, one_zpow, mul_one] at h
    exact h
  have hderivG : ∀ m : ℕ,
      iteratedDeriv m G 2 =
        iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ)) := by
    intro m
    rw [hEqGt1.iteratedDeriv_of_isOpen hOpenGt1 m h2mem]
    have hAn1 : AnalyticAt ℂ (LSeries (a ·)) 2 := by
      have hdiff : DifferentiableOn ℂ (LSeries (a ·)) {z : ℂ | 1 < z.re} := by
        have hEqRhs : Set.EqOn (LSeries (a ·))
            (fun z => riemannZeta z * DirichletCharacter.LFunction χ₁ z *
              DirichletCharacter.LFunction χ₂ z * DirichletCharacter.LFunction χ₃ z)
            {z : ℂ | 1 < z.re} := fun z hz => hLa_eq z hz
        refine DifferentiableOn.congr ?_ hEqRhs
        intro z hz
        have hz1 : z ≠ 1 := by intro h; rw [h] at hz; simp at hz
        exact ((((differentiableAt_riemannZeta hz1).mul
          (DirichletCharacter.differentiable_LFunction hχ₁ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₂ z)).mul
          (DirichletCharacter.differentiable_LFunction hχ₃ z)).differentiableWithinAt
      exact hdiff.analyticAt (hOpenGt1.mem_nhds h2mem)
    have hinvAn : AnalyticAt ℂ (fun z : ℂ => (z - 1)⁻¹) 2 :=
      (analyticAt_id.sub analyticAt_const).inv (by norm_num)
    have hAn2 : AnalyticAt ℂ (fun z : ℂ => lamC * (z - 1)⁻¹) 2 :=
      analyticAt_const.mul hinvAn
    change iteratedDeriv m ((LSeries (a ·)) - (fun z => lamC * (z - 1)⁻¹)) 2 = _
    rw [iteratedDeriv_sub (hAn1.contDiffAt.of_le le_top) (hAn2.contDiffAt.of_le le_top),
      hinv_deriv m]
  -- Each term in the Taylor series at β:
  let c : ℕ → ℂ := fun m => (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m * iteratedDeriv m G 2
  have hTaylor' : HasSum c (G (β : ℂ)) :=
    hTaylor.congr_fun fun m => by simp [c, smul_eq_mul, mul_assoc]
  -- Split Taylor series at M: G β = (∑_{m < M} c m) + (∑'_{m} c (m + M))
  have hsplit : G (β : ℂ) = (∑ m ∈ Finset.range M, c m) + ∑' m : ℕ, c (m + M) :=
    hTaylor'.tsum_eq.symm.trans (hTaylor'.summable.sum_add_tsum_nat_add M).symm
  -- Real part of head sum:
  have hhead_re : ∀ m : ℕ, (c m).re =
      (((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re) - lam) *
        (2 - β) ^ m := by
    intro m
    dsimp only [c]
    rw [hderivG m]
    have hneg : ((β : ℂ) - 2) ^ m = (-1 : ℂ) ^ m * ((2 - β : ℝ) : ℂ) ^ m := by
      rw [← mul_pow]; congr 1; push_cast; ring
    have hfact_ne : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hrew : (m.factorial : ℂ)⁻¹ * ((β : ℂ) - 2) ^ m *
        (iteratedDeriv m (LSeries (a ·)) 2 - lamC * ((-1 : ℂ) ^ m * (m.factorial : ℂ))) =
        ((m.factorial : ℂ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2) - lamC) *
          ((2 - β : ℝ) : ℂ) ^ m := by
      rw [hneg]
      have hsq : (-1 : ℂ) ^ m * (-1 : ℂ) ^ m = 1 := by rw [← mul_pow]; norm_num
      field_simp
      linear_combination -lamC * (m.factorial : ℂ) * ((2 - β : ℝ) : ℂ) ^ m * hsq
    rw [hrew, ← ofReal_pow, mul_re, ofReal_im, mul_zero, sub_zero, sub_re, ← ofReal_natCast,
      ← ofReal_inv, mul_re, ofReal_im, zero_mul, sub_zero, hlam_eq, ofReal_re, ofReal_re, ofReal_re]
  have hb_nonneg : ∀ m : ℕ, 0 ≤ ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re := by
    intro m
    have hlt2 : (1 : EReal) < ((2 : ℝ) : EReal) := by
      change ((1 : ℝ) : EReal) < ((2 : ℝ) : EReal)
      exact EReal.coe_lt_coe_iff.mpr (by norm_num)
    have h := LSeries.iteratedDeriv_alternating ha_nonneg (x := (2 : ℝ))
      (lt_of_le_of_lt habs_le hlt2) m
    have h2c : ((2 : ℝ) : ℂ) = 2 := by norm_num
    rw [h2c] at h
    exact (Complex.le_def.mp h).1
  have hb0_ge_one : 1 ≤ (LSeries (a ·) 2).re := by
    have hsum : Summable (LSeries.term (a ·) 2) := by
      have hz2 : 1 < (2 : ℂ).re := by norm_num
      exact ArithmeticFunction.LSeriesSummable_mul
        (ArithmeticFunction.LSeriesSummable_mul
          (ArithmeticFunction.LSeriesSummable_mul (zetaAF_LSeriesSummable hz2) (charToAF_LSeriesSummable χ₁ hz2))
          (charToAF_LSeriesSummable χ₂ hz2))
        (charToAF_LSeriesSummable χ₃ hz2)
    have hsum_re : Summable (fun n : ℕ => (LSeries.term (a ·) 2 n).re) :=
      Complex.reCLM.summable hsum
    rw [LSeries, Complex.re_tsum hsum]
    have h1 : (LSeries.term (a ·) 2 1).re = 1 := by
      rw [LSeries.term_of_ne_zero one_ne_zero, ha1]; simp
    have hnn : ∀ n : ℕ, 0 ≤ (LSeries.term (a ·) 2 n).re := fun n =>
      (Complex.le_def.mp (LSeries.term_nonneg (ha_nonneg n) 2)).1
    have := hsum_re.le_tsum 1 (fun n _ => hnn n)
    linarith
  have hhead_ge : 1 - lam * ((2 - β) ^ M - 1) / (1 - β) ≤ (∑ m ∈ Finset.range M, c m).re := by
    rw [Complex.re_sum]
    simp_rw [hhead_re]
    -- Split sum of (b_m - lam) * (2 - β)^m
    have hsplit_sum : ∑ m ∈ Finset.range M,
        ((m.factorial : ℝ)⁻¹ * ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re - lam) *
          (2 - β) ^ m =
        (∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
          ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m) -
        lam * (∑ m ∈ Finset.range M, (2 - β) ^ m) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ => by ring
    rw [hsplit_sum]
    have hgeom : ∑ m ∈ Finset.range M, (2 - β) ^ m = ((2 - β) ^ M - 1) / (1 - β) := by
      have hne : (2 - β : ℝ) ≠ 1 := by linarith
      rw [geom_sum_eq hne]
      congr 1; ring
    rw [hgeom]
    have hfirst_ge : (if M = 0 then 0 else 1) ≤ ∑ m ∈ Finset.range M, (m.factorial : ℝ)⁻¹ *
        ((-1 : ℂ) ^ m * iteratedDeriv m (LSeries (a ·)) 2).re * (2 - β) ^ m := by
      cases M with
      | zero => simp
      | succ M =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        rw [Finset.sum_range_succ']
        have hrest : 0 ≤ ∑ k ∈ Finset.range M, ((k + 1).factorial : ℝ)⁻¹ *
            ((-1 : ℂ) ^ (k + 1) * iteratedDeriv (k + 1) (LSeries (a ·)) 2).re * (2 - β) ^ (k + 1) :=
          Finset.sum_nonneg fun k _ => mul_nonneg (mul_nonneg (by positivity) (hb_nonneg _))
            (pow_nonneg (by linarith) _)
        simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, mul_one,
          iteratedDeriv_zero]
        linarith
    cases M with
    | zero => omega
    | succ M =>
      simp only [Nat.succ_ne_zero, ↓reduceIte] at hfirst_ge
      rw [← mul_div_assoc]; linarith
  -- Tail bound using Cauchy estimate on sphere 2 (3/2)
  have htail_le : ‖∑' m : ℕ, c (m + M)‖ ≤ 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
    have hcoeff : ∀ m : ℕ, ‖c m‖ ≤ (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
      intro m
      dsimp only [c]
      rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow]
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le m
        (by norm_num : (0 : ℝ) < 3 / 2) hGdiff.diffContOnCl hG_sphere
      have hβ2 : ‖(β : ℂ) - 2‖ ≤ 9 / 8 := by
        rw [show (β : ℂ) - 2 = ((β - 2 : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_eq_abs, abs_of_neg (by linarith)]
        linarith
      have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
      calc (m.factorial : ℝ)⁻¹ * ‖(β : ℂ) - 2‖ ^ m * ‖iteratedDeriv m G 2‖
          ≤ (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
            ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hβ2 m) (by positivity))
                hcauchy (norm_nonneg _) (by positivity)
        _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
              have hdiv : (9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by
                rw [← div_pow]; norm_num
              have hne : (m.factorial : ℝ) ≠ 0 := hfac_pos.ne'
              calc (m.factorial : ℝ)⁻¹ * (9 / 8 : ℝ) ^ m *
                    ((m.factorial : ℝ) * ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) / (3 / 2 : ℝ) ^ m)
                  = ((m.factorial : ℝ)⁻¹ * (m.factorial : ℝ)) *
                    ((1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2)) *
                    ((9 / 8 : ℝ) ^ m / (3 / 2 : ℝ) ^ m) := by ring
                _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ m) := by
                    rw [inv_mul_cancel₀ hne, one_mul, hdiv]
    have hshift : Summable (fun m : ℕ => c (m + M)) := (summable_nat_add_iff M).mpr hTaylor'.summable
    have hgeom_sum : Summable (fun m : ℕ => (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M))) := by
      have h1 : Summable (fun m : ℕ => (3 / 4 : ℝ) ^ m) := summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have h2 := (summable_nat_add_iff M).mpr h1
      exact h2.mul_left _
    calc ‖∑' m : ℕ, c (m + M)‖
        ≤ ∑' m : ℕ, ‖c (m + M)‖ := norm_tsum_le_tsum_norm hshift.norm
      _ ≤ ∑' m : ℕ, (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ (m + M)) :=
          hshift.norm.tsum_le_tsum (fun m => hcoeff (m + M)) hgeom_sum
      _ = (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M * ∑' m : ℕ, (3 / 4 : ℝ) ^ m) := by
          simp_rw [pow_add, mul_comm ((3 / 4 : ℝ) ^ _ : ℝ) ((3 / 4 : ℝ) ^ M), ← mul_assoc, tsum_mul_left]
      _ = 4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M) := by
          rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
  -- Combine head and tail with G β = Fβ - lam / (β - 1) = Fβ + lam / (1 - β)
  have hGβ_re : (G (β : ℂ)).re = Fβ + lam / (1 - β) := by
    have hβne : (β : ℂ) ≠ 1 := by exact_mod_cast hβu.ne
    rw [hG_ne (β : ℂ) hβne, sub_re, hlam_eq]
    have hdiv : ((lam : ℂ) / ((β : ℂ) - 1)).re = -(lam / (1 - β)) := by
      rw [show (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) by push_cast; rfl, ← ofReal_div, ofReal_re]
      have : β - 1 = -(1 - β) := by ring
      rw [this, div_neg]
    dsimp only [Fβ]; linarith
  have hre_split : (G (β : ℂ)).re = (∑ m ∈ Finset.range M, c m).re + (∑' m : ℕ, c (m + M)).re := by
    rw [hsplit, add_re]
  have htail_re : -(4 * (1331 * C₀ + 54) * ((q₁ * q₂ : ℝ) ^ 2) * ((3 / 4 : ℝ) ^ M)) ≤
      (∑' m : ℕ, c (m + M)).re := by
    have := (abs_le.mp ((Complex.abs_re_le_norm _).trans htail_le)).1
    linarith
  have hcancel : lam * ((2 - β) ^ M - 1) / (1 - β) + lam / (1 - β) = lam * (2 - β) ^ M / (1 - β) := by
    have h1β : (1 - β : ℝ) ≠ 0 := by linarith
    field_simp; ring
  linarith

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  obtain ⟨C₁, hC₁, hE⟩ := OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.estermann_ineq
  exact ⟨C₁, hC₁, fun q₁ q₂ _ _ χ₁ χ₂ h1 h2 h3 h4 h5 β hb hb' M hM =>
    hE χ₁ χ₂ h1 h2 h3 h4 h5 β hb hb' M hM⟩
