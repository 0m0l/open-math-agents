import OMAReductions.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Piecewise
import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-!
The square cutoff is recovered from a sharp norm count by Dirichlet convolution.
For the sharp Perron inversion, take the difference of the linear Riesz means
at consecutive integers. This retains the endpoint exactly. The difference
kernel has both first- and second-order decay in height, and interpolation
allows a subpower growth bound to be used on the displaced line.

The remaining inputs are a normal-field reciprocal, the Aramata–Brauer
quotient, and the large-height reciprocal estimate. The classical growth
statement is Fujisawa–Minamide, Lemma 2.6, https://arxiv.org/abs/1212.4348.
-/

namespace OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset Filter MeasureTheory Set Asymptotics NumberField
open scoped Topology Interval FourierTransform NumberField

/-- A holomorphic zeta quotient for the normal closure transfers the reciprocal
germ to the base field. -/
private theorem reciprocal_of_galois_and_quotients
    (hGal : ∀ (L : Type) [Field L] [NumberField L], IsGalois ℚ L →
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} ∧
        ∀ s : ℂ, 1 < s.re → F s * dedekindZeta L s = 1)
    (hQuot : ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
      [Algebra K L], IsGalois K L →
      ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
        ∀ s : ℂ, 1 < s.re → Q s * dedekindZeta K s = dedekindZeta L s)
    (K : Type) [Field K] [NumberField K] :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s * dedekindZeta K s = 1 := by
  have : Algebra.IsAlgebraic ℚ K := NumberField.isAlgebraic K
  have : IsAlgClosure ℚ (AlgebraicClosure K) :=
    { isAlgebraic := Algebra.IsAlgebraic.trans ℚ K (AlgebraicClosure K),
      isAlgClosed := inferInstance }
  let L := IntermediateField.normalClosure ℚ K (AlgebraicClosure K)
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  have hL : IsGalois ℚ L := IsGalois.normalClosure ℚ K (AlgebraicClosure K)
  have hrel : IsGalois K L := IsGalois.tower_top_of_isGalois ℚ K L
  obtain ⟨F, hF, hFz⟩ := hGal L hL
  obtain ⟨Q, hQ, hQz⟩ := hQuot K L hrel
  refine ⟨fun s => F s * Q s, hF.mul hQ.differentiableOn, fun s hs => ?_⟩
  rw [mul_assoc, hQz s hs, hFz s hs]

/-- A large-height estimate on one fixed closed strip extends to all heights. -/
private theorem strip_growth_of_large_height {F : ℂ → ℂ}
    (hF : ContinuousOn F {s | (1 / 2 : ℝ) < s.re}) {b d : ℝ} (hb : 1 / 2 < b)
    (hd : 0 ≤ d) {C T : ℝ}
    (h : ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → T ≤ |s.im| → ‖F s‖ ≤ C * (1 + |s.im|) ^ d) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → ‖F s‖ ≤ M * (1 + |s.im|) ^ d := by
  let S := Set.Icc b 2 ×ℂ Set.Icc (-T) T
  have hS : IsCompact S := isCompact_Icc.reProdIm isCompact_Icc
  have hsub : S ⊆ {s : ℂ | (1 / 2 : ℝ) < s.re} :=
    fun _ hs => hb.trans_le (mem_reProdIm.mp hs).1.1
  obtain ⟨D, hD⟩ := hS.exists_bound_of_continuousOn (hF.mono hsub)
  let M := max 0 (max D C)
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨M, hM, fun s hs hs' => ?_⟩
  have hMC : C ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hMD : D ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  by_cases ht : T ≤ |s.im|
  · exact (h s hs hs' ht).trans (mul_le_mul_of_nonneg_right hMC (by positivity))
  · have ht' : |s.im| ≤ T := (lt_of_not_ge ht).le
    have him : s.im ∈ Set.Icc (-T) T := abs_le.mp ht'
    have hsS : s ∈ S := mem_reProdIm.mpr ⟨⟨hs, hs'⟩, him⟩
    refine (hD s hsS).trans (hMD.trans ?_)
    have hone : (1 : ℝ) ≤ (1 + |s.im|) ^ d :=
      Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) hd
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hone hM

-- Ideal-counting argument from the pinned Dedekind zeta residue calculation, Xavier Roblot.
private theorem summable_ideal_count (K : Type) [Field K] [NumberField K]
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ)) s := by
  let c (n : ℕ) := Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n}
  have hlim : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n, (c k : ℝ)) / n)
      atTop (𝓝 (dedekindZeta_residue K)) := by
    refine ((Ideal.tendsto_norm_le_div_atTop₀ K).comp tendsto_natCast_atTop_atTop).congr fun n => ?_
    simp only [Function.comp_apply, Nat.cast_le, c, ← Nat.cast_sum]
    congr
    rw [← add_left_inj 1, ← Ideal.card_norm_le_eq_card_norm_le_add_one,
      show Finset.Icc 1 n = Finset.Ioc 0 n from Icc_succ_left_eq_Ioc _ _,
      show 1 = Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = 0} by simp [Ideal.absNorm_eq_zero_iff],
      Finset.sum_Ioc_add_eq_sum_Icc (n.zero_le),
      ← Finset.card_preimage_eq_sum_card_image_eq (fun k _ => Ideal.finite_setOfPred_absNorm_eq k)]
    simp [Set.coe_eq_subtype]
  have h := LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n => (c n : ℝ))
    (isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (by simpa using hlim))
    (fun _ => Nat.cast_nonneg _) zero_le_one hs
  simpa [c] using h

private theorem series_inverse_of_convolution (a c : ℕ → ℂ)
    (f z : ArithmeticFunction ℂ) (hf : ∀ {n}, n ≠ 0 → f n = a n)
    (hz : ∀ {n}, n ≠ 0 → z n = c n) (hInv : f * z = 1) (s : ℂ)
    (hA : LSeriesSummable a s) (hC : LSeriesSummable c s) :
    LSeries a s * LSeries c s = 1 := by
  rw [← LSeries_congr hf s, ← LSeries_congr hz s,
    ← ArithmeticFunction.LSeries_mul' ((LSeriesSummable_congr s hf).mpr hA) ((LSeriesSummable_congr s hz).mpr hC),
    hInv, ArithmeticFunction.one_eq_delta, LSeries_delta, Pi.one_apply]

/-- The two equivalent coefficient normalizations agree on the absolute-convergence half-plane. -/
private theorem inverse_germ_eq_series (K : Type) [Field K] [NumberField K] (a : ℕ → ℂ)
    (f z : ArithmeticFunction ℂ) (hf : ∀ {n}, n ≠ 0 → f n = a n)
    (hz : ∀ {n}, n ≠ 0 → z n = (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = n} : ℂ))
    (hInv : f * z = 1)
    (hTotal : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop] fun n => (n : ℝ))
    {F : ℂ → ℂ} (hF : ∀ s : ℂ, 1 < s.re → F s * dedekindZeta K s = 1)
    (s : ℂ) (hs : 1 < s.re) :
    LSeriesSummable a s ∧ F s = LSeries a s := by
  have ha : LSeriesSummable a s :=
    LSeriesSummable_of_sum_norm_bigO (r := (1 : ℝ)) (by simpa using hTotal) zero_le_one hs
  have hi : LSeries a s * dedekindZeta K s = 1 :=
    series_inverse_of_convolution a _ f z hf hz hInv s ha (summable_ideal_count K hs)
  have hn : dedekindZeta K s ≠ 0 := by
    intro h
    simp [h] at hi
  exact ⟨ha, mul_right_cancel₀ hn ((hF s hs).trans hi.symm)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b4f4fe7b08/proofs/ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H1.lean
private theorem checked_convolution_inverse :
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.H1 := by
  classical
  intro K _ _ P N a f z
  let pr (S : Finset P) : Ideal (𝓞 K) := ∏ p ∈ S, p.1

  have norm_pr (S : Finset P) : Ideal.absNorm (pr S) = N S := by
    simp [pr, N, map_prod]

  have pr_ne_bot (S : Finset P) : pr S ≠ ⊥ := by
    intro h
    have h0 : (∏ p ∈ S, p.1) = 0 := h
    obtain ⟨p, _, hp⟩ := Finset.prod_eq_zero_iff.mp h0
    exact p.2.2 hp

  have maximal (p : P) : p.1.IsMaximal :=
    Ideal.IsPrime.isMaximal_of_ne_bot p.2.1 p.2.2

  have pr_dvd_iff (S : Finset P) (I : Ideal (𝓞 K)) :
      pr S ∣ I ↔ ∀ p ∈ S, p.1 ∣ I := by
    constructor
    · intro h p hp
      exact (Finset.dvd_prod_of_mem (fun q : P => q.1) hp).trans h
    · intro h
      apply Finset.prod_dvd_of_coprime _ h
      intro p _ q _ hpq
      have := maximal p
      have := maximal q
      exact Ideal.isCoprime_of_isMaximal (fun e => hpq (Subtype.ext e))

  have norm_le_of_dvd (p : P) (I : Ideal (𝓞 K)) (n : ℕ) (hn : n ≠ 0)
      (hI : Ideal.absNorm I = n) (h : p.1 ∣ I) : Ideal.absNorm p.1 ≤ n := by
    apply Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
    rw [← hI]
    exact Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd h)

  have finP (n : ℕ) : {p : P | Ideal.absNorm p.1 ≤ n}.Finite :=
    (Ideal.finite_setOfPred_absNorm_le n).preimage Subtype.val_injective.injOn

  let Q (n : ℕ) : Finset P := (finP n).toFinset

  have mem_Q (n : ℕ) (p : P) : p ∈ Q n ↔ Ideal.absNorm p.1 ≤ n := by
    simp [Q]

  let IdN (e : ℕ) : Finset (Ideal (𝓞 K)) :=
    (Ideal.finite_setOfPred_absNorm_eq e).toFinset

  have mem_IdN (e : ℕ) (I : Ideal (𝓞 K)) : I ∈ IdN e ↔ Ideal.absNorm I = e := by
    simp [IdN]

  have card_IdN (e : ℕ) :
      Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = e} = (IdN e).card := by
    dsimp only [IdN]
    rw [← Set.ncard_eq_toFinset_card _ (Ideal.finite_setOfPred_absNorm_eq e),
      ← Nat.card_coe_set_eq]
    rfl

  have subset_Q (S : Finset P) (d n : ℕ) (hd : N S = d) (hd0 : d ≠ 0) (hdn : d ≤ n) :
      S ⊆ Q n := by
    intro p hp
    rw [mem_Q]
    have : Ideal.absNorm p.1 ∣ N S := Finset.dvd_prod_of_mem (fun q : P => Ideal.absNorm q.1) hp
    rw [hd] at this
    exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) this).trans hdn

  have a_eq (d n : ℕ) (hd0 : d ≠ 0) (hdn : d ≤ n) :
      (∑' S : (N) ⁻¹' {d}, (-1 : ℂ)^S.1.card) =
        ∑ S ∈ (Q n).powerset.filter (fun S => N S = d), (-1 : ℂ)^S.card := by
    classical
    have hs : (N) ⁻¹' {d} = ↑((Q n).powerset.filter (fun S => N S = d)) := by
      ext S
      simp only [Set.mem_preimage, Set.mem_singleton_iff, coe_filter, Finset.mem_powerset,
        Set.mem_ofPred_eq]
      exact ⟨fun h => ⟨subset_Q S d n h hd0 hdn, h⟩, fun h => h.2⟩
    rw [hs, Finset.tsum_subtype' _ (fun S : Finset P => (-1 : ℂ)^S.card)]


  have filter_empty_iff (n : ℕ) (hn : n ≠ 0) (I : Ideal (𝓞 K)) (hI : Ideal.absNorm I = n) :
      (Q n).filter (fun p => p.1 ∣ I) = ∅ ↔ I = ⊤ := by
    classical
    constructor
    · intro h
      by_contra hne
      obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal I hne
      have hI0 : I ≠ ⊥ := by
        intro e
        rw [e, Ideal.absNorm_bot] at hI
        exact hn hI.symm
      have hM0 : M ≠ ⊥ := fun e => hI0 (le_bot_iff.mp (e ▸ hIM))
      let p : P := ⟨M, hM.isPrime, hM0⟩
      have hdvd : p.1 ∣ I := Ideal.dvd_iff_le.mpr hIM
      have hp : p ∈ (Q n).filter (fun p => p.1 ∣ I) := by
        rw [mem_filter, mem_Q]
        exact ⟨norm_le_of_dvd p I n hn hI hdvd, hdvd⟩
      rw [h] at hp
      exact absurd hp (Finset.notMem_empty _)
    · intro h
      rw [Finset.filter_eq_empty_iff]
      intro p _ hp
      rw [h] at hp
      exact p.2.1.ne_top (top_le_iff.mp (Ideal.le_of_dvd hp))

  have conv (n : ℕ) (hn : n ≠ 0) :
      ∑ x ∈ n.divisorsAntidiagonal,
        (∑ S ∈ (Q n).powerset.filter (fun S => N S = x.1), (-1 : ℂ)^S.card) *
          ((IdN x.2).card : ℂ) = if n = 1 then 1 else 0 := by
    classical
    calc _ = ∑ y ∈ (n.divisorsAntidiagonal).sigma (fun x =>
            ((Q n).powerset.filter (fun S => N S = x.1)) ×ˢ IdN x.2),
            (-1 : ℂ)^y.2.1.card := by
          rw [Finset.sum_sigma]
          apply sum_congr rfl
          intro x _
          rw [Finset.sum_product, Finset.sum_mul]
          apply sum_congr rfl
          intro S _
          simp [Finset.sum_const, mul_comm]
      _ = ∑ y ∈ (IdN n).sigma (fun I => ((Q n).filter (fun p => p.1 ∣ I)).powerset),
            (-1 : ℂ)^y.2.card := by
          apply Finset.sum_bij
            (fun y _ => (⟨pr y.2.1 * y.2.2, y.2.1⟩ : Σ _ : Ideal (𝓞 K), Finset P))
          · rintro ⟨x, S, J⟩ hy
            simp only [mem_sigma, mem_product, mem_filter, Finset.mem_powerset, Finset.subset_iff, Nat.mem_divisorsAntidiagonal,
              mem_IdN] at hy ⊢
            refine ⟨?_, fun p hp => ⟨hy.2.1.1 hp, ?_⟩⟩
            · rw [map_mul, norm_pr, hy.2.1.2, hy.2.2, hy.1.1]
            · exact (Finset.dvd_prod_of_mem (fun q : P => q.1) hp).trans (dvd_mul_right _ _)
          · rintro ⟨x, S, J⟩ hy ⟨x', S', J'⟩ hy' e
            simp only [mem_sigma, mem_product, mem_filter, Finset.mem_powerset, Finset.subset_iff, Nat.mem_divisorsAntidiagonal,
              mem_IdN] at hy hy'
            simp only [Sigma.mk.injEq, heq_eq_eq] at e
            obtain ⟨e1, rfl⟩ := e
            have hJ : J = J' := mul_left_cancel₀ (pr_ne_bot S) e1
            subst hJ
            have hx : x = x' := Prod.ext (hy.2.1.2.symm.trans hy'.2.1.2) (hy.2.2.symm.trans hy'.2.2)
            subst hx
            rfl
          · rintro ⟨I, S⟩ hy
            simp only [mem_sigma, mem_filter, Finset.mem_powerset, Finset.subset_iff, mem_IdN] at hy
            have hd : pr S ∣ I := (pr_dvd_iff S I).mpr (fun p hp => (hy.2 hp).2)
            obtain ⟨J, hJ⟩ := hd
            refine ⟨⟨(N S, Ideal.absNorm J), S, J⟩, ?_, ?_⟩
            · simp only [mem_sigma, mem_product, mem_filter, Finset.mem_powerset, Finset.subset_iff,
                Nat.mem_divisorsAntidiagonal, mem_IdN]
              refine ⟨⟨?_, hn⟩, ⟨fun p hp => (hy.2 hp).1, trivial⟩, trivial⟩
              rw [← norm_pr, ← map_mul, ← hJ, hy.1]
            · simp [hJ]
          · intro y _
            rfl
      _ = ∑ I ∈ IdN n, if I = ⊤ then (1 : ℂ) else 0 := by
          rw [Finset.sum_sigma]
          apply sum_congr rfl
          intro I hI
          rw [mem_IdN] at hI
          have h := Finset.sum_powerset_neg_one_pow_card (x := (Q n).filter (fun p => p.1 ∣ I))
          have hc : (∑ S ∈ ((Q n).filter (fun p => p.1 ∣ I)).powerset, (-1 : ℂ)^S.card) =
              ((∑ S ∈ ((Q n).filter (fun p => p.1 ∣ I)).powerset, (-1 : ℤ)^S.card : ℤ) : ℂ) := by
            push_cast; rfl
          rw [hc, h]
          have he := filter_empty_iff n hn I hI
          by_cases hT : I = ⊤
          · rw [if_pos (he.mpr hT), if_pos hT]; simp
          · rw [if_neg (fun h' => hT (he.mp h')), if_neg hT]; simp
      _ = if n = 1 then 1 else 0 := by
          rw [Finset.sum_ite_eq']
          simp only [mem_IdN, Ideal.absNorm_top]
          by_cases h : n = 1
          · simp [h]
          · simp [h, Ne.symm h]
  ext n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply,
    ← conv n hn.ne']
  apply Finset.sum_congr rfl
  intro x hx
  obtain ⟨hx1, hx0⟩ := Nat.mem_divisorsAntidiagonal.mp hx
  have h1 : x.1 ≠ 0 := fun e => hx0 (by rw [← hx1, e, zero_mul])
  have h2 : x.2 ≠ 0 := fun e => hx0 (by rw [← hx1, e, mul_zero])
  have hle : x.1 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hx0) ⟨x.2, hx1.symm⟩
  show (if x.1 = 0 then 0 else a x.1) *
    (if x.2 = 0 then 0 else (Nat.card {I : Ideal (𝓞 K) // Ideal.absNorm I = x.2} : ℂ)) = _
  rw [if_neg h1, if_neg h2, card_IdN]
  congr 1
  exact a_eq x.1 n h1 hle

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ERH.extended_riemann_hypothesis.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean
private lemma sum_mul_Icc (f g : ArithmeticFunction ℂ) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (f * g) k =
      ∑ x ∈ Finset.Icc 1 N, f x * ∑ y ∈ Finset.Icc 1 (N / x), g y := by
  have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 N : Set ℕ) Nat.divisorsAntidiagonal := by
    intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun p hp₁ hp₂ => hne ?_
    exact (Nat.mem_divisorsAntidiagonal.mp hp₁).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hp₂).1
  have hset : (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal =
      ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨k, ⟨_, hkN⟩, hxy, hk0⟩
      have hx0 : x ≠ 0 := fun h => hk0 (by rw [← hxy, h, zero_mul])
      have hy0 : y ≠ 0 := fun h => hk0 (by rw [← hxy, h, mul_zero])
      have hxle : x ≤ k := by rw [← hxy]; exact Nat.le_mul_of_pos_right x (Nat.pos_of_ne_zero hy0)
      have hyle : y ≤ k := by rw [← hxy]; exact Nat.le_mul_of_pos_left y (Nat.pos_of_ne_zero hx0)
      exact ⟨⟨⟨Nat.pos_of_ne_zero hx0, hxle.trans hkN⟩,
        ⟨Nat.pos_of_ne_zero hy0, hyle.trans hkN⟩⟩, hxy.le.trans hkN⟩
    · rintro ⟨⟨⟨hx1, _⟩, ⟨hy1, _⟩⟩, hxy⟩
      have hpos : 0 < x * y := Nat.mul_pos hx1 hy1
      exact ⟨x * y, ⟨hpos, hxy⟩, rfl, hpos.ne'⟩
  calc
    ∑ k ∈ Finset.Icc 1 N, (f * g) k
        = ∑ k ∈ Finset.Icc 1 N, ∑ p ∈ k.divisorsAntidiagonal, f p.1 * g p.2 := by
          simp_rw [ArithmeticFunction.mul_apply]
    _ = ∑ p ∈ (Finset.Icc 1 N).biUnion Nat.divisorsAntidiagonal, f p.1 * g p.2 :=
          (Finset.sum_biUnion hdisj).symm
    _ = ∑ p ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter (fun p => p.1 * p.2 ≤ N),
          f p.1 * g p.2 := by rw [hset]
    _ = ∑ p ∈ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N),
          if p.1 * p.2 ≤ N then f p.1 * g p.2 else 0 := by rw [Finset.sum_filter]
    _ = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ Finset.Icc 1 N,
          if x * y ≤ N then f x * g y else 0 := Finset.sum_product _ _ _
    _ = ∑ x ∈ Finset.Icc 1 N, ∑ y ∈ (Finset.Icc 1 N).filter (fun y => x * y ≤ N),
          f x * g y := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ x ∈ Finset.Icc 1 N, f x * ∑ y ∈ Finset.Icc 1 (N / x), g y := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
          have hfilt : (Finset.Icc 1 N).filter (fun y => x * y ≤ N) = Finset.Icc 1 (N / x) := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨⟨hy1, _⟩, hxy⟩
              exact ⟨hy1, (Nat.le_div_iff_mul_le hx1).mpr (by rw [mul_comm]; exact hxy)⟩
            · rintro ⟨hy1, hyd⟩
              exact ⟨⟨hy1, hyd.trans (Nat.div_le_self N x)⟩,
                by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hx1).mp hyd⟩
          rw [hfilt, Finset.mul_sum]

private theorem checked_hyperbola :
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro b z m hsupp
  have hm2 : m ≤ m ^ 2 := by cases m <;> nlinarith
  have hshrink : ∀ (N : ℕ) (_ : m ≤ N) (F : ℕ → ℂ),
      ∑ x ∈ Finset.Icc 1 N, b x * F x = ∑ x ∈ Finset.Icc 1 m, b x * F x := by
    intro N hN F
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun x hx hxm => ?_
    have hlt : m < x := by
      simp only [Finset.mem_Icc] at hx hxm
      omega
    rw [hsupp x hlt, zero_mul]
  rw [mul_assoc, sum_mul_Icc b (b * z) (m ^ 2), hshrink (m ^ 2) hm2]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp hx).1
  have hxm : x ≤ m := (Finset.mem_Icc.mp hx).2
  have hdiv : m ≤ m ^ 2 / x :=
    (Nat.le_div_iff_mul_le hx1).mpr (by rw [sq]; exact Nat.mul_le_mul_left m hxm)
  rw [sum_mul_Icc b z (m ^ 2 / x), hshrink (m ^ 2 / x) hdiv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Nat.div_div_eq_div_mul, ← mul_assoc]

set_option maxHeartbeats 4000000 in
theorem sharp_count_bigO (a : ℕ → ℂ) (ha : LSeriesSummable a (2 : ℂ)) (F : ℂ → ℂ)
    (hF : DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re})
    (hAgree : ∀ s : ℂ, 1 < s.re → F s = LSeries a s)
    (hGrowth : ∀ b : ℝ, 1 / 2 < b → b < 1 → ∀ d : ℝ, 0 < d →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
        ‖F s‖ ≤ C * (1 + |s.im|) ^ d)
    {r : ℝ} (hr : 1 / 2 < r) (hr₁ : r < 1) :
    (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n) =O[atTop] (fun N : ℕ => (N : ℝ) ^ r) := by
  /- The unnormalized linear Riesz mean at an integer. -/
  let rampCount (a : ℕ → ℂ) (N : ℕ) : ℂ :=
    ∑ n ∈ Finset.Icc 1 N, a n * ((N : ℂ) - n)

  /- Adjacent integer endpoints recover the inclusive sharp sum with no error term. -/
  have rampCount_succ_sub (a : ℕ → ℂ) (N : ℕ) :
      rampCount a (N + 1) - rampCount a N = ∑ n ∈ Finset.Icc 1 N, a n := by
    have hinsert : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    dsimp only [rampCount]
    rw [hinsert, sum_insert (by simp)]
    simp only [sub_self, mul_zero, zero_add, Nat.cast_add, Nat.cast_one, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    ring

  /- The kernel for the difference of two adjacent linear Riesz means. -/
  let kernel (x : ℝ) (s : ℂ) : ℂ :=
    (((x + 1 : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)) / (s * (s + 1))

  have norm_line_lower {b : ℝ} (hb : 0 < b) {s : ℂ} (hs : b ≤ s.re) :
      1 + |s.im| ≤ (1 + b⁻¹) * ‖s‖ := by
    have hre := hs.trans (re_le_norm s)
    have hreal : (1 : ℝ) ≤ b⁻¹ * ‖s‖ := by
      exact (le_div_iff₀ hb).2 (by simpa) |>.trans_eq (by rw [div_eq_inv_mul])
    rw [add_mul, one_mul]
    linarith only [abs_im_le_norm s, hreal]

  have kernel_eq_intervalIntegral {x : ℝ} (hx : 0 < x) {s : ℂ}
      (hs : 0 < s.re) : kernel x s = (∫ u in x..x+1, (u : ℂ) ^ s) / s := by
    have hab : x ≤ x + 1 := by linarith
    have hS : s + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [add_re, one_re, zero_re] at h'
      linarith
    have hd (u : ℝ) (hu : u ∈ uIcc x (x + 1)) :
        HasDerivAt (fun u : ℝ => (u : ℂ) ^ (s + 1)) ((s + 1) * (u : ℂ) ^ s) u := by
      rw [uIcc_of_le hab] at hu
      have hu0 : u ≠ 0 := (hx.trans_le hu.1).ne'
      simpa only [add_sub_cancel_right] using hasDerivAt_ofReal_cpow_const hu0 hS
    have hc : ContinuousOn (fun u : ℝ => (s + 1) * (u : ℂ) ^ s) (uIcc x (x + 1)) := by
      rw [uIcc_of_le hab]
      apply continuousOn_const.mul
      exact continuousOn_of_forall_continuousAt fun u hu =>
        continuousAt_ofReal_cpow_const _ _ (Or.inr (hx.trans_le hu.1).ne')
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    rw [intervalIntegral.integral_const_mul] at hFTC
    dsimp only [kernel]
    rw [← hFTC]
    have hs0 : s ≠ 0 := by
      intro h
      simp [h] at hs
    field_simp

  have norm_kernel_linear {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
      ‖kernel x s‖ ≤ (x + 1) ^ s.re / ‖s‖ := by
    rw [kernel_eq_intervalIntegral hx hs, norm_div]
    apply div_le_div_of_nonneg_right _ (norm_nonneg _)
    have hab : x ≤ x + 1 := by linarith
    have hI : ∀ u ∈ uIoc x (x + 1), ‖(u : ℂ) ^ s‖ ≤ (x + 1) ^ s.re := by
      rw [uIoc_of_le hab]
      intro u hu
      rw [norm_cpow_eq_rpow_re_of_pos (hx.trans hu.1)]
      exact Real.rpow_le_rpow (hx.trans hu.1).le hu.2 hs.le
    have h := intervalIntegral.norm_integral_le_of_norm_le_const hI
    simpa only [show x + 1 - x = 1 by ring, abs_one, mul_one] using h

  have norm_kernel_quadratic {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
      ‖kernel x s‖ ≤ 2 * (x + 1) ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) := by
    have hx1 : 0 < x + 1 := by positivity
    dsimp only [kernel]
    rw [norm_div, norm_mul]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    calc
      _ ≤ ‖((x + 1 : ℝ) : ℂ) ^ (s + 1)‖ + ‖(x : ℂ) ^ (s + 1)‖ := norm_sub_le _ _
      _ ≤ 2 * (x + 1) ^ (s.re + 1) := by
        rw [norm_cpow_eq_rpow_re_of_pos hx1, norm_cpow_eq_rpow_re_of_pos hx, add_re, one_re]
        have h := Real.rpow_le_rpow hx.le (show x ≤ x + 1 by linarith)
          (show 0 ≤ s.re + 1 by linarith)
        linarith only [h]

  have min_one_le_rpow {z e : ℝ} (hz : 0 < z) (he : 0 ≤ e) (he' : e ≤ 1) :
      min 1 z ≤ z ^ e := by
    rcases le_total z 1 with h | h
    · rw [min_eq_right h]
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hz h he'
    · rw [min_eq_left h]
      exact Real.one_le_rpow h he

  /- The two kernel bounds interpolate to an integrable majorant with arbitrarily small power
  loss in the endpoint. This makes adjacent endpoints suitable for a contour argument. -/
  have norm_kernel_rpow {x b : ℝ} (hx : 0 < x) (hb : 0 < b) {s : ℂ}
      (hs : b ≤ s.re) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1) :
      ‖kernel x s‖ ≤
        (2 * (1 + b⁻¹) ^ 2) * (x + 1) ^ (s.re + e) * (1 + |s.im|) ^ (-1 - e) := by
    let D : ℝ := 1 + b⁻¹
    let y : ℝ := 1 + |s.im|
    let X : ℝ := x + 1
    have hD : 1 ≤ D := le_add_of_nonneg_right (inv_nonneg.mpr hb.le)
    have hD0 : 0 < D := zero_lt_one.trans_le hD
    have hy : 0 < y := by dsimp [y]; positivity
    have hX : 0 < X := by dsimp [X]; positivity
    have hs' : 0 < s.re := hb.trans_le hs
    have hs0 : 0 < ‖s‖ := hs'.trans_le (re_le_norm s)
    have hs10 : 0 < ‖s + 1‖ := by
      have h : 0 < (s + 1).re := by rw [add_re, one_re]; linarith
      exact h.trans_le (re_le_norm _)
    have hy1 : y ≤ D * ‖s‖ := norm_line_lower hb hs
    have hy2 : y ≤ D * ‖s + 1‖ := by
      have h := norm_line_lower (s := s + 1) hb (by rw [add_re, one_re]; linarith)
      simpa only [add_im, one_im, add_zero] using h
    have hinv1 : ‖s‖⁻¹ ≤ D / y := by
      apply (le_div_iff₀ hy).2
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hs0).2 hy1
    have hinv2 : ‖s + 1‖⁻¹ ≤ D / y := by
      apply (le_div_iff₀ hy).2
      rw [inv_mul_eq_div]
      exact (div_le_iff₀ hs10).2 hy2
    let C : ℝ := 2 * D ^ 2
    let B : ℝ := C * X ^ s.re / y
    have hC : D ≤ C := by
      dsimp [C]
      nlinarith only [hD, sq_nonneg (D - 1)]
    have hB : 0 ≤ B := by dsimp [B,C]; positivity
    have hlow : ‖kernel x s‖ ≤ B := by
      refine (norm_kernel_linear hx hs').trans ?_
      change X ^ s.re / ‖s‖ ≤ C * X ^ s.re / y
      calc
        _ ≤ X ^ s.re * (D / y) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left hinv1 (by positivity)
        _ ≤ _ := by
          simp only [← mul_div_assoc, mul_comm (X ^ s.re) D]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) hy.le
    have hhigh : ‖kernel x s‖ ≤ B * (X / y) := by
      refine (norm_kernel_quadratic hx hs').trans ?_
      change 2 * X ^ (s.re + 1) / (‖s‖ * ‖s + 1‖) ≤ B * (X / y)
      calc
        _ ≤ 2 * X ^ (s.re + 1) * ((D / y) * (D / y)) := by
          rw [div_eq_mul_inv, mul_inv]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul hinv1 hinv2 (by positivity) (by positivity)) (by positivity)
        _ = _ := by dsimp [B,C]; rw [Real.rpow_add hX, Real.rpow_one]; ring
    calc
      _ ≤ min B (B * (X / y)) := le_min hlow hhigh
      _ = B * min 1 (X / y) := by
        rcases le_total (X / y) 1 with h | h
        · rw [min_eq_right h, min_eq_right (by simpa using mul_le_mul_of_nonneg_left h hB)]
        · rw [min_eq_left h, min_eq_left (by simpa using mul_le_mul_of_nonneg_left h hB), mul_one]
      _ ≤ B * (X / y) ^ e := mul_le_mul_of_nonneg_left (min_one_le_rpow (div_pos hX hy) he he') hB
      _ = _ := by
        change (C * X ^ s.re / y) * (X / y) ^ e =
          C * X ^ (s.re + e) * y ^ (-1-e)
        rw [Real.div_rpow hX.le hy.le, Real.rpow_add hX,
          show -1 - e = -1 + -e by ring, Real.rpow_add hy]
        simp only [Real.rpow_neg hy.le, Real.rpow_one]
        ring

  let line (c t : ℝ) : ℂ :=
    (c : ℂ) + ((2 * Real.pi * t : ℝ) : ℂ) * I

  have line_re (c t : ℝ) : (line c t).re = c := by simp [line, mul_re]

  have line_im (c t : ℝ) : (line c t).im = 2 * Real.pi * t := by simp [line, mul_im]

  let dampedRamp (u : ℝ) : ℂ :=
    (Ioi (0 : ℝ)).indicator (fun v : ℝ => exp (-2 * (v : ℂ)) - exp (-3 * (v : ℂ))) u

  have continuous_dampedRamp : Continuous dampedRamp := by
    classical
    change Continuous ((Ioi (0 : ℝ)).piecewise
      (fun v : ℝ => exp (-2 * (v : ℂ)) - exp (-3 * (v : ℂ))) (fun _ => 0))
    apply Continuous.piecewise
    · intro u hu
      rw [frontier_Ioi, mem_singleton_iff] at hu
      simp [hu]
    · fun_prop
    · exact continuous_const

  have integrable_dampedRamp : Integrable dampedRamp := by
    dsimp only [dampedRamp]
    rw [integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_complex_Ioi (a := -2) (by norm_num [line_re]) 0).sub
      (integrableOn_exp_mul_complex_Ioi (a := -3) (by norm_num [line_re]) 0)

  have fourier_dampedRamp (t : ℝ) :
      𝓕 dampedRamp t = (line 2 t * (line 2 t + 1))⁻¹ := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have h : (fun u : ℝ => exp (↑(-2 * Real.pi * u * t) * I) • dampedRamp u) =
        (Ioi (0 : ℝ)).indicator
          (fun u : ℝ => exp (-(line 2 t) * (u : ℂ)) - exp (-(line 2 t + 1) * (u : ℂ))) := by
      ext u
      by_cases hu : u ∈ Ioi (0 : ℝ)
      · simp only [dampedRamp, indicator_of_mem hu, smul_eq_mul, mul_sub, ← exp_add]
        congr 1 <;> congr 1 <;> unfold line <;> push_cast <;> ring
      · simp [dampedRamp, indicator_of_notMem hu]
    rw [h, integral_indicator measurableSet_Ioi]
    have ha : (-(line 2 t)).re < 0 := by norm_num [line_re]
    have hb : (-(line 2 t + 1)).re < 0 := by norm_num [line_re]
    rw [integral_sub (integrableOn_exp_mul_complex_Ioi ha 0) (integrableOn_exp_mul_complex_Ioi hb 0),
      integral_exp_mul_complex_Ioi ha 0, integral_exp_mul_complex_Ioi hb 0]
    simp only [ofReal_zero, mul_zero, exp_zero, div_neg]
    have hz : line 2 t ≠ 0 := by
      intro hz
      have he := congrArg Complex.re hz
      norm_num [line_re] at he
    have hz1 : line 2 t + 1 ≠ 0 := by
      intro hz
      have he := congrArg Complex.re hz
      norm_num [line_re] at he
    field_simp
    ring

  have norm_denominator_inv (t : ℝ) :
      ‖(line 2 t * (line 2 t + 1))⁻¹‖ ≤ (1 + t ^ 2)⁻¹ := by
    let z : ℂ := line 2 t
    have hq : ‖z‖ ^ 2 = 2 ^ 2 + (2 * Real.pi * t) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      simp [z, pow_two, line_re, line_im]
    have hq1 : ‖z + 1‖ ^ 2 = 3 ^ 2 + (2 * Real.pi * t) ^ 2 := by
      rw [Complex.sq_norm, normSq_apply]
      norm_num [z, pow_two, line_re, line_im]
    have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    have ht : t ^ 2 ≤ (2 * Real.pi * t) ^ 2 := by
      rw [mul_pow]
      have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hπ 2
      simpa using mul_le_mul_of_nonneg_right h (sq_nonneg t)
    have hz : ‖z‖ ≤ ‖z + 1‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
      rw [hq, hq1]
      linarith
    have hden : (1 : ℝ) + t ^ 2 ≤ ‖z‖ * ‖z + 1‖ := by
      calc
        _ ≤ ‖z‖ ^ 2 := by rw [hq]; linarith
        _ ≤ _ := by rw [pow_two]; exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)
    rw [norm_inv, norm_mul]
    apply inv_anti₀ (by positivity) hden

  have integrable_inverse_denominator :
      Integrable (fun t : ℝ => (line 2 t * (line 2 t + 1))⁻¹) := by
    apply integrable_inv_one_add_sq.mono'
    · have h : Continuous (fun t : ℝ => (line 2 t * (line 2 t + 1))⁻¹) := by
        apply Continuous.inv₀
        · unfold line
          fun_prop
        · intro t
          apply mul_ne_zero
          · intro h
            have hr := congrArg Complex.re h
            norm_num [line_re] at hr
          · intro h
            have hr := congrArg Complex.re h
            norm_num [line_re] at hr
      exact h.aestronglyMeasurable
    · exact Filter.Eventually.of_forall norm_denominator_inv

  /- Fourier inversion of the damped linear ramp, with no discontinuity at its edge. -/
  have inverse_dampedRamp (u : ℝ) :
      dampedRamp u =
        ∫ t : ℝ, exp (((2 * Real.pi * t * u : ℝ) : ℂ) * I) /
          (line 2 t * (line 2 t + 1)) := by
    have hf : 𝓕 dampedRamp = fun t : ℝ => (line 2 t * (line 2 t + 1))⁻¹ :=
      funext fourier_dampedRamp
    have hEq := congrFun (continuous_dampedRamp.fourierInv_fourier_eq integrable_dampedRamp
      (hf.symm ▸ integrable_inverse_denominator)) u
    rw [← hEq, hf, Real.fourierInv_eq']
    simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul, div_eq_mul_inv]
    congr 1
    ext t
    congr 3
    ring

  have exp_log_pow {x : ℝ} (hx : 0 < x) (k : ℕ) :
      exp ((k : ℂ) * (Real.log x : ℂ)) = (x : ℂ) ^ k := by
    rw [Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log hx]

  have power_split {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (t : ℝ) :
      (x : ℂ) ^ (line 2 t + 1) / (y : ℂ) ^ line 2 t =
        (x : ℂ) ^ (3 : ℕ) / (y : ℂ) ^ (2 : ℕ) *
          exp (((2 * Real.pi * t * (Real.log x - Real.log y) : ℝ) : ℂ) * I) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'),
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr hy.ne'),
      ← ofReal_log hx.le, ← ofReal_log hy.le,
      ← exp_log_pow hx 3, ← exp_log_pow hy 2, ← exp_sub, ← exp_sub, ← exp_add]
    congr 1
    unfold line
    push_cast
    ring

  have dampedRamp_scale {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      ((x : ℂ) ^ (3 : ℕ) / (y : ℂ) ^ (2 : ℕ)) *
          dampedRamp (Real.log x - Real.log y) =
        if y ≤ x then (x : ℂ) - y else 0 := by
    by_cases h : y < x
    · have hu : 0 < Real.log x - Real.log y := sub_pos.mpr (Real.log_lt_log hy h)
      have hmem : Real.log x - Real.log y ∈ Ioi (0 : ℝ) := hu
      have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr hx.ne'
      have hy0 : (y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hy.ne'
      dsimp only [dampedRamp]
      rw [indicator_of_mem hmem, if_pos h.le]
      have hpow (k : ℕ) :
          exp (-(k : ℂ) * ((Real.log x - Real.log y : ℝ) : ℂ)) =
            (y : ℂ) ^ k / (x : ℂ) ^ k := by
        rw [← exp_log_pow hy k, ← exp_log_pow hx k, ← exp_sub]
        congr 1
        push_cast
        ring
      have h2 := hpow 2
      have h3 := hpow 3
      simp only [Nat.cast_ofNat] at h2 h3
      rw [h2, h3]
      field_simp
    · have hxle : x ≤ y := le_of_not_gt h
      have hmem : Real.log x - Real.log y ∉ Ioi (0 : ℝ) :=
        not_lt.mpr (sub_nonpos.mpr (Real.log_le_log hx hxle))
      dsimp only [dampedRamp]
      rw [indicator_of_notMem hmem, mul_zero]
      rcases lt_or_eq_of_le hxle with hlt | rfl
      · rw [if_neg (not_le_of_gt hlt)]
      · simp

  have line_ne_zero (t : ℝ) : line 2 t ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [line_re] at hh

  have line_add_one_ne_zero (t : ℝ) : line 2 t + 1 ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    norm_num [line_re] at hh

  have single_term_integral (a : ℕ → ℂ) {x : ℝ} (hx : 0 < x) (n : ℕ) :
      (∫ t : ℝ, (x : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1)) *
          LSeries.term a (line 2 t) n) =
        if 0 < n ∧ (n : ℝ) ≤ x then a n * ((x : ℂ) - n) else 0 := by
    by_cases hn : n = 0
    · simp [hn]
    have hn₀ := Nat.pos_of_ne_zero hn
    have hy : 0 < (n : ℝ) := by positivity
    let y : ℝ := (n : ℝ)
    let A : ℂ := a n * ((x : ℂ)^ (3 : ℕ) / (y : ℂ)^ (2 : ℕ))
    have hp (t : ℝ) :
        (x : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1)) *
            LSeries.term a (line 2 t) n =
          A * (exp (((2 * Real.pi * t * (Real.log x - Real.log y) : ℝ) : ℂ) * I) /
            (line 2 t * (line 2 t + 1))) := by
      rw [LSeries.term_of_ne_zero hn, ← ofReal_natCast]
      calc
        _ = a n * ((x : ℂ) ^ (line 2 t + 1) / (y : ℂ) ^ line 2 t) /
            (line 2 t * (line 2 t + 1)) := by simpa only [div_eq_mul_inv] using (by ring :
              (x : ℂ) ^ (line 2 t + 1) * (line 2 t * (line 2 t + 1))⁻¹ *
                  (a n * ((y : ℂ) ^ line 2 t)⁻¹) =
                a n * ((x : ℂ) ^ (line 2 t + 1) * ((y : ℂ) ^ line 2 t)⁻¹) *
                  (line 2 t * (line 2 t + 1))⁻¹)
        _ = _ := by rw [power_split hx hy]; simp only [A, div_eq_mul_inv]; ring
    calc
      _ = A * dampedRamp (Real.log x - Real.log y) := by
        simp_rw [hp]
        rw [integral_const_mul, ← inverse_dampedRamp]
      _ = _ := by
        unfold A
        rw [mul_assoc, dampedRamp_scale hx hy]
        by_cases h : (n : ℝ) ≤ x <;> simp [h, hn₀]

  /- Fourier inversion on the absolute-convergence line gives the linear Riesz mean. -/
  have initial_ramp_integral (a : ℕ → ℂ) (ha : LSeriesSummable a (2 : ℂ))
      (N : ℕ) (hN : 0 < N) :
      (∫ t : ℝ, ((N : ℝ) : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1)) *
          LSeries a (line 2 t)) =
        ∑ n ∈ Finset.Icc 1 N, a n * ((N : ℂ) - n) := by
    let x : ℝ := (N : ℝ)
    have hx : 0 < x := by positivity
    let F (n : ℕ) (t : ℝ) : ℂ :=
      (x : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1)) * LSeries.term a (line 2 t) n
    let G (n : ℕ) (t : ℝ) : ℝ :=
      (x ^ (3 : ℝ) * ‖LSeries.term a 2 n‖) * (1 + t ^ 2)⁻¹
    have hbound (n : ℕ) (t : ℝ) : ‖F n t‖ ≤ G n t := by
      have hnorm : ‖LSeries.term a (line 2 t) n‖ = ‖LSeries.term a 2 n‖ := by
        norm_num [LSeries.norm_term_eq, line_re]
      simp only [F, div_eq_mul_inv, norm_mul, norm_cpow_eq_rpow_re_of_pos hx, hnorm]
      have he : (line 2 t + 1).re = 3 := by norm_num [line_re]
      rw [he, mul_right_comm]
      exact mul_le_mul_of_nonneg_left (norm_denominator_inv t) (by positivity)
    have hG (n : ℕ) : Integrable (G n) :=
      integrable_inv_one_add_sq.const_mul (x ^ (3 : ℝ) * ‖LSeries.term a 2 n‖)
    have hF (n : ℕ) : Integrable (F n) := by
      apply (hG n).mono' _ (Filter.Eventually.of_forall (hbound n))
      by_cases hn : n = 0
      · simpa only [F, hn, LSeries.term_zero, mul_zero] using
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => (0 : ℂ)) volume)
      · apply Continuous.aestronglyMeasurable
        have hc : Continuous (line 2) := by unfold line; fun_prop
        have hxC : Continuous (fun t : ℝ => (x : ℂ) ^ (line 2 t + 1)) :=
          (hc.add continuous_const).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
        have hnc : Continuous (fun t : ℝ => (n : ℂ) ^ line 2 t) :=
          hc.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn))
        simp only [F, LSeries.term_of_ne_zero hn]
        exact (hxC.div (hc.mul (hc.add continuous_const))
          (fun t => mul_ne_zero (line_ne_zero t) (line_add_one_ne_zero t))).mul
          (continuous_const.div hnc (fun t => cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn))))
    have hGsum : Summable (fun n : ℕ => ∫ t : ℝ, G n t) := by
      simp_rw [G, integral_const_mul]
      exact (ha.norm.mul_left (x ^ (3 : ℝ))).mul_right _
    have hFsum : Summable (fun n : ℕ => ∫ t : ℝ, ‖F n t‖) :=
      hGsum.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
        (fun n => integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
          (hG n) (Filter.Eventually.of_forall (hbound n)))
    have hpt (t : ℝ) :
        (x : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1)) * LSeries a (line 2 t) =
          ∑' n, F n t := by
      simp only [LSeries, F, tsum_mul_left]
    change (∫ t : ℝ, (x : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1)) * LSeries a (line 2 t)) = _
    simp_rw [hpt, ← integral_tsum_of_summable_integral_norm hF hFsum]
    simp_rw [show ∀ n : ℕ, (∫ t : ℝ, F n t) =
        if 0 < n ∧ (n : ℝ) ≤ x then a n * ((x : ℂ) - n) else 0 from
      fun n => single_term_integral a hx n]
    rw [tsum_eq_sum (s := Finset.Icc 1 N)]
    · apply sum_congr rfl
      intro n hn
      have hn' := Finset.mem_Icc.mp hn
      rw [if_pos ⟨hn'.1, by change (n : ℝ) ≤ (N : ℝ); exact_mod_cast hn'.2⟩]
      simp [x]
    · intro n hn
      apply if_neg
      rintro ⟨hn₀, hnN⟩
      change (n : ℝ) ≤ (N : ℝ) at hnN
      exact hn (Finset.mem_Icc.mpr ⟨hn₀, by exact_mod_cast hnN⟩)

  have integrable_abs_weight {p : ℝ} (hp : p < -1) :
      Integrable (fun t : ℝ => (1 + |t|) ^ p) := by
    let g := fun t : ℝ => (1 + |t|) ^ p
    have hg : Continuous g := by
      unfold g
      have hc : Continuous (fun t : ℝ => 1 + |t|) := continuous_const.add continuous_abs
      exact hc.rpow_const (fun t => Or.inl (show 1 + |t| ≠ 0 by positivity))
    have htail : IntegrableOn g (Ioi (1 : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).mono' hg.aestronglyMeasurable
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have ht0 : 0 < t := zero_lt_one.trans ht
          rw [show ‖g t‖ = g t from Real.norm_of_nonneg (by dsimp [g]; positivity)]
          dsimp [g]
          rw [abs_of_pos ht0]
          exact Real.rpow_le_rpow_of_nonpos ht0 (by linarith) (by linarith))
    have hpos : IntegrableOn g (Ici (0 : ℝ)) := by
      have hsplit : Ici (0 : ℝ) = Set.Icc 0 1 ∪ Ioi 1 := by
        ext t
        simp only [Set.mem_Ici, Set.mem_union, Set.mem_Icc, Set.mem_Ioi]
        constructor
        · intro ht
          rcases le_or_gt t 1 with h | h
          · exact Or.inl ⟨ht, h⟩
          · exact Or.inr h
        · rintro (h | h) <;> linarith
      rw [hsplit]
      exact hg.integrableOn_Icc.union htail
    have hneg : IntegrableOn g (Iic (0 : ℝ)) := by
      have hp' : IntegrableOn g (Ici (-(0 : ℝ))) := by simpa only [neg_zero] using hpos
      have hn := IntegrableOn.comp_neg_Iic (c := (0 : ℝ)) hp' 
      have heq : (fun t : ℝ => g (-t)) = g := by
        funext t
        simp only [g, abs_neg]
      rw [heq] at hn
      exact hn
    have hu : IntegrableOn g (univ : Set ℝ) := by
      rw [← Iic_union_Ici_of_le (le_refl (0 : ℝ))]
      exact hneg.union hpos
    exact integrableOn_univ.mp hu

  have diff_integrand {b x : ℝ} (hb : 0 < b) (hx : 0 < x)
      {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | b ≤ s.re}) :
      DifferentiableOn ℂ (fun s => F s * kernel x s) {s | b ≤ s.re} := by
    refine hF.mul ?_
    intro s hs
    have hS : 0 < s.re := hb.trans_le hs
    have hS0 : s ≠ 0 := by
      intro h
      simp [h] at hS
    have hS1 : s + 1 ≠ 0 := by
      intro h
      have h' := congrArg Complex.re h
      simp only [add_re, one_re, zero_re] at h'
      linarith
    have hx1 : 0 < x + 1 := by positivity
    have ha : DifferentiableAt ℂ (fun s : ℂ => ((x + 1 : ℝ) : ℂ) ^ (s + 1)) s :=
      (differentiableAt_id.add_const _).const_cpow (Or.inl (ofReal_ne_zero.mpr hx1.ne'))
    have hd : DifferentiableAt ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) s :=
      (differentiableAt_id.add_const _).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
    apply DifferentiableAt.differentiableWithinAt
    exact (ha.sub hd).div (differentiableAt_id.mul (differentiableAt_id.add_const _))
      (mul_ne_zero hS0 hS1)

  have bound_integrand {b x C d e : ℝ} (hb : 0 < b) (hx : 0 < x) (hC : 0 ≤ C)
      (he : 0 ≤ e) (he₁ : e ≤ 1) {s : ℂ} (hs : b ≤ s.re) {F : ℂ → ℂ}
      (hF : ‖F s‖ ≤ C * (1 + |s.im|) ^ d) :
      ‖F s * kernel x s‖ ≤
        (C * (2 * (1 + b⁻¹) ^ 2)) * (x + 1) ^ (s.re + e) * (1 + |s.im|) ^ (d - 1 - e) := by
    rw [norm_mul]
    calc
      _ ≤ (C * (1 + |s.im|) ^ d) *
            ((2 * (1 + b⁻¹) ^ 2) * (x + 1) ^ (s.re + e) * (1 + |s.im|) ^ (-1 - e)) :=
        mul_le_mul hF (norm_kernel_rpow hx hb hs he he₁) (norm_nonneg _) (by positivity)
      _ = _ := by
        rw [show d - 1 - e = d + (-1 - e) by ring, Real.rpow_add (by positivity : 0 < 1 + |s.im|)]
        ring

  have integrable_vertical {b c x C d e : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hx : 0 < x)
      (hC : 0 ≤ C) (he : 0 ≤ e) (he₁ : e ≤ 1) (hde : d < e)
      {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | b ≤ s.re})
      (hg : ∀ t : ℝ, ‖F ((c : ℂ) + t * I)‖ ≤ C * (1 + |t|) ^ d) :
      Integrable (fun t : ℝ => F ((c : ℂ) + t * I) * kernel x ((c : ℂ) + t * I)) := by
    let A : ℝ := (C * (2 * (1 + b⁻¹) ^ 2)) * (x + 1) ^ (c + e)
    have hmajor := (integrable_abs_weight (p := d - 1 - e) (by linarith)).const_mul A
    apply hmajor.mono'
    · apply Continuous.aestronglyMeasurable
      have hc : Continuous (fun t : ℝ => (c : ℂ) + t * I) := by fun_prop
      refine (diff_integrand hb hx hF).continuousOn.comp_continuous hc ?_
      intro t
      simpa [mul_re] using hbc
    · apply Eventually.of_forall
      intro t
      have hRe : ((c : ℂ) + t * I).re = c := by simp [mul_re]
      have hIm : ((c : ℂ) + t * I).im = t := by simp [mul_im]
      have h := bound_integrand hb hx hC he he₁ (s := (c : ℂ) + t * I)
        (by rwa [hRe]) (by rw [hIm]; exact hg t)
      simpa only [hRe, hIm, A] using h


  /- The absolutely convergent difference kernel can be shifted across a strip of subpower
  growth. Both horizontal edges tend to zero uniformly on the strip. -/
  have shift_vertical {b c x C d e : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hx : 0 < x)
      (hC : 0 ≤ C) (he : 0 ≤ e) (he₁ : e ≤ 1) (hde : d < e)
      {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F {s | b ≤ s.re})
      (hg : ∀ s : ℂ, b ≤ s.re → s.re ≤ c → ‖F s‖ ≤ C * (1 + |s.im|) ^ d) :
      (∫ t : ℝ, F ((c : ℂ) + t * I) * kernel x ((c : ℂ) + t * I)) =
        ∫ t : ℝ, F ((b : ℂ) + t * I) * kernel x ((b : ℂ) + t * I) := by
    let f (s : ℂ) := F s * kernel x s
    let U (t : ℝ) : ℂ := ∫ y in b..c, f ((y : ℂ) + t * I)
    let V (p T : ℝ) : ℂ := ∫ t in -T..T, f ((p : ℂ) + t * I)
    let A : ℝ := (C * (2 * (1 + b⁻¹) ^ 2)) * (x + 1) ^ (c + e)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hV (p : ℝ) (hpb : b ≤ p) (hpc : p ≤ c) :
        Tendsto (V p) atTop (𝓝 (∫ t : ℝ, f ((p : ℂ) + t * I))) := by
      have hi := integrable_vertical hb hpb hx hC he he₁ hde hF
        (fun t => by
          have hRe : ((p : ℂ) + t * I).re = p := by simp [mul_re]
          have hIm : ((p : ℂ) + t * I).im = t := by simp [mul_im]
          simpa only [hRe, hIm] using hg ((p : ℂ) + t * I)
            (by rwa [hRe]) (by rwa [hRe]))
      exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
    have hU (T : ℝ) : ‖U T‖ ≤ (A * (c - b)) * (1 + |T|) ^ (d - 1 - e) := by
      have hpt : ∀ y ∈ uIoc b c, ‖f ((y : ℂ) + T * I)‖ ≤ A * (1 + |T|) ^ (d - 1 - e) := by
        rw [uIoc_of_le hbc]
        intro y hy
        have hRe : ((y : ℂ) + T * I).re = y := by simp [mul_re]
        have hIm : ((y : ℂ) + T * I).im = T := by simp [mul_im]
        have hb' : b ≤ ((y : ℂ) + T * I).re := by simpa only [hRe] using hy.1.le
        have hc' : ((y : ℂ) + T * I).re ≤ c := by simpa only [hRe] using hy.2
        refine (bound_integrand hb hx hC he he₁ hb' (hg _ hb' hc')).trans ?_
        rw [hIm, hRe]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [hy.2])
      have h := intervalIntegral.norm_integral_le_of_norm_le_const hpt
      simpa only [U, abs_of_nonneg (sub_nonneg.mpr hbc), mul_right_comm] using h
    have htime : Tendsto (fun T : ℝ => 1 + |T|) atTop atTop :=
      tendsto_atTop_mono (fun t => by change t ≤ 1 + |t|; linarith [le_abs_self t]) tendsto_id
    have hdecay : Tendsto (fun T : ℝ => (A * (c - b)) * (1 + |T|) ^ (d - 1 - e))
        atTop (𝓝 0) := by
      have he' : 0 < 1 + e - d := by linarith
      simpa only [show -(1 + e - d) = d - 1 - e by ring, mul_zero, Function.comp_apply] using
        ((tendsto_rpow_neg_atTop he').comp htime).const_mul (A * (c - b))
    have htop : Tendsto U atTop (𝓝 0) := squeeze_zero_norm hU hdecay
    have hbot : Tendsto (fun t : ℝ => U (-t)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun t => by simpa only [abs_neg] using hU (-t)) hdecay
    have hrect (T : ℝ) : U (-T) - U T + I * V c T - I * V b T = 0 := by
      have hd := diff_integrand hb hx hF
      let z : ℂ := ⟨b, -T⟩
      let w : ℂ := ⟨c, T⟩
      have hs : ([[z.re, w.re]] ×ℂ [[z.im, w.im]]) ⊆ {s : ℂ | b ≤ s.re} := by
        intro s hs
        have hr := (mem_reProdIm.mp hs).1
        change s.re ∈ uIcc b c at hr
        rw [uIcc_of_le hbc] at hr
        exact hr.1
      have hcauchy := integral_boundary_rect_eq_zero_of_differentiableOn f z w (hd.mono hs)
      simpa only [U, V, z, w, smul_eq_mul] using hcauchy
    have hlim := ((hbot.sub htop).add ((hV c hbc le_rfl).const_mul I)).sub
      ((hV b le_rfl hbc).const_mul I)
    have hz : I * (∫ t : ℝ, f ((c : ℂ) + t * I)) -
        I * (∫ t : ℝ, f ((b : ℂ) + t * I)) = 0 := by
      have h0 : Tendsto (fun T : ℝ => U (-T) - U T + I * V c T - I * V b T)
          atTop (𝓝 0) := by simp_rw [hrect]; exact tendsto_const_nhds
      exact tendsto_nhds_unique (by simpa only [sub_self, zero_add] using hlim) h0
    exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp hz)

  have integrable_initial_ramp (a : ℕ → ℂ) (ha : LSeriesSummable a (2 : ℂ))
      {F : ℂ → ℂ} (hF : ContinuousOn F {s | (1 / 2 : ℝ) < s.re})
      (hAgree : ∀ t : ℝ, F (line 2 t) = LSeries a (line 2 t)) {x : ℝ} (hx : 0 < x) :
      Integrable (fun t : ℝ =>
        ((x : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1))) * F (line 2 t)) := by
    let M : ℝ := ∑' n, ‖LSeries.term a (2 : ℂ) n‖
    have hM : 0 ≤ M := tsum_nonneg (fun _ => norm_nonneg _)
    have hb (t : ℝ) : ‖F (line 2 t)‖ ≤ M := by
      rw [hAgree]
      have he (n : ℕ) : ‖LSeries.term a (line 2 t) n‖ = ‖LSeries.term a 2 n‖ := by
        norm_num [LSeries.norm_term_eq, line_re]
      have ha' := ha.of_re_le_re (show (2 : ℂ).re ≤ (line 2 t).re by norm_num [line_re])
      change ‖∑' n, LSeries.term a (line 2 t) n‖ ≤ M
      calc
        _ ≤ ∑' n, ‖LSeries.term a (line 2 t) n‖ := norm_tsum_le_tsum_norm ha'.norm
        _ = _ := tsum_congr he
    let C := x ^ (3 : ℝ) * M
    apply (integrable_inv_one_add_sq.const_mul C).mono'
    · apply Continuous.aestronglyMeasurable
      have hc : Continuous (line 2) := by unfold line; fun_prop
      have hFL : Continuous (fun t => F (line 2 t)) :=
        hF.comp_continuous hc (fun t => by change (1 / 2 : ℝ) < (line 2 t).re; norm_num [line_re])
      have hxC : Continuous (fun t : ℝ => (x : ℂ) ^ (line 2 t + 1)) :=
        (hc.add continuous_const).const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))
      have hn (t : ℝ) : line 2 t * (line 2 t + 1) ≠ 0 := by
        apply mul_ne_zero <;> intro h <;> have h' := congrArg Complex.re h <;> norm_num [line_re] at h'
      exact (hxC.div (hc.mul (hc.add continuous_const)) hn).mul hFL
    · apply Eventually.of_forall
      intro t
      simp only [div_eq_mul_inv, norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
      have he : (line 2 t + 1).re = 3 := by norm_num [line_re]
      rw [he, mul_right_comm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb t) (by positivity))
        (norm_denominator_inv t) (norm_nonneg _) (by positivity)

  have initial_sharp_integral (a : ℕ → ℂ) (ha : LSeriesSummable a (2 : ℂ))
      {F : ℂ → ℂ} (hF : ContinuousOn F {s | (1 / 2 : ℝ) < s.re})
      (hAgree : ∀ t : ℝ, F (line 2 t) = LSeries a (line 2 t))
      (N : ℕ) (hN : 0 < N) :
      (∫ t : ℝ, F (line 2 t) * kernel (N : ℝ) (line 2 t)) =
        ∑ n ∈ Finset.Icc 1 N, a n := by
    let R (M : ℕ) (t : ℝ) : ℂ :=
      (((M : ℝ) : ℂ) ^ (line 2 t + 1) / (line 2 t * (line 2 t + 1))) * F (line 2 t)
    have hR (M : ℕ) (hM : 0 < M) : Integrable (R M) :=
      integrable_initial_ramp a ha hF hAgree (by positivity)
    have he (t : ℝ) : F (line 2 t) * kernel (N : ℝ) (line 2 t) = R (N + 1) t - R N t := by
      simp only [kernel, R, Nat.cast_add, Nat.cast_one, sub_div, sub_mul, mul_comm (F _)]
    have hR_int (M : ℕ) (hM : 0 < M) : (∫ t : ℝ, R M t) = rampCount a M := by
      simpa only [R, hAgree, rampCount] using initial_ramp_integral a ha M hM
    simp_rw [he]
    rw [integral_sub (hR _ (by omega)) (hR _ hN), hR_int _ (by omega), hR_int _ hN,
      rampCount_succ_sub]

  obtain ⟨b, hb, hbr⟩ := exists_between hr
  obtain ⟨e, he, her⟩ := exists_between (sub_pos.mpr hbr)
  let d := e / 2
  have hd : 0 < d := by positivity
  have hde : d < e := by dsimp [d]; linarith
  have hb₀ : 0 < b := by linarith
  have hb₁ : b < 1 := hbr.trans hr₁
  have hb₂ : b ≤ 2 := by linarith
  have he₁ : e ≤ 1 := by linarith
  obtain ⟨C, hC, hCbound⟩ := hGrowth b hb hb₁ d hd
  have hF' : DifferentiableOn ℂ F {s | b ≤ s.re} :=
    hF.mono (fun _ hs => hb.trans_le hs)
  let H : ℝ := ∫ t : ℝ, (1 + |t|) ^ (d - 1 - e)
  have hH : 0 ≤ H := integral_nonneg (fun _ => by positivity)
  let A : ℝ := C * (2 * (1 + b⁻¹) ^ 2) * H * |(2 * Real.pi)⁻¹|
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine IsBigO.of_bound (A * 2 ^ r) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
  let x : ℝ := (N : ℝ)
  have hx : 0 < x := by positivity
  have hx₁ : 1 ≤ x := by dsimp [x]; exact_mod_cast hN
  let G (s : ℂ) := F s * kernel x s
  let g (c t : ℝ) := G ((c : ℂ) + t * I)
  have hp : (∑ n ∈ Finset.Icc 1 N, a n) = (∫ t : ℝ, g 2 (2 * Real.pi * t)) := by
    symm
    exact initial_sharp_integral a ha hF.continuousOn (fun t => hAgree _ (by norm_num [line_re]))
      N (by omega)
  rw [hp, Measure.integral_comp_mul_left]
  change ‖|(2 * Real.pi)⁻¹| • (∫ t : ℝ, F ((2 : ℂ) + t * I) * kernel x ((2 : ℂ) + t * I))‖ ≤ _
  have hshift := shift_vertical hb₀ hb₂ hx hC he.le he₁ hde hF' hCbound
  rw [show ((2 : ℝ) : ℂ) = 2 by norm_num] at hshift
  rw [hshift, norm_smul, Real.norm_eq_abs, abs_abs]
  have hG (t : ℝ) : ‖g b t‖ ≤
      (C * (2 * (1 + b⁻¹) ^ 2)) * (x + 1) ^ (b + e) * (1 + |t|) ^ (d - 1 - e) := by
    have hRe : ((b : ℂ) + t * I).re = b := by simp [mul_re]
    have hIm : ((b : ℂ) + t * I).im = t := by simp [mul_im]
    have h := bound_integrand hb₀ hx hC he.le he₁ (s := (b : ℂ) + t * I)
      (by rw [hRe]) (hCbound _ (by rw [hRe]) (by rwa [hRe]))
    simpa only [g, G, hRe, hIm] using h
  let D : ℝ := (C * (2 * (1 + b⁻¹) ^ 2)) * (x + 1) ^ (b + e)
  have hD : Integrable (fun t : ℝ => D * (1 + |t|) ^ (d - 1 - e)) :=
    (integrable_abs_weight (by linarith : d - 1 - e < -1)).const_mul D
  have hnorm := norm_integral_le_of_norm_le hD (Eventually.of_forall hG)
  rw [integral_const_mul] at hnorm
  have hxbound : (x + 1) ^ (b + e) ≤ (2 : ℝ) ^ r * x ^ r := by
    calc
      _ ≤ (x + 1) ^ r := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ (2 * x) ^ r := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      _ = _ := Real.mul_rpow (by norm_num) hx.le
  calc
    _ ≤ |(2 * Real.pi)⁻¹| * (D * H) := mul_le_mul_of_nonneg_left hnorm (abs_nonneg _)
    _ = A * (x + 1) ^ (b + e) := by dsimp [A,D]; ring
    _ ≤ A * ((2 : ℝ) ^ r * x ^ r) := mul_le_mul_of_nonneg_left hxbound hA
    _ = _ := by
      change A * ((2 : ℝ) ^ r * x ^ r) = A * 2 ^ r * ‖x ^ r‖
      rw [Real.norm_of_nonneg (by positivity)]
      ring

/-- Reciprocal continuation for Galois fields over the rationals. -/
def H1 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L], IsGalois ℚ L →
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} ∧
      ∀ s : ℂ, 1 < s.re → F s * dedekindZeta L s = 1

/-- The holomorphic zeta quotient for a finite Galois extension. -/
def H2 : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [NumberField K] [NumberField L]
    [Algebra K L], IsGalois K L →
    ∃ Q : ℂ → ℂ, Differentiable ℂ Q ∧
      ∀ s : ℂ, 1 < s.re → Q s * dedekindZeta K s = dedekindZeta L s

/-- A continuation of the reciprocal has subpower growth on each inner strip at large height. -/
def H3 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (F : ℂ → ℂ),
    DifferentiableOn ℂ F {s | (1 / 2 : ℝ) < s.re} →
    (∀ s : ℂ, 1 < s.re → F s * dedekindZeta K s = 1) →
    ∀ b : ℝ, 1 / 2 < b → b < 1 → ∀ d : ℝ, 0 < d →
      ∃ C T : ℝ, ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 → T ≤ |s.im| →
        ‖F s‖ ≤ C * (1 + |s.im|) ^ d

theorem main : H1 → H2 → H3 → OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro hg hq hv K _ _ P N a c r hr hr₁
  let f : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else a n, by simp⟩
  let z : ArithmeticFunction ℂ := ⟨fun n => if n = 0 then 0 else c n, by simp⟩
  have hf {n : ℕ} (hn : n ≠ 0) : f n = a n := if_neg hn
  have hz {n : ℕ} (hn : n ≠ 0) : z n = c n := if_neg hn
  have hInv : f * z = 1 := checked_convolution_inverse K
  have hTotal : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖a k‖) =O[atTop] fun n => (n : ℝ) :=
    OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.total_variation K
  obtain ⟨F, hF, hGerm⟩ := reciprocal_of_galois_and_quotients hg hq K
  have hSeries (s : ℂ) (hs : 1 < s.re) : LSeriesSummable a s ∧ F s = LSeries a s :=
    inverse_germ_eq_series K a f z hf hz hInv hTotal hGerm s hs
  have hGrowth (b : ℝ) (hb : 1 / 2 < b) (hb₁ : b < 1) (d : ℝ) (hd : 0 < d) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, b ≤ s.re → s.re ≤ 2 →
        ‖F s‖ ≤ C * (1 + |s.im|) ^ d := by
    obtain ⟨C, T, hCT⟩ := hv K F hF hGerm b hb hb₁ d hd
    exact strip_growth_of_large_height hF.continuousOn hb hd.le hCT
  let S (m : ℕ) := ∑ k ∈ Finset.Icc 1 m, a k
  have hS : S =O[atTop] fun m : ℕ => (m : ℝ) ^ r :=
    sharp_count_bigO a (hSeries 2 (by norm_num)).1 F hF
      (fun s hs => (hSeries s hs).2) hGrowth hr hr₁
  have hSq : (fun m : ℕ => S (m ^ 2)) =O[atTop] fun m : ℕ => ((m ^ 2 : ℕ) : ℝ) ^ r :=
    hS.comp_tendsto (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))
  have hShort : S =O[atTop] fun m : ℕ => ((m ^ 2 : ℕ) : ℝ) ^ r := by
    apply hS.trans
    apply isBigO_of_le
    intro m
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) m)
      (by linarith)
  let B (m : ℕ) :=
    ∑ x ∈ Finset.Icc 1 m, ∑ y ∈ Finset.Icc 1 m, a x * a y *
      ∑ d ∈ Finset.Icc 1 (m ^ 2 / (x * y)), c d
  have hb (m : ℕ) : B m = S m + S m - S (m ^ 2) := by
    let fcut : ArithmeticFunction ℂ := ⟨fun n => if n ≤ m then f n else 0, by simp⟩
    have hcut (n : ℕ) : fcut n = if n ≤ m then f n else 0 := rfl
    have hsum (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, f k) = S n :=
      Finset.sum_congr rfl fun k hk => hf (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hshort := (OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.cutoff_sum f fcut m hcut).trans (hsum m)
    have hrect : (∑ k ∈ Finset.Icc 1 (m ^ 2), (fcut * fcut * z) k) = B m := by
      rw [checked_hyperbola fcut z m (fun n hn => by rw [hcut, if_neg (not_le_of_gt hn)])]
      unfold B
      refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨hx₁, hxm⟩ := Finset.mem_Icc.mp hx
      obtain ⟨hy₁, hym⟩ := Finset.mem_Icc.mp hy
      rw [hcut, if_pos hxm, hcut, if_pos hym, hf (by omega), hf (by omega)]
      congr 1
      exact Finset.sum_congr rfl fun d hd => hz (by have := (Finset.mem_Icc.mp hd).1; omega)
    have heq : S (m ^ 2) = S m + S m - B m := by
      rw [← hsum, ← hshort, ← hrect, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun n hn =>
        OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1.hyp_square f z fcut hInv m hcut n (Finset.mem_Icc.mp hn).2
    linear_combination heq
  exact ((hShort.add hShort).sub hSq).congr_left (fun m => (hb m).symm)

end OMA.R_ERH_extended_riemann_hypothesis_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
