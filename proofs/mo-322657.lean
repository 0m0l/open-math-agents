import OMAStatements.S_mo_322657

namespace OMA.P_mo_322657

open scoped nonZeroDivisors NumberField Classical
open NumberField NumberField.InfinitePlace NumberField.Units
open NumberField.Units.dirichletUnitTheorem
open OMA.S_mo_322657

variable {K : Type} [Field K] [NumberField K]

private theorem small_surjective :
    Function.Surjective (fun I : SmallIdeal K => ClassGroup.mk0 I.1) := by
  intro C
  obtain ⟨I, hI, hn⟩ := NumberField.exists_ideal_in_class_of_norm_le C
  exact ⟨⟨I, (Nat.cast_le.mp (hn.trans (Nat.le_ceil _))).trans (le_max_right _ _)⟩, hI⟩

private theorem unit_basis_exists : ∃ b : LogBasis K, IsUnitBasis b := by
  refine ⟨(basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K), fun i => ?_⟩
  obtain ⟨u, -, hu⟩ := (basisUnitLattice K i).2
  exact ⟨u.toMul, by simpa using hu⟩

private theorem integer_box_finite (R : ℕ) : Finite (IntegerBox K R) :=
  (((Embeddings.finite_of_norm_le K ℂ R).preimage RingOfIntegers.coe_injective.injOn).subset
    (fun x (h : ∀ w : InfinitePlace K, w x ≤ R) => ⟨x.2, fun φ => h (.mk φ)⟩)).to_subtype

private noncomputable def weightedLog (x : K) (w : InfinitePlace K) : ℝ :=
  mult w * Real.log (w x)

private theorem log_shift (b : LogBasis K) (hb : IsUnitBasis b) {x : K} (hx : x ≠ 0) :
    ∃ u : (𝓞 K)ˣ, ‖(fun w : {w : InfinitePlace K // w ≠ w₀} =>
      weightedLog ((u : K) * x) w.1)‖ ≤ ∑ i, ‖b i‖ := by
  let v : logSpace K := fun w => weightedLog x w.1
  have hl : Submodule.span ℤ (Set.range b) ≤ unitLattice K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hb i
    exact ⟨_, trivial, hu⟩
  obtain ⟨u, -, hu⟩ := neg_mem (hl (ZSpan.floor b v).2)
  refine ⟨u.toMul, le_of_eq_of_le (congrArg _ ?_) (ZSpan.norm_fract_le b v)⟩
  funext w
  have := congrFun hu w
  change logEmbedding K (Additive.ofMul u.toMul) w = -(ZSpan.floor b v : logSpace K) w at this
  rw [logEmbedding_component] at this
  rw [ZSpan.fract_apply, Pi.sub_apply, sub_eq_neg_add, ← this]
  simp only [v, weightedLog, map_mul]
  rw [Real.log_mul (Units.pos_at_place u.toMul w.1).ne' (pos_iff.mpr hx).ne', mul_add]

private theorem sum_weightedLog (x : 𝓞 K) (hx : (x : K) ≠ 0) :
    ∑ w : InfinitePlace K, weightedLog (x : K) w =
      Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  have hNorm : |(Algebra.norm ℚ (x : K) : ℝ)| =
      (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Rat.cast_intCast,
      Nat.cast_natAbs, Int.cast_abs]
  rw [← hNorm, ← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod]
  · simp only [weightedLog, Real.log_pow]
  · exact fun w _ => pow_ne_zero _ (pos_iff.mpr hx : 0 < w (x : K)).ne'

private theorem small_generator (b : LogBasis K) (hb : IsUnitBasis b) (R : ℕ)
    (hR : generatorBound b < (R : ℝ)) (I : (Ideal (𝓞 K))⁰)
    (hI : Ideal.absNorm I.1 ≤ idealBound K ^ 3) :
    FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1 := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.1, hx.symm⟩⟩
  · rintro ⟨⟨x, hx⟩⟩
    have hxK : (x : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr fun h0 =>
      nonZeroDivisors.coe_ne_zero I (by simpa [h0] using hx)
    obtain ⟨u, hu⟩ := log_shift b hb hxK
    let y : 𝓞 K := (u : 𝓞 K) * x
    have hy : Ideal.span {y} = I.1 := (Ideal.span_singleton_mul_left_unit u.isUnit x).trans hx.symm
    have hy0 : (y : K) ≠ 0 := mul_ne_zero (Units.coe_ne_zero u) hxK
    refine ⟨⟨y, fun w => ?_⟩, hy⟩
    refine (Real.le_exp_log _).trans ((Real.exp_le_exp.mpr ?_).trans hR.le)
    set A : ℝ := ∑ i, ‖b i‖
    set d : ℝ := (Nat.card (InfinitePlace K) : ℝ) with hd
    set M := Real.log ((idealBound K : ℝ) ^ 3) with hM
    have hA : 0 ≤ A := by positivity
    have hlogM : 0 ≤ M := Real.log_nonneg (one_le_pow₀ (Nat.one_le_cast.mpr (le_max_left _ _)))
    have hd1 : 1 ≤ d := Nat.one_le_cast.mpr Nat.card_pos
    have hsmall (w : {w : InfinitePlace K // w ≠ w₀}) : |weightedLog (y : K) w.1| ≤ A :=
      (norm_le_pi_norm _ w).trans hu
    have hw : weightedLog (y : K) w ≤ M + d * A := by
      by_cases he : w = w₀
      · have htotal : ∑ w : InfinitePlace K, weightedLog (y : K) w ≤ M := by
          rw [sum_weightedLog y hy0, hy]
          exact Real.log_le_log (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I))
            (mod_cast hI)
        have hrest := Finset.sum_le_sum (s := Finset.univ)
          fun w _ => (abs_le.mp (hsmall w)).1
        have hcard : (Fintype.card {w : InfinitePlace K // w ≠ w₀} : ℝ) ≤ d := by
          rw [hd, Nat.card_eq_fintype_card]
          exact_mod_cast Fintype.card_subtype_le _
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at htotal
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hrest
        subst w
        nlinarith [mul_le_mul_of_nonneg_right hcard hA]
      · nlinarith [(abs_le.mp (hsmall ⟨w, he⟩)).2]
    have hmult : (1 : ℝ) ≤ mult w := Nat.one_le_cast.mpr mult_pos
    unfold weightedLog at hw
    rcases le_total 0 (Real.log (w y)) with h | h
    · exact (le_mul_of_one_le_left h hmult).trans hw
    · exact h.trans (by positivity)

private theorem entry_iff {R : ℕ}
    (hgen : ∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm I.1 ≤ idealBound K ^ 3 →
      (FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1))
    (I J T : SmallIdeal K) :
    Entry R I J T ↔ ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1 = ClassGroup.mk0 T.1 := by
  have key (L : (Ideal (𝓞 K))⁰) (h : Ideal.absNorm L.1 ≤ idealBound K ^ 3) :
      FoundGenerator R L.1 ↔ ClassGroup.mk0 L = 1 :=
    (hgen L h).trans (ClassGroup.mk0_eq_one_iff L.2).symm
  have test (L : SmallIdeal K) :
      (FoundGenerator R (I.1.1 * J.1.1 * L.1.1) ∧ FoundGenerator R (T.1.1 * L.1.1)) ↔
      ((ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1) * ClassGroup.mk0 L.1 = 1 ∧
        ClassGroup.mk0 T.1 * ClassGroup.mk0 L.1 = 1) := by
    simp only [← map_mul]
    refine and_congr (key (I.1 * J.1 * L.1) ?_) (key (T.1 * L.1) ?_)
    all_goals simp only [Submonoid.coe_mul, map_mul]
    · rw [pow_three']
      exact Nat.mul_le_mul (Nat.mul_le_mul I.2 J.2) L.2
    · exact (Nat.mul_le_mul T.2 L.2).trans
        ((sq _).symm.le.trans (pow_le_pow_right₀ (le_max_left _ _) (by norm_num)))
  refine ⟨fun ⟨L, hL⟩ => ?_, fun h => ?_⟩
  · obtain ⟨h₁, h₂⟩ := (test L).mp hL
    exact mul_right_cancel (h₁.trans h₂.symm)
  · obtain ⟨L, hL⟩ := small_surjective (ClassGroup.mk0 T.1)⁻¹
    exact ⟨L, (test L).mpr (by simp_all)⟩

end OMA.P_mo_322657

open OMA.P_mo_322657 in
theorem OMA.solution : type_of% @OMA.S_mo_322657.main := by
  intro n hn H
  refine ⟨Ideal.finite_setOfPred_absNorm_le₀ _, unit_basis_exists, small_surjective,
    fun b hb R hR => ?_⟩
  exact ⟨integer_box_finite R, small_generator b hb R hR, entry_iff (small_generator b hb R hR)⟩
