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
  classical
  let b : LogBasis K := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  refine ⟨b, fun i => ⟨fundSystem K i, ?_⟩⟩
  rw [logEmbedding_fundSystem, show b i = (basisUnitLattice K i : logSpace K) from
    (basisUnitLattice K).ofZLatticeBasis_apply ℝ (unitLattice K) i]

private theorem integer_box_finite (R : ℕ) : Finite (IntegerBox K R) := by
  have h : Finite {x : K // IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (R : ℝ)} :=
    Embeddings.finite_of_norm_le K ℂ (R : ℝ)
  let f : IntegerBox K R →
      {x : K // IsIntegral ℤ x ∧ ∀ φ : K →+* ℂ, ‖φ x‖ ≤ (R : ℝ)} :=
    fun x => ⟨x.1, x.1.2, fun φ => x.2 (InfinitePlace.mk φ)⟩
  refine Finite.of_injective f (fun x y hxy => ?_)
  have hxy' : (x.1 : K) = (y.1 : K) := congrArg (fun z => (z.1 : K)) hxy
  exact Subtype.ext (RingOfIntegers.coe_injective hxy')

private noncomputable def weightedLog (x : K) (w : InfinitePlace K) : ℝ :=
  mult w * Real.log (w x)

private theorem log_shift (b : LogBasis K) (hb : IsUnitBasis b) {x : K} (hx : x ≠ 0) :
    ∃ u : (𝓞 K)ˣ, ‖(fun w : {w : InfinitePlace K // w ≠ w₀} =>
      weightedLog ((u : K) * x) w.1)‖ ≤ ∑ i, ‖b i‖ := by
  classical
  let v : logSpace K := fun w => weightedLog x w.1
  have hl : Submodule.span ℤ (Set.range b) ≤ unitLattice K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    obtain ⟨u, hu⟩ := hb i
    exact ⟨Additive.ofMul u, Submodule.mem_top, hu⟩
  obtain ⟨e, he, _⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b v
  obtain ⟨u, _, hu⟩ := hl e.2
  refine ⟨u.toMul, ?_⟩
  have hsum : (fun w : {w : InfinitePlace K // w ≠ w₀} =>
      weightedLog ((u.toMul : K) * x) w.1) = (e : logSpace K) + v := by
    funext w
    change weightedLog ((u.toMul : K) * x) w.1 = (e : logSpace K) w + v w
    have hu' : logEmbedding K u = (e : logSpace K) := hu
    rw [← hu']
    change _ = logEmbedding K (Additive.ofMul u.toMul) w + weightedLog x w.1
    rw [logEmbedding_component, weightedLog, map_mul,
      Real.log_mul (Units.pos_at_place u.toMul w.1).ne' (pos_iff.mpr hx).ne',
      mul_add, weightedLog]
  change (e : logSpace K) + v ∈ ZSpan.fundamentalDomain b at he
  rw [hsum, ← ZSpan.fract_eq_self.mpr he]
  exact ZSpan.norm_fract_le b _

private theorem sum_weightedLog (x : 𝓞 K) (hx : (x : K) ≠ 0) :
    ∑ w : InfinitePlace K, weightedLog (x : K) w =
      Real.log (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
  have hNorm : |(Algebra.norm ℚ (x : K) : ℝ)| =
      (Ideal.absNorm (Ideal.span {x}) : ℝ) := by
    rw [Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int, Rat.cast_intCast]
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [← hNorm, ← Rat.cast_abs, ← prod_eq_abs_norm, Real.log_prod]
  · simp only [weightedLog, Real.log_pow]
  · exact fun w _ => pow_ne_zero _ (pos_iff.mpr hx : 0 < w (x : K)).ne'

private theorem small_generator (b : LogBasis K) (hb : IsUnitBasis b) (R : ℕ)
    (hR : generatorBound b < (R : ℝ)) (I : (Ideal (𝓞 K))⁰)
    (hI : Ideal.absNorm I.1 ≤ idealBound K ^ 3) :
    FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1 := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨⟨x.1, hx.symm⟩⟩
  · rintro ⟨⟨x, hx⟩⟩
    have hxI : Ideal.span {x} = I.1 := hx.symm
    have hx0 : x ≠ 0 := by
      intro h0
      have contra := nonZeroDivisors.coe_ne_zero I
      exact contra (by simpa [h0] using hx)
    have hxK : (x : K) ≠ 0 :=
      fun h0 => hx0 (RingOfIntegers.coe_injective (h0.trans (map_zero _).symm))
    obtain ⟨u, hu⟩ := log_shift b hb hxK
    let y : 𝓞 K := (u : 𝓞 K) * x
    have hy : Ideal.span {y} = I.1 := by
      change Ideal.span {(u : 𝓞 K) * x} = I.1
      rw [← Ideal.span_singleton_mul_span_singleton,
        Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top, one_mul, hxI]
    have hy0 : (y : K) ≠ 0 := mul_ne_zero (Units.coe_ne_zero u) hxK
    let A : ℝ := ∑ i, ‖b i‖
    let d : ℝ := Nat.card (InfinitePlace K)
    let M : ℝ := (idealBound K : ℝ) ^ 3
    have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
    have hB : (1 : ℝ) ≤ (idealBound K : ℝ) :=
      Nat.one_le_cast.mpr (le_max_left _ _)
    have hM : 1 ≤ M := one_le_pow₀ hB
    have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM
    have hd : 1 ≤ d := by
      dsimp only [d]
      rw [Nat.card_eq_fintype_card]
      exact Nat.one_le_cast.mpr Fintype.card_pos
    have hcard : (Fintype.card {w : InfinitePlace K // w ≠ w₀} : ℝ) ≤ d := by
      dsimp only [d]
      rw [Nat.card_eq_fintype_card, Nat.cast_le]
      exact Fintype.card_le_of_injective _ Subtype.val_injective
    have hsmall (w : {w : InfinitePlace K // w ≠ w₀}) :
        |weightedLog (y : K) w.1| ≤ A := by
      rw [← Real.norm_eq_abs]
      exact (norm_le_pi_norm _ w).trans hu
    have hrest : -(d * A) ≤
        ∑ w : {w : InfinitePlace K // w ≠ w₀}, weightedLog (y : K) w.1 := by
      calc
        -(d * A) ≤ -(Fintype.card {w : InfinitePlace K // w ≠ w₀} : ℝ) * A :=
          by simpa only [neg_mul] using mul_le_mul_of_nonneg_right (neg_le_neg hcard) hA
        _ = ∑ _ : {w : InfinitePlace K // w ≠ w₀}, -A := by
          simp [neg_mul]
        _ ≤ _ := Finset.sum_le_sum fun w _ => (abs_le.mp (hsmall w)).1
    have htotal : (∑ w : InfinitePlace K, weightedLog (y : K) w) ≤ Real.log M := by
      rw [sum_weightedLog y hy0, hy]
      exact Real.log_le_log (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors I))
        (by dsimp only [M]; exact_mod_cast hI)
    have hcommon : 0 ≤ Real.log M + d * A :=
      add_nonneg hlogM (mul_nonneg (by positivity) hA)
    refine ⟨⟨y, fun w => ?_⟩, hy⟩
    have hw : weightedLog (y : K) w ≤ Real.log M + d * A := by
      by_cases he : w = w₀
      · subst w
        rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀] at htotal
        linarith
      · have hle := (abs_le.mp (hsmall ⟨w, he⟩)).2
        have hAd : A ≤ d * A := by
          simpa using mul_le_mul_of_nonneg_right hd hA
        exact hle.trans (hAd.trans (le_add_of_nonneg_left hlogM))
    have hwpos : 0 < w (y : K) := pos_iff.mpr hy0
    have hlog : Real.log (w (y : K)) ≤ Real.log M + d * A := by
      by_cases hpos : 0 ≤ Real.log (w (y : K))
      · have hmult : (1 : ℝ) ≤ (mult w : ℝ) := by
          rw [mult]
          split_ifs <;> norm_num
        exact (by simpa [weightedLog] using mul_le_mul_of_nonneg_right hmult hpos :
          Real.log (w (y : K)) ≤ weightedLog (y : K) w).trans hw
      · exact (le_of_not_ge hpos).trans hcommon
    exact ((Real.log_le_iff_le_exp hwpos).mp hlog).trans hR.le

private theorem entry_iff {R : ℕ}
    (hgen : ∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm I.1 ≤ idealBound K ^ 3 →
      (FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1))
    (I J T : SmallIdeal K) :
    Entry R I J T ↔ ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1 = ClassGroup.mk0 T.1 := by
  have test (L : SmallIdeal K) :
      (FoundGenerator R (I.1.1 * J.1.1 * L.1.1) ∧ FoundGenerator R (T.1.1 * L.1.1)) ↔
      ((ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1) * ClassGroup.mk0 L.1 = 1 ∧
        ClassGroup.mk0 T.1 * ClassGroup.mk0 L.1 = 1) := by
    have h₁ : Ideal.absNorm (I.1 * J.1 * L.1).1 ≤ idealBound K ^ 3 := by
      simp only [Submonoid.coe_mul, map_mul, pow_succ, pow_zero, one_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul I.2 J.2) L.2
    have h₂ : Ideal.absNorm (T.1 * L.1).1 ≤ idealBound K ^ 3 := by
      simp only [Submonoid.coe_mul, map_mul, pow_succ, pow_zero, one_mul]
      exact (Nat.mul_le_mul T.2 L.2).trans
        (Nat.le_mul_of_pos_right _ (Nat.zero_lt_one.trans_le (le_max_left _ _)))
    have p₁ := (hgen (I.1 * J.1 * L.1) h₁).trans
      (ClassGroup.mk0_eq_one_iff (I.1 * J.1 * L.1).2).symm
    have p₂ := (hgen (T.1 * L.1) h₂).trans
      (ClassGroup.mk0_eq_one_iff (T.1 * L.1).2).symm
    change FoundGenerator R (I.1 * J.1 * L.1).1 ↔
      ClassGroup.mk0 (I.1 * J.1 * L.1) = 1 at p₁
    change FoundGenerator R (T.1 * L.1).1 ↔ ClassGroup.mk0 (T.1 * L.1) = 1 at p₂
    simpa only [Submonoid.coe_mul, map_mul] using and_congr p₁ p₂
  constructor
  · rintro ⟨L, hL⟩
    obtain ⟨h₁, h₂⟩ := (test L).mp hL
    exact mul_right_cancel (h₁.trans h₂.symm)
  · intro h
    obtain ⟨L, hL⟩ := small_surjective (ClassGroup.mk0 T.1)⁻¹
    refine ⟨L, (test L).mpr ?_⟩
    change ClassGroup.mk0 L.1 = (ClassGroup.mk0 T.1)⁻¹ at hL
    simp [h, hL]

theorem class_table :
    Finite (SmallIdeal K) ∧
    (∃ b : LogBasis K, IsUnitBasis b) ∧
    Function.Surjective (fun I : SmallIdeal K => ClassGroup.mk0 I.1) ∧
    ∀ (b : LogBasis K), IsUnitBasis b → ∀ (R : ℕ), generatorBound b < (R : ℝ) →
      Finite (IntegerBox K R) ∧
      (∀ I : (Ideal (𝓞 K))⁰, Ideal.absNorm I.1 ≤ idealBound K ^ 3 →
        (FoundGenerator R I.1 ↔ Submodule.IsPrincipal I.1)) ∧
      ∀ I J T : SmallIdeal K,
        Entry R I J T ↔ ClassGroup.mk0 I.1 * ClassGroup.mk0 J.1 = ClassGroup.mk0 T.1 := by
  refine ⟨Ideal.finite_setOfPred_absNorm_le₀ _, unit_basis_exists, small_surjective, ?_⟩
  intro b hb R hR
  exact ⟨integer_box_finite R, small_generator b hb R hR,
    entry_iff (small_generator b hb R hR)⟩

end OMA.P_mo_322657

theorem OMA.solution : type_of% @OMA.S_mo_322657.main := by
  intro n hn H
  exact OMA.P_mo_322657.class_table
