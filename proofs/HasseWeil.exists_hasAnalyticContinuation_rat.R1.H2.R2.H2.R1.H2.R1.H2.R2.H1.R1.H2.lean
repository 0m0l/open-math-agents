import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1
import Mathlib

/-!
# From uniform ideal counts to cyclotomic Frobenius density

Adapted from Chris Birkbeck's AINTLIB, revision
abff531704dcd2ab3c4b1b1a946240b4dacae8e5, projects/Chebotarev.
Copyright (c) 2026 Chris Birkbeck. Licensed under Apache 2.0.
This file combines the indicated modules, adapts them to Lean 4.33.1,
threads the effective ideal count as a hypothesis and spells out the
density in terms of arithmetic Frobenius representatives.
-/

-- ForMathlib/LogOneDivSubOne.lean
noncomputable section

open Filter Topology

theorem tendsto_log_one_div_sub_one_atTop :
    Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1))) (𝓝[>] (1 : ℝ)) atTop := by
  refine Real.tendsto_log_atTop.comp ?_
  have h1 : Tendsto (fun s : ℝ ↦ s - 1) (𝓝[>] (1 : ℝ)) (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right 1).tendsto' 1 0 (by ring)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun s hs ↦ by
        simp only [Set.mem_Ioi] at hs ⊢
        linarith)
  simpa only [one_div] using! h1.inv_tendsto_nhdsGT_zero

theorem tendsto_ratio_one_of_div_atTop_pm_bounded
    {l : Filter ℝ} {g f : ℝ → ℝ} (hg : Tendsto g l atTop)
    (h_le : ∃ C : ℝ, ∀ᶠ s in l, f s ≤ g s + C)
    (h_lower : ∃ C : ℝ, ∀ᶠ s in l, g s - C ≤ f s) :
    Tendsto (fun s : ℝ ↦ f s / g s) l (𝓝 1) := by
  obtain ⟨C₁, hle⟩ := h_le
  obtain ⟨C₂, hlower⟩ := h_lower
  have h0 : Tendsto (fun s ↦ (f s - g s) / g s) l (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (b := -C₂) (B := C₁)
      (hlower.mono fun s h ↦ by linarith) (hle.mono fun s h ↦ by linarith) hg
  refine (add_zero (1 : ℝ) ▸ h0.const_add 1).congr' ?_
  filter_upwards [hg.eventually_gt_atTop 0] with s h
  rw [add_div_eq_mul_add_div _ _ h.ne', one_mul, add_sub_cancel]

theorem tendsto_ratio_one_of_log_pm_bounded (f : ℝ → ℝ)
    (h_le : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), f s ≤ Real.log (1 / (s - 1)) + C)
    (h_lower : ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), Real.log (1 / (s - 1)) - C ≤ f s) :
    Tendsto (fun s : ℝ ↦ f s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) :=
  tendsto_ratio_one_of_div_atTop_pm_bounded tendsto_log_one_div_sub_one_atTop h_le h_lower

end

-- ForMathlib/CharacterOrthogonality.lean
noncomputable section

private theorem sum_eq_zero_of_mulLeft_mul_const_aux {H : Type*} [Group H] [Fintype H] {M₀ : Type*}
    [Semiring M₀] [IsRightCancelMulZero M₀] (f : H → M₀) (h₀ : H) {c : M₀} (hc : c ≠ 1)
    (hf : ∀ h, f (h₀ * h) = c * f h) : ∑ h : H, f h = 0 := by
  refine eq_zero_of_mul_eq_self_left hc ?_
  rw [Finset.mul_sum]
  exact Fintype.sum_bijective (h₀ * ·) (Group.mulLeft_bijective h₀) _ _ fun h ↦ (hf h).symm

theorem sum_char_apply_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Finite G] {R : Type*} [Field R]
    [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)] {g : G} (hg : g ≠ 1) :
    ∑ χ : G →* Rˣ, ((χ g : Rˣ) : R) = 0 := by
  obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G R hg
  exact sum_eq_zero_of_mulLeft_mul_const_aux _ χ₀ (fun h ↦ hχ₀ (Units.ext h))
    fun χ ↦ by rw [MonoidHom.mul_apply, Units.val_mul]

theorem sum_char_self_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G] {R : Type*} [Field R]
    {χ : G →* Rˣ} (hχ : χ ≠ 1) : ∑ g : G, ((χ g : Rˣ) : R) = 0 := by
  obtain ⟨g₀, hg₀⟩ := DFunLike.ne_iff.mp hχ
  rw [MonoidHom.one_apply] at hg₀
  exact sum_eq_zero_of_mulLeft_mul_const_aux _ g₀ (fun h ↦ hg₀ (Units.ext h))
    fun g ↦ by rw [map_mul, Units.val_mul]

theorem card_mul_eq_sum_of_sum_char_mul_eq_zero {G : Type*} [CommGroup G] [Fintype G] {R : Type*}
    [Field R] [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)] (f : G → R)
    (hf : ∀ χ : G →* Rˣ, χ ≠ 1 → ∑ s : G, ((χ s : Rˣ) : R) * f s = 0) (u : G) :
    (Fintype.card (G →* Rˣ) : R) * f u = ∑ s : G, f s := by
  classical
  have horth : ∀ s : G, (∑ χ : G →* Rˣ, ((χ (u⁻¹ * s) : Rˣ) : R))
      = if s = u then (Fintype.card (G →* Rˣ) : R) else 0 := by
    intro s
    by_cases hs : s = u
    · subst hs; simp
    · rw [if_neg hs]
      exact sum_char_apply_eq_zero_of_ne_one fun h ↦ hs (inv_mul_eq_one.mp h).symm
  calc (Fintype.card (G →* Rˣ) : R) * f u
      = ∑ s : G, (if s = u then (Fintype.card (G →* Rˣ) : R) else 0) * f s := by
        simp
    _ = ∑ s : G, (∑ χ : G →* Rˣ, ((χ (u⁻¹ * s) : Rˣ) : R)) * f s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [horth s]
    _ = ∑ s : G, ∑ χ : G →* Rˣ, ((χ (u⁻¹ * s) : Rˣ) : R) * f s := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Finset.sum_mul]
    _ = ∑ χ : G →* Rˣ, ∑ s : G, ((χ (u⁻¹ * s) : Rˣ) : R) * f s := Finset.sum_comm
    _ = ∑ χ : G →* Rˣ, ((χ u⁻¹ : Rˣ) : R) * ∑ s : G, ((χ s : Rˣ) : R) * f s := by
        refine Finset.sum_congr rfl fun χ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [map_mul, Units.val_mul, mul_assoc]
    _ = ∑ s : G, f s := by
        rw [Finset.sum_eq_single_of_mem (1 : G →* Rˣ) (Finset.mem_univ _)
          fun χ _ hχ ↦ by rw [hf χ hχ, mul_zero]]
        simp

theorem eq_of_sum_char_mul_eq_zero {G : Type*} [CommGroup G] [Fintype G] {R : Type*} [Field R]
    [CharZero R] [HasEnoughRootsOfUnity R (Monoid.exponent G)]
    (f : G → R) (hf : ∀ χ : G →* Rˣ, χ ≠ 1 → ∑ s : G, ((χ s : Rˣ) : R) * f s = 0) (u u' : G) :
    f u = f u' := by
  have : Fintype (G →* Rˣ) := Fintype.ofFinite _
  have hcard0 : (Fintype.card (G →* Rˣ) : R) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_left_cancel₀ hcard0
    ((card_mul_eq_sum_of_sum_char_mul_eq_zero f hf u).trans
      (card_mul_eq_sum_of_sum_char_mul_eq_zero f hf u').symm)

end

-- NumberFieldEulerProduct.lean
noncomputable section

open NumberField
open scoped Topology nonZeroDivisors

noncomputable instance instFintypeSym (α : Type*) [Finite α] (n : ℕ) :
    Fintype (Sym α n) :=
  Fintype.ofFinite (Sym α n)

namespace Chebotarev

section NumberFieldEulerProduct

variable (L : Type*) [Field L] [NumberField L]

abbrev NonzeroIdeal : Type _ := {I : Ideal (𝓞 L) // I ≠ ⊥}

noncomputable def idealNormMultiplicity (n : ℕ) : ℕ :=
  Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}

lemma idealNormMultiplicity_zero : idealNormMultiplicity L 0 = 0 := by
  unfold idealNormMultiplicity
  rw [Nat.card_eq_zero]
  exact Or.inl ⟨fun ⟨⟨I, hI⟩, hnorm⟩ ↦ hI (Ideal.absNorm_eq_zero_iff.mp hnorm)⟩

lemma idealNormMultiplicity_one : idealNormMultiplicity L 1 = 1 := by
  unfold idealNormMultiplicity
  have : Unique {I : NonzeroIdeal L // Ideal.absNorm I.1 = 1} :=
    { default := ⟨⟨⊤, by simp⟩, Ideal.absNorm_top⟩
      uniq := fun ⟨⟨I, hI⟩, hnorm⟩ ↦
        Subtype.ext (Subtype.ext (Ideal.absNorm_eq_one_iff.mp hnorm)) }
  exact Nat.card_unique

omit [NumberField L] in
private lemma span_natCast_sup_span_natCast {m n : ℕ} (hcop : Nat.Coprime m n) :
    Ideal.span {(m : 𝓞 L)} ⊔ Ideal.span {(n : 𝓞 L)} = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq, Ideal.isCoprime_span_singleton_iff]
  simpa using (Nat.Coprime.isCoprime hcop).map (algebraMap ℤ (𝓞 L))

omit [NumberField L] in
private lemma sup_span_mul_sup_span {m n : ℕ} (hcop : Nat.Coprime m n) (I : Ideal (𝓞 L)) :
    (I ⊔ Ideal.span {(m : 𝓞 L)}) * (I ⊔ Ideal.span {(n : 𝓞 L)}) =
      I ⊔ Ideal.span {(m : 𝓞 L) * (n : 𝓞 L)} := by
  rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup,
    mul_comm (Ideal.span {(m : 𝓞 L)}) I,
    Ideal.span_singleton_mul_span_singleton,
    show I * I ⊔ I * Ideal.span {(n : 𝓞 L)} ⊔
        (I * Ideal.span {(m : 𝓞 L)} ⊔ Ideal.span {(m : 𝓞 L) * (n : 𝓞 L)}) =
        (I * I ⊔ I * Ideal.span {(n : 𝓞 L)} ⊔ I * Ideal.span {(m : 𝓞 L)}) ⊔
          Ideal.span {(m : 𝓞 L) * (n : 𝓞 L)} by ac_rfl,
    ← Ideal.mul_sup, ← Ideal.mul_sup,
    show I ⊔ Ideal.span {(n : 𝓞 L)} ⊔ Ideal.span {(m : 𝓞 L)} = ⊤ by
      rw [sup_assoc, sup_comm (Ideal.span {(n : 𝓞 L)}) _,
        span_natCast_sup_span_natCast L hcop, sup_top_eq],
    Ideal.mul_top]

private lemma span_natCast_le_of_absNorm_eq {I : Ideal (𝓞 L)} {k : ℕ}
    (hI : Ideal.absNorm I = k) : Ideal.span {(k : 𝓞 L)} ≤ I := by
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact_mod_cast hI ▸ Ideal.absNorm_mem I

private lemma sup_span_natCast_mul_eq {I : Ideal (𝓞 L)} {m n : ℕ}
    (hI : Ideal.absNorm I = m * n) : I ⊔ Ideal.span {(m : 𝓞 L) * (n : 𝓞 L)} = I := by
  rw [← Nat.cast_mul]
  exact sup_of_le_left (span_natCast_le_of_absNorm_eq L hI)

private lemma absNorm_sup_span_natCast {m n : ℕ} (hcop : Nat.Coprime m n) (hm : 0 < m)
    (hn : 0 < n) (I : Ideal (𝓞 L)) (hI : Ideal.absNorm I = m * n) :
    Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 L)}) = m ∧
      Ideal.absNorm (I ⊔ Ideal.span {(n : 𝓞 L)}) = n := by
  set a := Ideal.absNorm (I ⊔ Ideal.span {(m : 𝓞 L)}) with ha_def
  set b := Ideal.absNorm (I ⊔ Ideal.span {(n : 𝓞 L)}) with hb_def
  have h_prod : (I ⊔ Ideal.span {(m : 𝓞 L)}) * (I ⊔ Ideal.span {(n : 𝓞 L)}) = I := by
    rw [sup_span_mul_sup_span L hcop I]
    exact sup_span_natCast_mul_eq L hI
  have h_ab : a * b = m * n := by rw [ha_def, hb_def, ← map_mul, h_prod, hI]
  have h_a_dvd_m : a ∣ m :=
    ((hcop.pow_left (Module.finrank ℤ (𝓞 L))).coprime_dvd_left
      (Ideal.absNorm_span_natCast (S := 𝓞 L) m ▸ Ideal.absNorm_dvd_absNorm_of_le
        le_sup_right)).dvd_of_dvd_mul_right ⟨b, h_ab.symm⟩
  have h_b_dvd_n : b ∣ n :=
    ((hcop.symm.pow_left (Module.finrank ℤ (𝓞 L))).coprime_dvd_left
      (Ideal.absNorm_span_natCast (S := 𝓞 L) n ▸ Ideal.absNorm_dvd_absNorm_of_le
        le_sup_right)).dvd_of_dvd_mul_right ⟨a, by linarith [h_ab, mul_comm a b, mul_comm m n]⟩
  have ha_le : a ≤ m := Nat.le_of_dvd hm h_a_dvd_m
  have hb_le : b ≤ n := Nat.le_of_dvd hn h_b_dvd_n
  refine ⟨Nat.le_antisymm ha_le ?_, Nat.le_antisymm hb_le ?_⟩ <;>
    nlinarith [h_ab, ha_le, hb_le, hm, hn]

private lemma mul_sup_span_natCast_left {m n : ℕ} (hcop : Nat.Coprime m n)
    (J L' : Ideal (𝓞 L)) (hJ : Ideal.absNorm J = m) (hL : Ideal.absNorm L' = n) :
    J * L' ⊔ Ideal.span {(m : 𝓞 L)} = J := by
  have h_cop_mL_sup : Ideal.span {(m : 𝓞 L)} ⊔ L' = ⊤ := by
    refine top_le_iff.mp ?_
    calc ⊤ = Ideal.span {(m : 𝓞 L)} ⊔ Ideal.span {(n : 𝓞 L)} :=
          (span_natCast_sup_span_natCast L hcop).symm
      _ ≤ Ideal.span {(m : 𝓞 L)} ⊔ L' :=
          sup_le_sup_left (span_natCast_le_of_absNorm_eq L hL) _
  refine le_antisymm (sup_le Ideal.mul_le_left (span_natCast_le_of_absNorm_eq L hJ)) ?_
  · calc J = J * ⊤ := (Ideal.mul_top J).symm
      _ = J * (Ideal.span {(m : 𝓞 L)} ⊔ L') := by rw [h_cop_mL_sup]
      _ = J * Ideal.span {(m : 𝓞 L)} ⊔ J * L' := Ideal.mul_sup _ _ _
      _ ≤ Ideal.span {(m : 𝓞 L)} ⊔ J * L' := sup_le_sup_right Ideal.mul_le_right _
      _ = J * L' ⊔ Ideal.span {(m : 𝓞 L)} := sup_comm _ _

lemma idealNormMultiplicity_mul {m n : ℕ} (hcop : Nat.Coprime m n) :
    idealNormMultiplicity L (m * n) =
      idealNormMultiplicity L m * idealNormMultiplicity L n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Nat.Coprime, Nat.gcd_zero_left] at hcop
    subst hcop
    simp [idealNormMultiplicity_zero, idealNormMultiplicity_one]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.Coprime, Nat.gcd_zero_right] at hcop
    subst hcop
    simp [idealNormMultiplicity_zero, idealNormMultiplicity_one]
  rcases Nat.lt_or_ge 1 m with hm1 | hm1
  all_goals rcases Nat.lt_or_ge 1 n with hn1 | hn1
  · classical
    have h_sup_absNorm : ∀ (I : Ideal (𝓞 L)), Ideal.absNorm I = m * n →
        I ⊔ Ideal.span {(m : 𝓞 L) * (n : 𝓞 L)} = I := fun I hI ↦
      sup_span_natCast_mul_eq L hI
    have h_inv_n : ∀ (J L' : Ideal (𝓞 L)), Ideal.absNorm J = m → Ideal.absNorm L' = n →
        J * L' ⊔ Ideal.span {(n : 𝓞 L)} = L' := fun J L' hJ hL ↦
      mul_comm J L' ▸ mul_sup_span_natCast_left L hcop.symm L' J hL hJ
    let fwd : {I : NonzeroIdeal L // Ideal.absNorm I.1 = m * n} →
        {J : NonzeroIdeal L // Ideal.absNorm J.1 = m} ×
          {L' : NonzeroIdeal L // Ideal.absNorm L'.1 = n} :=
      fun ⟨⟨I, hI_ne⟩, hI_norm⟩ ↦
        ⟨⟨⟨I ⊔ Ideal.span {(m : 𝓞 L)}, fun h ↦ hI_ne (le_bot_iff.mp (h ▸ le_sup_left))⟩,
          (absNorm_sup_span_natCast L hcop hm hn I hI_norm).1⟩,
         ⟨⟨I ⊔ Ideal.span {(n : 𝓞 L)}, fun h ↦ hI_ne (le_bot_iff.mp (h ▸ le_sup_left))⟩,
          (absNorm_sup_span_natCast L hcop hm hn I hI_norm).2⟩⟩
    let bwd : {J : NonzeroIdeal L // Ideal.absNorm J.1 = m} ×
        {L' : NonzeroIdeal L // Ideal.absNorm L'.1 = n} →
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = m * n} :=
      fun ⟨⟨⟨J, hJ_ne⟩, hJ_norm⟩, ⟨⟨L', hL_ne⟩, hL_norm⟩⟩ ↦
        ⟨⟨J * L', fun h ↦ (Ideal.mul_eq_bot.mp h).elim hJ_ne hL_ne⟩,
         by rw [map_mul, hJ_norm, hL_norm]⟩
    have h_equiv :
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = m * n} ≃
          {J : NonzeroIdeal L // Ideal.absNorm J.1 = m} ×
            {L' : NonzeroIdeal L // Ideal.absNorm L'.1 = n} :=
      { toFun := fwd
        invFun := bwd
        left_inv := fun ⟨⟨I, hI_ne⟩, hI_norm⟩ ↦ by
          simp only [fwd, bwd]
          exact Subtype.ext (Subtype.ext
            ((sup_span_mul_sup_span L hcop I).trans (h_sup_absNorm I hI_norm)))
        right_inv := fun ⟨⟨⟨J, hJ_ne⟩, hJ_norm⟩, ⟨⟨L', hL_ne⟩, hL_norm⟩⟩ ↦ by
          simp only [fwd, bwd]
          exact Prod.ext
            (Subtype.ext (Subtype.ext (mul_sup_span_natCast_left L hcop J L' hJ_norm hL_norm)))
            (Subtype.ext (Subtype.ext (h_inv_n J L' hJ_norm hL_norm))) }
    unfold idealNormMultiplicity
    rw [Nat.card_congr h_equiv, Nat.card_prod]
  · interval_cases n
    simp [idealNormMultiplicity_one]
  · interval_cases m
    simp [idealNormMultiplicity_one]
  · interval_cases m
    interval_cases n
    simp [idealNormMultiplicity_one]

lemma dedekindZeta_eq_tsum_idealNormMultiplicity {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∑' n : ℕ, (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
  unfold NumberField.dedekindZeta LSeries
  refine tsum_congr fun n ↦ ?_
  unfold LSeries.term
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
    simp [idealNormMultiplicity_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0)]
  · simp only [hn.ne', ↓reduceIte]
    rw [Complex.cpow_neg, div_eq_mul_inv]
    congr 1
    unfold idealNormMultiplicity
    have hequiv : {I : Ideal (𝓞 L) // Ideal.absNorm I = n} ≃
        {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} := by
      refine {
        toFun := fun ⟨I, hI⟩ ↦ ⟨⟨I, ?_⟩, hI⟩
        invFun := fun ⟨⟨I, _⟩, hI⟩ ↦ ⟨I, hI⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
      intro h
      rw [h, Ideal.absNorm_bot] at hI
      lia
    exact_mod_cast Nat.card_congr hequiv

lemma summable_tsum_symGeometric (α : Type*) [Fintype α] {z : ℂ}
    (hz : ‖z‖ < 1) :
    Summable (fun n : ℕ ↦ (Fintype.card (Sym α n) : ℂ) * z ^ n) ∧
      (∑' n : ℕ, (Fintype.card (Sym α n) : ℂ) * z ^ n) = ((1 - z)⁻¹) ^ Fintype.card α := by
  by_cases hα : Fintype.card α = 0
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp hα
    let term : ℕ → ℂ := fun n ↦ (Fintype.card (Sym α n) : ℂ) * z ^ n
    have hzero : ∀ n ≠ 0, term n = 0 := by
      intro n hn
      cases n with
      | zero => contradiction
      | succ n => simp [term, Sym.card_sym_eq_multichoose, Nat.multichoose_zero_succ]
    have hsupport : {n : ℕ | term n ≠ 0}.Finite :=
      Set.Finite.subset ({0} : Set ℕ).toFinite fun n hn ↦ not_imp_comm.mp (hzero n) hn
    refine ⟨summable_of_hasFiniteSupport hsupport, ?_⟩
    simpa [term, hα, Sym.card_sym_eq_multichoose] using tsum_eq_single 0 hzero
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hα
    have hterm : ∀ n : ℕ, ((n + k).choose k : ℂ) * z ^ n =
        (Fintype.card (Sym α n) : ℂ) * z ^ n := fun n ↦ by
      rw [Sym.card_sym_eq_choose, hk, Nat.succ_add_sub_one, Nat.add_comm k n, Nat.choose_symm_add]
    refine ⟨(summable_choose_mul_geometric_of_norm_lt_one k hz).congr hterm, ?_⟩
    rw [tsum_congr fun n ↦ (hterm n).symm, tsum_choose_mul_geometric_of_norm_lt_one k hz, one_div,
      hk, inv_pow]

lemma sum_idealNormMultiplicity_isBigO :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (idealNormMultiplicity L k : ℝ))
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  classical
  have h_finite : ∀ (b : ℕ), {I : NonzeroIdeal L | Ideal.absNorm I.1 = b}.Finite := fun b ↦
    Set.Finite.preimage (f := fun I : NonzeroIdeal L ↦ I.1) (fun _ _ _ _ ↦ Subtype.ext)
      (Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) b)
  have h_sum_card : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, idealNormMultiplicity L k =
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} := fun n ↦ by
    have key := Finset.card_preimage_eq_sum_card_image_eq (f := fun I : NonzeroIdeal L ↦
      Ideal.absNorm I.1) (s := Finset.Icc 1 n) (fun b _ ↦ h_finite b)
    rw [show ((fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1) ⁻¹' ↑(Finset.Icc 1 n)) =
        {I : NonzeroIdeal L | Ideal.absNorm I.1 ≤ n} by
      ext ⟨I, hI⟩
      simp only [Set.mem_preimage, Finset.coe_Icc, Set.mem_Icc, Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hI), h⟩⟩] at key
    exact key.symm
  have h_card_bridge : ∀ n : ℕ,
      Nat.card {I : NonzeroIdeal L // Ideal.absNorm I.1 ≤ n} =
      Nat.card {I : (Ideal (𝓞 L))⁰ // ((Ideal.absNorm I.1 : ℕ) : ℝ) ≤ (n : ℝ)} :=
    fun n ↦ Nat.card_congr
      { toFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩, by exact_mod_cast hn⟩
        invFun := fun ⟨⟨I, hI⟩, hn⟩ ↦
          ⟨⟨I, mem_nonZeroDivisors_iff_ne_zero.mp hI⟩, by exact_mod_cast hn⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  refine Asymptotics.isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
    (((NumberField.Ideal.tendsto_norm_le_div_atTop₀ L).comp
      tendsto_natCast_atTop_atTop).congr' ?_)
  filter_upwards with n
  simp only [Function.comp_apply, Real.rpow_one]
  rw [← Nat.cast_sum, h_sum_card n, h_card_bridge n]
  push_cast
  rfl

lemma summable_idealNormMultiplicity_mul_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ ↦ ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ := by
  classical
  have h_lss : LSeriesSummable (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s :=
    LSeriesSummable_of_sum_norm_bigO_and_nonneg
      (f := fun n ↦ (idealNormMultiplicity L n : ℝ))
      (sum_idealNormMultiplicity_isBigO L) (fun _ ↦ Nat.cast_nonneg _) zero_le_one
      (by exact_mod_cast hs)
  have h_term_eq : LSeries.term (fun n : ℕ ↦ ((idealNormMultiplicity L n : ℝ) : ℂ)) s =
      fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) := by
    funext n
    simp only [LSeries.term]
    split_ifs with hn
    · subst hn
      simp [idealNormMultiplicity_zero]
    · simp [Complex.cpow_neg, div_eq_mul_inv]
  exact (h_term_eq ▸ h_lss :
    Summable fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)).norm

lemma dedekindZeta_eq_tprod_primePowerSeries {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' q : Nat.Primes,
        (∑' k : ℕ, (idealNormMultiplicity L ((q : ℕ) ^ k) : ℂ) *
          ((((q : ℕ) ^ k : ℕ) : ℂ) ^ (-s))) := by
  let f : ℕ → ℂ := fun n ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)
  have hf_zero : f 0 = 0 := by simp [f, idealNormMultiplicity_zero L]
  have hf_one : f 1 = 1 := by simp [f, idealNormMultiplicity_one L]
  have hf_mul : ∀ {m n : ℕ}, m.Coprime n → f (m * n) = f m * f n := fun {m n} hcop ↦ by
    simp only [f, idealNormMultiplicity_mul L hcop, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]
    ring
  have hf_sum : Summable fun n ↦ ‖f n‖ := summable_idealNormMultiplicity_mul_cpow_neg L hs
  rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
    ← EulerProduct.eulerProduct_tprod hf_one hf_mul hf_sum hf_zero]

private noncomputable def insertPiEquiv {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) : ({i // i ∈ insert a s} → ℕ) ≃ ℕ × ({i // i ∈ s} → ℕ) :=
  ((Finset.subtypeInsertEquivOption ha).arrowCongr (Equiv.refl ℕ)).trans Equiv.piOptionEquivProd

@[simp] private lemma insertPiEquiv_fst {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    (insertPiEquiv a s ha e).1 = e ⟨a, Finset.mem_insert_self a s⟩ := rfl

@[simp] private lemma insertPiEquiv_snd {ι : Type*} [DecidableEq ι] (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) (i : {i // i ∈ s}) :
    (insertPiEquiv a s ha e).2 i = e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ := rfl

private lemma prodInsertAttach {ι : Type*} [DecidableEq ι] (g : ι → ℂ) (a : ι) (s : Finset ι)
    (ha : a ∉ s) (e : {i // i ∈ insert a s} → ℕ) :
    ∏ i ∈ (insert a s).attach, g i.1 ^ e i =
      g a ^ (insertPiEquiv a s ha e).1 *
        ∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i := by
  rw [insertPiEquiv_fst]
  conv_rhs => rw [show (∏ i ∈ s.attach, g i.1 ^ (insertPiEquiv a s ha e).2 i)
    = ∏ i ∈ s.attach, g i.1 ^ e ⟨i.1, Finset.mem_insert_of_mem i.2⟩ from
    Finset.prod_congr rfl fun i _ ↦ by rw [insertPiEquiv_snd]]
  rw [Finset.attach_insert, Finset.prod_insert, Finset.prod_image]
  · exact fun x _ y _ h ↦ Subtype.ext (Subtype.mk.inj h)
  · simpa only [Finset.mem_image, Finset.mem_attach, Subtype.mk.injEq, true_and,
      Subtype.exists, exists_prop, exists_eq_right] using ha

private lemma finsetGeometricProd_summable_and_hasSum {ι : Type*} (g : ι → ℂ)
    (hg : ∀ i, ‖g i‖ < 1) (s : Finset ι) :
    (Summable fun e : {i // i ∈ s} → ℕ ↦ ‖∏ i ∈ s.attach, g i.1 ^ e i‖) ∧
      HasSum (fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i)
        (∏ i ∈ s, (1 - g i)⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.prod_empty]
    refine ⟨?_, ?_⟩
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ‖∏ i ∈ Finset.attach ∅, g i.1 ^ e i‖)
          = fun _ ↦ (1 : ℝ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact (hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℝ))).summable
    · have h1 : (fun e : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ ∏ i ∈ Finset.attach ∅, g i.1 ^ e i)
          = fun _ ↦ (1 : ℂ) := by
        funext e
        simp [Finset.attach_empty]
      rw [h1]
      exact hasSum_unique (fun _ : {i // i ∈ (∅ : Finset ι)} → ℕ ↦ (1 : ℂ))
  | insert a s ha ih =>
    obtain ⟨ihsum, ihhas⟩ := ih
    rw [Finset.prod_insert ha]
    have hgeo : HasSum (fun n : ℕ ↦ g a ^ n) (1 - g a)⁻¹ :=
      hasSum_geometric_of_norm_lt_one (hg a)
    have hgeosum : Summable (fun n : ℕ ↦ ‖g a ^ n‖) := by
      simp_rw [norm_pow]
      exact summable_geometric_of_lt_one (norm_nonneg _) (hg a)
    have hprodsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) :=
      summable_mul_of_summable_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHsum : Summable (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) :=
      Summable.mul_norm (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeosum ihsum
    have hHhas : HasSum (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
        g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ((1 - g a)⁻¹ * ∏ i ∈ s, (1 - g i)⁻¹) :=
      HasSum.mul (f := fun n : ℕ ↦ g a ^ n)
        (g := fun e : {i // i ∈ s} → ℕ ↦ ∏ i ∈ s.attach, g i.1 ^ e i) hgeo ihhas hprodsum
    refine ⟨?_, ?_⟩
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ‖∏ i ∈ (insert a s).attach, g i.1 ^ e i‖)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              ‖g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i‖) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).summable_iff.mpr hHsum
    · have heq : (fun e : {i // i ∈ insert a s} → ℕ ↦ ∏ i ∈ (insert a s).attach, g i.1 ^ e i)
          = (fun x : ℕ × ({i // i ∈ s} → ℕ) ↦
              g a ^ x.1 * ∏ i ∈ s.attach, g i.1 ^ x.2 i) ∘ insertPiEquiv a s ha := by
        funext e
        rw [Function.comp_apply, prodInsertAttach g a s ha e]
      rw [heq]
      exact (insertPiEquiv a s ha).hasSum_iff.mpr hHhas

private lemma prod_natCast_cpow {ι : Type*} (S : Finset ι) (m : ι → ℕ) (z : ℂ) :
    (∏ i ∈ S, (m i : ℂ) ^ z) = ((∏ i ∈ S, m i : ℕ) : ℂ) ^ z := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, ih, Nat.cast_mul,
      Complex.natCast_mul_natCast_cpow]

lemma norm_absNorm_cpow_neg_lt_one {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := by
  have hne0 : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦ 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭.1 ≠ 1 := fun h ↦ 𝔭.2.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have h2 : 2 ≤ Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos (by lia), Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2.trans_lt' one_lt_two) (by linarith)

theorem prod_eulerFactor_eq_tsum_exponentVector {s : ℂ} (hs : 1 < s.re)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    (∏ 𝔭 ∈ S, (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) =
      ∑' e : S →₀ ℕ, ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := norm_absNorm_cpow_neg_lt_one L hs
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hrw : ∀ e : S → ℕ,
      (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭) =
        ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) := fun e ↦
    Finset.prod_congr rfl fun 𝔭 _ ↦ by
      rw [← Complex.cpow_nat_mul]
      ring_nf
  rw [← hHS.tsum_eq, ← (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).tsum_eq
    (fun e : S → ℕ ↦ ∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)]
  refine tsum_congr fun e ↦ ?_
  simp only [Finsupp.equivFunOnFinite_apply]
  rw [hrw]

theorem absNorm_prod_pow_of_primeIdeal
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) =
      ∏ 𝔭 ∈ S.attach, Ideal.absNorm 𝔭.1.1 ^ e 𝔭 := by
  rw [map_prod]
  exact Finset.prod_congr rfl fun 𝔭 _ ↦ map_pow Ideal.absNorm 𝔭.1.1 (e 𝔭)

theorem prod_absNorm_cpow_eq_absNorm_prod_pow_cpow {s : ℂ}
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    (∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s)) =
      (Ideal.absNorm (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) : ℂ) ^ (-s) := by
  have hinner : ∀ 𝔭 ∈ S.attach,
      (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) =
        ((Ideal.absNorm 𝔭.1.1 ^ e 𝔭 : ℕ) : ℂ) ^ (-s) := fun 𝔭 _ ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul]
    ring_nf
  rw [Finset.prod_congr rfl hinner, prod_natCast_cpow, absNorm_prod_pow_of_primeIdeal]

private instance instFiniteAbsNormFiber (n : ℕ) :
    Finite {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal L ↦ I.1)
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 L) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

private lemma tsum_absNormFiber {M : Type*} [AddCommGroup M] [TopologicalSpace M] [T2Space M]
    [IsTopologicalAddGroup M] (n : ℕ) (g : ℕ → M) :
    (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n}, g (Ideal.absNorm y.1.1))
      = idealNormMultiplicity L n • g n :=
  (tsum_congr fun y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦ by rw [y.2]).trans
    (tsum_const (g n))

theorem hasSum_nonzeroIdeal_absNorm_cpow {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))
      (NumberField.dedekindZeta L s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal L ↦ Ideal.absNorm I.1)
  have hval : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      (Ideal.absNorm (y.1).1 : ℂ) ^ (-s)) = (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s) :=
    fun n ↦ by rw [tsum_absNormFiber L n fun k ↦ (k : ℂ) ^ (-s), nsmul_eq_mul]
  have hnorm : ∀ n : ℕ, (∑' y : {I : NonzeroIdeal L // Ideal.absNorm I.1 = n},
      ‖(Ideal.absNorm (y.1).1 : ℂ) ^ (-s)‖) = ‖(idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-s)‖ :=
    fun n ↦ by
      rw [tsum_absNormFiber L n fun k ↦ ‖(k : ℂ) ^ (-s)‖, nsmul_eq_mul, norm_mul,
        Complex.norm_natCast]
  have hsummable : Summable fun I : NonzeroIdeal L ↦ ‖(Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    rw [← e.summable_iff]
    refine (summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
    exact (summable_idealNormMultiplicity_mul_cpow_neg L hs).congr fun n ↦ (hnorm n).symm
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal L // Ideal.absNorm I.1 = n} ↦
      (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal L ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr
      hsummable.of_norm
  have hval_sum : (∑' I : NonzeroIdeal L, (Ideal.absNorm I.1 : ℂ) ^ (-s))
      = NumberField.dedekindZeta L s := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs,
      ← e.tsum_eq (fun I ↦ (Ideal.absNorm I.1 : ℂ) ^ (-s)), hsummable_sigma.tsum_sigma]
    exact tsum_congr hval
  exact hval_sum ▸ hsummable.of_norm.hasSum

open UniqueFactorizationMonoid in

private theorem factorization_primePow_apply
    (𝔭 𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (n : ℕ) :
    factorization (𝔭.1 ^ n) 𝔮.1 = if 𝔮 = 𝔭 then n else 0 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul, factorization_eq_count,
    normalizedFactors_irreducible (Ideal.prime_of_isPrime 𝔭.2.2 𝔭.2.1).irreducible,
    normalize_eq, Multiset.count_singleton]
  split_ifs <;> simp_all [Subtype.ext_iff]

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_apply
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 =
      ∑ 𝔭 ∈ S.attach, factorization (𝔭.1.1 ^ e 𝔭.1) 𝔮.1 := by
  classical
  induction S using Finset.induction with
  | empty => rw [Finset.attach_empty, Finset.prod_empty, Finset.sum_empty, factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  | insert a s ha ih =>
    rw [Finset.attach_insert, Finset.prod_insert, Finset.sum_insert,
      factorization_mul (pow_ne_zero _ a.2.2)
        (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)), Finsupp.add_apply,
      Finset.prod_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)),
      Finset.sum_image (fun x _ y _ h ↦ Subtype.ext (by simpa using h)), ih] <;>
    · rw [Finset.mem_image]
      rintro ⟨x, -, hx⟩
      exact ha ((Subtype.mk.inj hx) ▸ x.2)

open UniqueFactorizationMonoid in

private theorem factorization_prod_primePow_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (e : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℕ)
    (𝔮 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭.1) 𝔮.1 = if 𝔮 ∈ S then e 𝔮 else 0 := by
  classical
  rw [factorization_prod_primePow_apply L S e 𝔮]
  simp_rw [factorization_primePow_apply L]
  by_cases h𝔮 : 𝔮 ∈ S
  · rw [if_pos h𝔮, Finset.sum_eq_single (⟨𝔮, h𝔮⟩ : {x // x ∈ S})]
    · rw [if_pos rfl]
    · rintro b _ hb
      rw [if_neg (fun h ↦ hb (Subtype.ext h.symm))]
    · exact fun h ↦ absurd (Finset.mem_attach S _) h
  · rw [if_neg h𝔮, Finset.sum_eq_zero]
    rintro ⟨b, hb⟩ -
    rw [if_neg (fun h : 𝔮 = b ↦ h𝔮 (h.symm ▸ hb))]

open UniqueFactorizationMonoid in

private noncomputable def primeFactorsOf (𝔞 : NonzeroIdeal L) :
    Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
  (normalizedFactors 𝔞.1).toFinset.attach.map
    (⟨fun p : {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↦ (⟨p.1, by
        have hp := p.2
        rw [Multiset.mem_toFinset] at hp
        exact ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p.1 hp),
          (prime_of_normalized_factor p.1 hp).ne_zero⟩⟩ :
        {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}),
      fun a b h ↦ Subtype.ext (congrArg
        (fun x : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ (x : Ideal (𝓞 L))) h)⟩ :
      {x // x ∈ (normalizedFactors 𝔞.1).toFinset} ↪ {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})

open UniqueFactorizationMonoid in

private theorem mem_primeFactorsOf (𝔞 : NonzeroIdeal L) (p : Ideal (𝓞 L))
    (hp : p ∈ normalizedFactors 𝔞.1) :
    ∃ 𝔭 ∈ primeFactorsOf L 𝔞, 𝔭.1 = p := by
  refine ⟨⟨p, ⟨Ideal.isPrime_of_prime (prime_of_normalized_factor p hp),
      (prime_of_normalized_factor p hp).ne_zero⟩⟩, ?_, rfl⟩
  rw [primeFactorsOf, Finset.mem_map]
  exact ⟨⟨p, by rwa [Multiset.mem_toFinset]⟩, Finset.mem_attach _ _, rfl⟩

open UniqueFactorizationMonoid in
private theorem factorization_idealOfExp_eq
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (f : S →₀ ℕ) (𝔮 : S) :
    factorization (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭) 𝔮.1.1 = f 𝔮 := by
  classical
  have hprod : (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔭.1)
      = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ f 𝔭 :=
    Finset.prod_congr rfl fun 𝔭 _ ↦ by simp only [dif_pos 𝔭.2]
  rw [← hprod, factorization_prod_primePow_eq L S
    (fun q ↦ if h : q ∈ S then f ⟨q, h⟩ else 0) 𝔮.1, if_pos 𝔮.2, dif_pos 𝔮.2]

open UniqueFactorizationMonoid in
private theorem prod_primePow_count_eq (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (𝔞 : NonzeroIdeal L) (hsupp : ∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) :
    (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1) = 𝔞.1 := by
  classical
  rw [show (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ (normalizedFactors 𝔞.1).count 𝔭.1.1)
      = ∏ p ∈ S.image (fun 𝔭 ↦ 𝔭.1), p ^ (normalizedFactors 𝔞.1).count p by
    rw [Finset.prod_image (fun x _ y _ h ↦ Subtype.ext h), ← Finset.prod_attach S
      (fun p ↦ p.1 ^ (normalizedFactors 𝔞.1).count p.1)]]
  rw [← Finset.prod_subset (s₁ := (normalizedFactors 𝔞.1).toFinset)
    (s₂ := S.image (fun 𝔭 ↦ 𝔭.1))
    (fun p hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      obtain ⟨𝔭, h𝔭S, rfl⟩ := hsupp p hp
      exact Finset.mem_image.mpr ⟨𝔭, h𝔭S, rfl⟩)
    (fun p _ hp ↦ by
      rw [Multiset.mem_toFinset] at hp
      rw [Multiset.count_eq_zero_of_notMem hp, pow_zero])]
  conv_rhs => rw [← finprod_pow_count_eq_of_subsingleton_units 𝔞.2]
  exact (finprod_eq_finsetProd_of_mulSupport_subset _ (by
    intro p hp
    simp only [Function.mem_mulSupport] at hp
    rw [Finset.mem_coe, Multiset.mem_toFinset]
    by_contra hc
    rw [Multiset.count_eq_zero_of_notMem hc, pow_zero] at hp
    exact hp rfl)).symm

omit [NumberField L] in

private theorem weight_prod_primePow (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) (e : S → ℕ) :
    w (∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ S.attach, (w 𝔭.1.1) ^ e 𝔭 := by
  classical
  have wpow : ∀ (𝔭 : Ideal (𝓞 L)) (_ : 𝔭 ≠ ⊥) (k : ℕ), w (𝔭 ^ k) = (w 𝔭) ^ k := by
    intro 𝔭 h𝔭 k
    induction k with
    | zero => simpa using hw_one
    | succ n ih => rw [pow_succ, hw_mul (pow_ne_zero _ h𝔭) h𝔭, ih, pow_succ]
  have key : ∀ T : Finset S, w (∏ 𝔭 ∈ T, 𝔭.1.1 ^ e 𝔭) = ∏ 𝔭 ∈ T, (w 𝔭.1.1) ^ e 𝔭 := by
    intro T
    induction T using Finset.induction with
    | empty => simpa using hw_one
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha,
        hw_mul (pow_ne_zero _ a.1.2.2)
          (Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)),
        wpow a.1.1 a.1.2.2, ih]
  exact key S.attach

private theorem weighted_prod_eulerFactor_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1)
    (S : Finset {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})
    (idealOfExp : (S →₀ ℕ) → NonzeroIdeal L)
    (hidealOfExp : ∀ e : S →₀ ℕ,
      (idealOfExp e).1 = ∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭)
    (hinj : Function.Injective idealOfExp) :
    (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : Set.range idealOfExp,
          w 𝔞.1.1 * (Ideal.absNorm 𝔞.1.1 : ℂ) ^ (-s) := by
  classical
  have hg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      ‖w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ < 1 := fun 𝔭 ↦
    ((norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)).trans_lt
      (norm_absNorm_cpow_neg_lt_one L hs 𝔭)
  have hHS := (finsetGeometricProd_summable_and_hasSum
    (fun 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)) hg S).2
  have hsummand : ∀ e : S →₀ ℕ,
      (∏ 𝔭 ∈ S.attach, (w 𝔭.1.1 * (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s) := fun e ↦ by
    simp_rw [mul_pow]
    rw [Finset.prod_mul_distrib,
      show (∏ 𝔭 ∈ S.attach, ((Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-s)) ^ e 𝔭)
        = ∏ 𝔭 ∈ S.attach, (Ideal.absNorm 𝔭.1.1 : ℂ) ^ (-(e 𝔭 : ℂ) * s) from
      Finset.prod_congr rfl fun 𝔭 _ ↦ by
        rw [← Complex.cpow_nat_mul]
        ring_nf,
      prod_absNorm_cpow_eq_absNorm_prod_pow_cpow L S (fun 𝔭 ↦ e 𝔭),
      ← weight_prod_primePow L w hw_one hw_mul S (fun 𝔭 ↦ e 𝔭), hidealOfExp e]
  have hHS' : HasSum
      (fun e : S →₀ ℕ ↦ w (idealOfExp e).1 * (Ideal.absNorm (idealOfExp e).1 : ℂ) ^ (-s))
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹) := by
    have hbase := (Finsupp.equivFunOnFinite (α := S) (M := ℕ)).hasSum_iff.mpr hHS
    refine hbase.congr_fun fun e ↦ ?_
    simp only [Function.comp_apply, Finsupp.equivFunOnFinite_apply]
    exact (hsummand e).symm
  rw [← hHS'.tsum_eq]
  exact (tsum_range
    (fun 𝔞 : NonzeroIdeal L ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) hinj).symm

open UniqueFactorizationMonoid in

theorem weighted_eulerProduct_eq_tsum {s : ℂ} (hs : 1 < s.re)
    (w : Ideal (𝓞 L) → ℂ) (hw_one : w ⊤ = 1)
    (hw_mul : ∀ {𝔞 𝔟 : Ideal (𝓞 L)}, 𝔞 ≠ ⊥ → 𝔟 ≠ ⊥ → w (𝔞 * 𝔟) = w 𝔞 * w 𝔟)
    (hw_norm : ∀ 𝔞, ‖w 𝔞‖ ≤ 1) :
    (∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
      = ∑' 𝔞 : NonzeroIdeal L, w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set P := {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set Dw : NonzeroIdeal L → ℂ := fun 𝔞 ↦ w 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) with hDw
  set idealOfExp : (S : Finset P) → (S →₀ ℕ) → NonzeroIdeal L :=
    fun S e ↦ ⟨∏ 𝔭 ∈ S.attach, 𝔭.1.1 ^ e 𝔭,
      Finset.prod_ne_zero_iff.mpr (fun 𝔭 _ ↦ pow_ne_zero _ 𝔭.1.2.2)⟩ with hidealOfExp
  have hnormD : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖Dw 𝔞‖ := by
    refine ((hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun 𝔞 ↦ ?_)
    rw [hDw]
    exact (norm_mul_le_of_le (hw_norm _) le_rfl).trans_eq (one_mul _)
  have hinj : ∀ S : Finset P, Function.Injective (idealOfExp S) := by
    intro S e e' h
    rw [hidealOfExp, Subtype.mk.injEq] at h
    ext 𝔮
    rw [← factorization_idealOfExp_eq L S e 𝔮, ← factorization_idealOfExp_eq L S e' 𝔮, h]
  have hmem : ∀ (S : Finset P) (𝔞 : NonzeroIdeal L),
      (∀ p ∈ normalizedFactors 𝔞.1, ∃ 𝔭 ∈ S, 𝔭.1 = p) →
      𝔞 ∈ Set.range (idealOfExp S) := by
    intro S 𝔞 hsupp
    refine ⟨Finsupp.onFinset S.attach
      (fun 𝔭 ↦ (normalizedFactors 𝔞.1).count 𝔭.1.1) (by simp), ?_⟩
    rw [hidealOfExp, Subtype.ext_iff]
    simpa only [Finsupp.onFinset_apply] using prod_primePow_count_eq L S 𝔞 hsupp
  have hpartial : ∀ S : Finset P,
      (∏ 𝔭 ∈ S, (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1 := by
    intro S
    exact weighted_prod_eulerFactor_eq_tsum L hs w hw_one hw_mul hw_norm S (idealOfExp S)
      (fun e ↦ rfl) (hinj S)
  refine HasProd.tprod_eq ?_
  rw [HasProd, SummationFilter.unconditional, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (fun 𝔞 ↦ ‖Dw 𝔞‖)).eventually
    (gt_mem_nhds hε)).exists
  refine ⟨F.biUnion (primeFactorsOf L), fun S hS ↦ ?_⟩
  have hF_sub : ∀ 𝔞 ∈ F, 𝔞 ∈ Set.range (idealOfExp S) := by
    intro 𝔞 h𝔞F
    refine hmem S 𝔞 fun p hp ↦ ?_
    obtain ⟨𝔭, h𝔭, rfl⟩ := mem_primeFactorsOf L 𝔞 p hp
    exact ⟨𝔭, hS (Finset.mem_biUnion.mpr ⟨𝔞, h𝔞F, h𝔭⟩), rfl⟩
  rw [dist_eq_norm, hpartial S]
  have hsplit : ∑' 𝔞 : NonzeroIdeal L, Dw 𝔞 =
      (∑' 𝔞 : Set.range (idealOfExp S), Dw 𝔞.1) +
        ∑' 𝔞 : ↥(Set.range (idealOfExp S))ᶜ, Dw 𝔞.1 :=
    (hnormD.of_norm.tsum_subtype_add_tsum_subtype_compl _).symm
  rw [hsplit, sub_add_cancel_left, norm_neg]
  refine (norm_tsum_le_tsum_norm (hnormD.subtype _)).trans_lt ?_
  refine lt_of_le_of_lt ?_ hF
  refine (hnormD.subtype _).tsum_le_tsum_of_inj
    (fun 𝔞 : ↥(Set.range (idealOfExp S))ᶜ ↦
      (⟨𝔞.1, fun h ↦ 𝔞.2 (hF_sub 𝔞.1 h)⟩ : {x // x ∉ F}))
    (fun x y h ↦ Subtype.ext (congrArg (fun z : {x // x ∉ F} ↦ (z : NonzeroIdeal L)) h))
    (fun _ _ ↦ norm_nonneg _) (fun _ ↦ le_rfl) (hnormD.subtype _)

open UniqueFactorizationMonoid in

theorem dedekindZeta_eq_tprod_primeIdeal {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      ∏' 𝔭 : {𝔭 : Ideal (𝓞 L) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hw := weighted_eulerProduct_eq_tsum L hs (fun _ ↦ 1) (by simp) (by simp) (by simp)
  simp only [one_mul] at hw
  exact (hw.trans (hasSum_nonzeroIdeal_absNorm_cpow L hs).tsum_eq).symm

theorem dedekindZeta_re_pos_of_one_lt (s : ℝ) (hs : 1 < s) :
    0 < (NumberField.dedekindZeta L (s : ℂ)).re := by
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  set g : ℕ → ℝ := fun n ↦ (idealNormMultiplicity L n : ℝ) * (n : ℝ) ^ (-s) with hg
  have key : ∀ n : ℕ,
      (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-(s : ℂ)) = ((g n : ℝ) : ℂ) := by
    intro n
    have hcast : ((n : ℝ) ^ (-s) : ℝ) = ((n : ℂ) ^ (-(s : ℂ))) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)]
      norm_cast
    rw [hg]
    push_cast [hcast]
    ring
  have hsumC : Summable
      fun n : ℕ ↦ (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-(s : ℂ)) :=
    (summable_idealNormMultiplicity_mul_cpow_neg L hs').of_norm
  have hsumR : Summable g := Complex.summable_ofReal.mp (by simpa only [key] using hsumC)
  have hre : (NumberField.dedekindZeta L (s : ℂ)).re = ∑' n : ℕ, g n := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs']
    simp_rw [key]
    rw [Complex.re_tsum (by simpa only [key] using hsumC)]
    simp
  rw [hre]
  refine hsumR.tsum_pos (fun n ↦ ?_) 1 ?_
  · exact mul_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [hg]
    simp [idealNormMultiplicity_one]

end NumberFieldEulerProduct

end Chebotarev

end

-- Density.lean
noncomputable section

open Filter NumberField Topology Set

namespace Chebotarev

variable {K : Type*} [Field K] [NumberField K] {S : Set (Ideal (𝓞 K))} {δ : ℝ}

def primeIdealZetaSum (S : Set (Ideal (𝓞 K))) (s : ℝ) : ℝ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)

theorem primeIdealZetaSum_def (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    primeIdealZetaSum S s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := rfl

def HasDirichletDensity (S : Set (Ideal (𝓞 K))) (δ : ℝ) : Prop :=
  Tendsto
    (fun s : ℝ ↦ primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) (𝓝 δ)

def HasUpperDirichletDensity (S : Set (Ideal (𝓞 K))) (δ : ℝ) : Prop :=
  limsup
    (fun s : ℝ ↦ primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) = δ

def HasLowerDirichletDensity (S : Set (Ideal (𝓞 K))) (δ : ℝ) : Prop :=
  liminf
    (fun s : ℝ ↦ primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s)
    (𝓝[>] 1) = δ

theorem hasDirichletDensity_empty :
    HasDirichletDensity (∅ : Set (Ideal (𝓞 K))) 0 := by
  have : IsEmpty {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (∅ : Set (Ideal (𝓞 K))) ∧
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := ⟨(·.2.1)⟩
  simpa only [HasDirichletDensity, primeIdealZetaSum_def, tsum_empty, zero_div]
    using tendsto_const_nhds

private theorem summable_nonzeroIdeal_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun I : NonzeroIdeal K ↦ (Ideal.absNorm I.1 : ℝ) ^ (-s)) :=
  ((hasSum_nonzeroIdeal_absNorm_cpow K (s := (s : ℂ)) (by simpa using hs)).summable.norm).congr
    fun I ↦ (Complex.norm_natCast_cpow_of_pos
      (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp I.2)) _).trans <| by simp

theorem summable_prime_absNorm_rpow (S : Set (Ideal (𝓞 K))) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_nonzeroIdeal_absNorm_rpow hs).comp_injective
    (i := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (⟨𝔭.1, 𝔭.2.2.2⟩ : NonzeroIdeal K))
    fun _ _ hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)).congr fun _ ↦ rfl

private theorem primeIdealZetaSum_nonneg (S : Set (Ideal (𝓞 K))) (s : ℝ) :
    0 ≤ primeIdealZetaSum S s :=
  tsum_nonneg fun _ ↦ by positivity

private theorem primeIdealZetaSum_le_univ {s : ℝ} (hs : 1 < s) :
    primeIdealZetaSum S s ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  refine (summable_prime_absNorm_rpow S hs).tsum_le_tsum_of_inj
    (fun 𝔭 ↦ ⟨𝔭.1, mem_univ _, 𝔭.2.2.1, 𝔭.2.2.2⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab))
    (fun c _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ le_rfl) (summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs)

theorem primeIdealZetaSum_le_of_subset {T : Set (Ideal (𝓞 K))} (hST : S ⊆ T) {s : ℝ} (hs : 1 < s) :
    primeIdealZetaSum S s ≤ primeIdealZetaSum T s := by
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def]
  refine (summable_prime_absNorm_rpow S hs).tsum_le_tsum_of_inj
    (fun 𝔭 ↦ ⟨𝔭.1, hST 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩)
    (fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab))
    (fun c _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun _ ↦ le_rfl) (summable_prime_absNorm_rpow T hs)

theorem primeIdealZetaSum_union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T) {s : ℝ}
    (hs : 1 < s) :
    primeIdealZetaSum (S ∪ T) s = primeIdealZetaSum S s + primeIdealZetaSum T s := by
  let eS : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S} :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inl 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩, 𝔭.2.1⟩
      invFun := fun x ↦ ⟨x.1.1, x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eT : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      ↑{x : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∪ T ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} | (x.1 : Ideal (𝓞 K)) ∈ S}ᶜ :=
    { toFun := fun 𝔭 ↦ ⟨⟨𝔭.1, Or.inr 𝔭.2.1, 𝔭.2.2.1, 𝔭.2.2.2⟩,
        fun h ↦ hDisj.le_bot ⟨h, 𝔭.2.1⟩⟩
      invFun := fun x ↦ ⟨x.1.1, x.1.2.1.resolve_left x.2, x.1.2.2.1, x.1.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← (summable_prime_absNorm_rpow (S ∪ T) hs).tsum_subtype_add_tsum_subtype_compl
      {x | (x.1 : Ideal (𝓞 K)) ∈ S},
    ← eS.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s)),
    ← eT.tsum_eq (fun x ↦ (Ideal.absNorm (x.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

theorem primeIdealZetaSum_empty (s : ℝ) : primeIdealZetaSum (∅ : Set (Ideal (𝓞 K))) s = 0 := by
  have : IsEmpty {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (∅ : Set (Ideal (𝓞 K))) ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    ⟨(·.2.1)⟩
  rw [primeIdealZetaSum_def, tsum_empty]

theorem primeIdealZetaSum_biUnion_of_pairwiseDisjoint {ι : Type*} (t : Finset ι)
    (g : ι → Set (Ideal (𝓞 K))) (hg : (t : Set ι).PairwiseDisjoint g) {s : ℝ} (hs : 1 < s) :
    primeIdealZetaSum (⋃ i ∈ t, g i) s = ∑ i ∈ t, primeIdealZetaSum (g i) s := by
  classical
  induction t using Finset.induction with
  | empty => simp [primeIdealZetaSum_empty]
  | insert a t ha ih =>
      have hdisj : Disjoint (g a) (⋃ i ∈ t, g i) :=
        disjoint_iUnion₂_right.2 fun i hi ↦
          hg (t.mem_insert_self a) (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi)
      rw [Finset.set_biUnion_insert, primeIdealZetaSum_union_of_disjoint hdisj hs,
        Finset.sum_insert ha, ih (hg.subset (Finset.coe_subset.mpr (Finset.subset_insert a t)))]

theorem primeIdealZetaSum_eq_univ_of_forall_prime_mem
    (hS : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ S) (s : ℝ) :
    primeIdealZetaSum S s = primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  let e : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ≃
      {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ (univ : Set (Ideal (𝓞 K))) ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    Equiv.subtypeEquivRight fun 𝔭 ↦
      ⟨fun h ↦ ⟨mem_univ _, h.2⟩, fun h ↦ ⟨hS 𝔭 h.2.1 h.2.2, h.2⟩⟩
  rw [primeIdealZetaSum_def, primeIdealZetaSum_def,
    ← e.tsum_eq (fun 𝔭 ↦ (Ideal.absNorm (𝔭.1 : Ideal (𝓞 K)) : ℝ) ^ (-s))]
  rfl

private theorem isBoundedUnder_ge_primeIdealZetaSum_ratio (S : Set (Ideal (𝓞 K))) :
    IsBoundedUnder (· ≥ ·) (𝓝[>] (1 : ℝ))
      (fun s ↦ primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s) :=
  isBoundedUnder_of ⟨0, fun s ↦ div_nonneg (primeIdealZetaSum_nonneg S s)
    (primeIdealZetaSum_nonneg univ s)⟩

private theorem eventually_primeIdealZetaSum_ratio_le_one (S : Set (Ideal (𝓞 K))) :
    ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum S s / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s ≤ 1 := by
  filter_upwards [self_mem_nhdsWithin] with s hs using
    div_le_one_of_le₀ (primeIdealZetaSum_le_univ hs) (primeIdealZetaSum_nonneg univ s)

theorem HasDirichletDensity.of_upper_eq_lower (hUp : HasUpperDirichletDensity S δ)
    (hLow : HasLowerDirichletDensity S δ) :
    HasDirichletDensity S δ :=
  tendsto_of_liminf_eq_limsup hLow hUp
    ⟨1, eventually_map.mpr (eventually_primeIdealZetaSum_ratio_le_one S)⟩
    (isBoundedUnder_ge_primeIdealZetaSum_ratio S)

theorem HasDirichletDensity.hasUpper (h : HasDirichletDensity S δ) :
    HasUpperDirichletDensity S δ :=
  h.limsup_eq

theorem HasDirichletDensity.hasLower (h : HasDirichletDensity S δ) :
    HasLowerDirichletDensity S δ :=
  h.liminf_eq

theorem HasDirichletDensity.union_of_disjoint {T : Set (Ideal (𝓞 K))} (hDisj : Disjoint S T)
    {ε : ℝ} (hS : HasDirichletDensity S δ) (hT : HasDirichletDensity T ε) :
    HasDirichletDensity (S ∪ T) (δ + ε) := by
  rw [HasDirichletDensity] at hS hT ⊢
  refine (hS.add hT).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [primeIdealZetaSum_union_of_disjoint hDisj hs, add_div]

theorem HasLowerDirichletDensity.mono {T : Set (Ideal (𝓞 K))} (hST : S ⊆ T) {ε : ℝ}
    (hS : HasLowerDirichletDensity S δ) (hT : HasLowerDirichletDensity T ε) :
    δ ≤ ε := by
  rw [HasLowerDirichletDensity] at hS hT
  rw [← hS, ← hT]
  refine liminf_le_liminf ?_ (isBoundedUnder_ge_primeIdealZetaSum_ratio S)
    (isCoboundedUnder_ge_of_eventually_le (x := 1) _
      (eventually_primeIdealZetaSum_ratio_le_one T))
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_le_div_of_nonneg_right (primeIdealZetaSum_le_of_subset hST hs)
    (primeIdealZetaSum_nonneg univ s)

variable (K)

private theorem summable_prime2_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
  ((summable_prime_absNorm_rpow (univ : Set (Ideal (𝓞 K))) hs).comp_injective
    (Equiv.subtypeEquivRight fun _ ↦ ⟨(⟨mem_univ _, ·⟩), And.right⟩).injective).congr fun _ ↦ rfl

private theorem two_le_absNorm_of_prime {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) :=
  mod_cast (Nat.two_le_iff _).2
    ⟨mt Ideal.absNorm_eq_zero_iff.1 hne, mt Ideal.absNorm_eq_one_iff.1 hp.ne_top⟩

private theorem absNorm_rpow_neg_lt_one {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) {s : ℝ}
    (hs : 1 < s) : (Ideal.absNorm 𝔭 : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by linarith [two_le_absNorm_of_prime K hp hne]) (by linarith)

private theorem primeIdealHigherTail_term_le {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) :
    (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s)) ≤
      2 * (Ideal.absNorm 𝔭 : ℝ) ^ (-(2 : ℝ)) := by
  set x : ℝ := (Ideal.absNorm 𝔭 : ℝ)
  have hx : (2 : ℝ) ≤ x := two_le_absNorm_of_prime K hp hne
  have hxs_half : x ^ (-s) ≤ 1 / 2 :=
    calc x ^ (-s) ≤ (2 : ℝ) ^ (-s) := Real.rpow_le_rpow_of_nonpos zero_lt_two hx (by linarith)
      _ ≤ (2 : ℝ) ^ (-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have hden_pos : (0 : ℝ) < 1 - x ^ (-s) := by linarith
  have hinv_le : (1 - x ^ (-s))⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ hden_pos (by norm_num)]; linarith
  have hexp : x ^ (-(2 : ℝ) * s) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
  rw [div_eq_mul_inv, mul_comm]
  exact mul_le_mul hinv_le hexp (by positivity) (by positivity)

theorem primeIdealZetaHigherTail_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤ C := by
  refine ⟨2 * ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
    (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [mem_Ioi] at hs
  have hbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤
        2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ)) := fun 𝔭 ↦
    primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs
  have hnonneg : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
      (by have := absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs; linarith)
  have hsummable_rhs : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      2 * (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ))) :=
    (summable_prime2_absNorm_rpow K one_lt_two).mul_left 2
  exact ((Summable.of_nonneg_of_le hnonneg hbound hsummable_rhs).tsum_le_tsum hbound
    hsummable_rhs).trans_eq tsum_mul_left

private theorem primeIdealZetaSum_univ_eq_tsum_prime2 (s : ℝ) :
    primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := by
  rw [primeIdealZetaSum_def, ← (Equiv.subtypeEquivRight fun 𝔭 ↦
    ⟨fun h ↦ ⟨mem_univ _, h⟩, And.right⟩).tsum_eq _]
  rfl

private theorem one_sub_absNorm_rpow_pos {𝔭 : Ideal (𝓞 K)} (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥)
    {s : ℝ} (hs : 1 < s) : (0 : ℝ) < 1 - (Ideal.absNorm 𝔭 : ℝ) ^ (-s) :=
  sub_pos.mpr (absNorm_rpow_neg_lt_one K hp hne hs)

private theorem neg_log_one_sub_sub_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    0 ≤ - Real.log (1 - x) - x ∧ - Real.log (1 - x) - x ≤ x ^ 2 / (1 - x) := by
  have habs : |x| < 1 := by rwa [abs_of_nonneg hx0]
  refine ⟨by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 - x by linarith); linarith, ?_⟩
  have key := Real.abs_log_sub_add_sum_range_le habs 1
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one,
    abs_of_nonneg hx0] at key
  linarith [(abs_le.mp key).1]

private theorem summable_neg_log_one_sub_absNorm_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) :=
  ((Real.summable_log_one_add_of_summable
    (summable_prime2_absNorm_rpow K hs).neg).neg).congr fun _ ↦ rfl

private theorem log_dedekindZeta_re_eq_tsum_neg_log_one_sub {s : ℝ} (hs : 1 < s) :
    Real.log (dedekindZeta K (s : ℂ)).re =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))) := by
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))⁻¹ with hg
  have hgpos : ∀ 𝔭, 0 < g 𝔭 :=
    fun 𝔭 ↦ inv_pos.mpr (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs)
  have hlogsum : Summable (fun 𝔭 ↦ Real.log (g 𝔭)) :=
    (summable_neg_log_one_sub_absNorm_rpow K hs).congr fun 𝔭 ↦ by rw [hg, Real.log_inv]
  have hCprod : HasProd (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹)
      ((Real.exp (∑' 𝔭, Real.log (g 𝔭)) : ℝ) : ℂ) := by
    refine ((Real.hasProd_of_hasSum_log hgpos hlogsum.hasSum).map Complex.ofRealHom
      Complex.continuous_ofReal).congr_fun fun 𝔭 ↦ ?_
    rw [Function.comp_apply, Complex.ofRealHom_eq_coe, hg]
    push_cast [Complex.ofReal_cpow (show (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) by positivity)]
    ring
  have hre : (dedekindZeta K (s : ℂ)).re = Real.exp (∑' 𝔭, Real.log (g 𝔭)) := by
    rw [dedekindZeta_eq_tprod_primeIdeal K (by simpa using hs), hCprod.tprod_eq,
      Complex.ofReal_re]
  rw [hre, Real.log_exp]
  exact tsum_congr fun 𝔭 ↦ by rw [hg, Real.log_inv]

private theorem abs_tsum_neg_log_one_sub_sub_rpow_le :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (- Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))
          - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s))| ≤ C := by
  obtain ⟨C, hC⟩ := primeIdealZetaHigherTail_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_tail hs1
  simp only [mem_Ioi] at hs1
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ - Real.log (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
  set h : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℝ :=
    fun 𝔭 ↦ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-(2 : ℝ) * s) / (1 - (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) with hh
  have hxbound : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) < 1 := fun 𝔭 ↦ absNorm_rpow_neg_lt_one K 𝔭.2.1 𝔭.2.2 hs1
  have hxnn : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
      (0 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ Real.rpow_nonneg (by positivity) _
  have hfnn : ∀ 𝔭, 0 ≤ f 𝔭 := fun 𝔭 ↦ (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).1
  have hfle : ∀ 𝔭, f 𝔭 ≤ h 𝔭 := fun 𝔭 ↦ by
    refine (neg_log_one_sub_sub_le (hxnn 𝔭) (hxbound 𝔭)).2.trans_eq ?_
    rw [hh]
    congr 1
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    ring_nf
  have hsummh : Summable h :=
    Summable.of_nonneg_of_le
      (fun 𝔭 ↦ div_nonneg (Real.rpow_nonneg (by positivity) _)
        (one_sub_absNorm_rpow_pos K 𝔭.2.1 𝔭.2.2 hs1).le)
      (fun 𝔭 ↦ primeIdealHigherTail_term_le K 𝔭.2.1 𝔭.2.2 hs1)
      ((summable_prime2_absNorm_rpow K one_lt_two).mul_left 2)
  have hsummf : Summable f := Summable.of_nonneg_of_le hfnn hfle hsummh
  rw [abs_of_nonneg (tsum_nonneg hfnn)]
  exact (hsummf.tsum_le_tsum hfle hsummh).trans hs_tail

theorem logDedekindZeta_sub_primeIdealZetaSum_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), |Real.log (dedekindZeta K (s : ℂ)).re
      - primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s| ≤ C := by
  obtain ⟨C, hC⟩ := abs_tsum_neg_log_one_sub_sub_rpow_le K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hs_bound hs1
  simp only [mem_Ioi] at hs1
  rwa [log_dedekindZeta_re_eq_tsum_neg_log_one_sub K hs1,
    primeIdealZetaSum_univ_eq_tsum_prime2 K s,
    ← (summable_neg_log_one_sub_absNorm_rpow K hs1).tsum_sub
      (summable_prime2_absNorm_rpow K hs1)]

theorem logDedekindZeta_sub_log_inv_sub_one_bounded :
    ∃ C : ℝ, ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ),
      |Real.log (dedekindZeta K (s : ℂ)).re - Real.log (1 / (s - 1))| ≤ C := by
  set r := dedekindZeta_residue K
  have hrpos : 0 < r := dedekindZeta_residue_pos K
  have hF : Tendsto (fun s : ℝ ↦ (s - 1) * (dedekindZeta K (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) (𝓝 r) := by
    refine ((Complex.continuous_re.tendsto _).comp
      (tendsto_sub_one_mul_dedekindZeta_nhdsGT K)).congr fun s ↦ ?_
    rw [Function.comp_apply, show ((s : ℂ) - 1) = ((s - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  refine ⟨max |Real.log (r / 2)| |Real.log (2 * r)|, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      (s - 1) * (dedekindZeta K (s : ℂ)).re ∈ Ioo (r / 2) (2 * r) :=
    hF.eventually (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hev, self_mem_nhdsWithin] with s hF_s hs1
  simp only [mem_Ioi] at hs1
  have hsm1 : (0 : ℝ) < s - 1 := by linarith
  obtain ⟨hlo, hhi⟩ := hF_s
  have hFpos : (0 : ℝ) < (s - 1) * (dedekindZeta K (s : ℂ)).re := by linarith
  have hζpos : (0 : ℝ) < (dedekindZeta K (s : ℂ)).re := (mul_pos_iff_of_pos_left hsm1).mp hFpos
  rw [one_div, Real.log_inv, sub_neg_eq_add,
    ← Real.log_mul hζpos.ne' hsm1.ne', mul_comm]
  exact abs_le_max_abs_abs (Real.log_lt_log (by linarith) hlo).le (Real.log_lt_log hFpos hhi).le

theorem log_minus_bounded_le_primeIdealZetaSum :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.log (1 / (s - 1)) - C
        ≤ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

theorem primeIdealZetaSum_le_log_plus_bounded :
    ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C₁, h₁⟩ := logDedekindZeta_sub_primeIdealZetaSum_bounded K
  obtain ⟨C₂, h₂⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C₁ + C₂, ?_⟩
  filter_upwards [h₁, h₂] with s hs₁ hs₂
  linarith [abs_le.mp hs₁, abs_le.mp hs₂]

theorem primeIdealZetaSum_univ_tendsto_log :
    Tendsto
      (fun s : ℝ ↦ primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s
        / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 1) :=
  tendsto_ratio_one_of_log_pm_bounded _
    (primeIdealZetaSum_le_log_plus_bounded K)
    (log_minus_bounded_le_primeIdealZetaSum K)

theorem primeIdealZetaSum_univ_tendsto_atTop :
    Tendsto (primeIdealZetaSum (univ : Set (Ideal (𝓞 K)))) (𝓝[>] 1) atTop := by
  have hL := tendsto_log_one_div_sub_one_atTop
  have hhalf : Tendsto (fun s : ℝ ↦ (1 / 2 : ℝ) * Real.log (1 / (s - 1))) (𝓝[>] 1) atTop :=
    hL.const_mul_atTop (by norm_num)
  refine tendsto_atTop_mono' _ ?_ hhalf
  filter_upwards [(primeIdealZetaSum_univ_tendsto_log K).eventually
      (Ioi_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num)), hL.eventually_gt_atTop 0] with s hs hpos
  exact ((lt_div_iff₀ hpos).mp hs).le

theorem primeIdealZetaSum_le_card_of_finite (hS : S.Finite)
    {s : ℝ} (hs : 0 < s) :
    primeIdealZetaSum S s ≤
      Nat.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := by
  have : Finite {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} :=
    (hS.subset fun _ hx ↦ hx.1).to_subtype
  have : Fintype {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := Fintype.ofFinite _
  rw [primeIdealZetaSum_def, tsum_fintype, Nat.card_eq_fintype_card]
  calc ∑ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
      ≤ ∑ _𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, (1 : ℝ) := by
        refine Finset.sum_le_sum fun 𝔭 _ ↦ Real.rpow_le_one_of_one_le_of_nonpos ?_ (by linarith)
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr
          (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact 𝔭.2.2.2)
    _ = (Fintype.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ S ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} : ℝ) := by simp

theorem tendsto_primeIdealZetaSum_div_univ_zero_of_le_const (U : Set (Ideal (𝓞 K))) (C : ℝ)
    (hbd : ∀ᶠ s in 𝓝[>] (1 : ℝ), primeIdealZetaSum U s ≤ C) :
    Tendsto (fun s : ℝ ↦ primeIdealZetaSum U s
      / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s) (𝓝[>] 1) (𝓝 0) := by
  have hUniv := primeIdealZetaSum_univ_tendsto_atTop K
  have hUnivPos : ∀ᶠ s in 𝓝[>] (1 : ℝ), 0 < primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s :=
    hUniv.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun _ ↦ 0)
    (h := fun s ↦ C / primeIdealZetaSum (univ : Set (Ideal (𝓞 K))) s)
    tendsto_const_nhds (tendsto_const_nhds.div_atTop hUniv) ?_ ?_
  · filter_upwards [hUnivPos] with s hpos
    exact div_nonneg (primeIdealZetaSum_nonneg U s) hpos.le
  · filter_upwards [hUnivPos, hbd] with s hpos hle
    exact div_le_div_of_nonneg_right hle hpos.le

theorem hasDirichletDensity_of_finite (hS : S.Finite) :
    HasDirichletDensity S 0 :=
  tendsto_primeIdealZetaSum_div_univ_zero_of_le_const K S _
    (eventually_nhdsWithin_of_forall fun _ hs ↦
      primeIdealZetaSum_le_card_of_finite K hS (zero_lt_one.trans hs))

theorem hasDirichletDensity_univ : HasDirichletDensity (univ : Set (Ideal (𝓞 K))) 1 := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(primeIdealZetaSum_univ_tendsto_atTop K).eventually_gt_atTop 0] with s hs
  exact (div_self hs.ne').symm

end Chebotarev

end

-- Frobenius.lean
noncomputable section

open NumberField
open scoped Pointwise

namespace Chebotarev

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def UnramifiedIn [IsGalois K L] (𝔭 : Ideal (𝓞 K)) : Prop :=
  𝔭 ≠ ⊥ ∧
    ∀ (𝔓 : Ideal (𝓞 L)) (_ : 𝔓.IsMaximal),
      𝔓.LiesOver 𝔭 → Algebra.IsUnramifiedAt (𝓞 K) 𝔓

theorem ne_bot_of_ramificationIdx_eq_one
    {𝔓 : Ideal (𝓞 L)}
    (hunr : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1) : 𝔓 ≠ ⊥ := by
  rintro rfl
  simp only [Ideal.under_bot, Ideal.ramificationIdx'_bot, zero_ne_one] at hunr

theorem UnramifiedIn.ne_bot [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} (hunr : UnramifiedIn K L 𝔭) : 𝔭 ≠ ⊥ :=
  hunr.1

theorem exists_prime_liesOver
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hnz : 𝔭 ≠ ⊥) :
    ∃ 𝔓 : Ideal (𝓞 L), 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥ := by
  obtain ⟨𝔓, hp, hcomap⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 L) 𝔭 (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp
        (FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))]
      exact bot_le)
  have : 𝔓.LiesOver 𝔭 := ⟨hcomap.symm⟩
  exact ⟨𝔓, hp, ⟨hcomap.symm⟩, Ideal.ne_bot_of_liesOver_of_ne_bot hnz 𝔓⟩

variable [NumberField K] [NumberField L]

theorem UnramifiedIn.ramificationIdx_eq_one [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} (hunr : UnramifiedIn K L 𝔭) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hP : 𝔓.LiesOver 𝔭) : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1 := by
  have := hP
  have h𝔓 : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) h𝔓
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 := hunr.2 𝔓 (‹𝔓.IsPrime›.isMaximal h𝔓) hP
  rw [Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot]
  exact Ideal.ramificationIdx_eq_one_of_isUnramifiedAt

theorem UnramifiedIn.finite_quotient [IsGalois K L]
    {𝔭 : Ideal (𝓞 K)} (hunr : UnramifiedIn K L 𝔭) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hP : 𝔓.LiesOver 𝔭) : Finite (𝓞 L ⧸ 𝔓) :=
  Ideal.finiteQuotientOfFreeOfNeBot 𝔓
    (ne_bot_of_ramificationIdx_eq_one K L (UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓 hP))

theorem inertiaGroup_trivial_of_unramified [IsGalois K L]
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (hunr : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1) :
    Ideal.inertia Gal(L/K) 𝔓 = ⊥ := by
  have hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L hunr
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot
  have : 𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  have : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  have : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  have : Algebra.IsSeparable (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
    let : Field (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.Quotient.field _
    let : Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  have : Finite (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.finiteQuotientOfFreeOfNeBot _ hpbot
  have hcard :
      Nat.card (Ideal.inertia Gal(L/K) 𝔓) =
        Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(L/K)) (𝔓.under (𝓞 K)) 𝔓,
      Ideal.ramificationIdxIn_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 Gal(L/K),
      ← Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot]
  rw [Subgroup.eq_bot_iff_card, hcard, hunr]

private instance faithfulSMul_galois [IsGalois K L] : FaithfulSMul Gal(L/K) (𝓞 L) :=
  IsGaloisGroup.faithful (𝓞 K)

theorem eq_arithFrobAt_of_isArithFrobAt [IsGalois K L]
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] [Finite (𝓞 L ⧸ 𝔓)]
    [Algebra.IsUnramifiedAt (𝓞 K) 𝔓]
    (σ : Gal(L/K)) (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    σ = arithFrobAt (𝓞 K) Gal(L/K) 𝔓 :=
  MulSemiringAction.toAlgHom_injective (𝓞 K) (𝓞 L) <|
    AlgHom.IsArithFrobAt.eq_of_isUnramifiedAt hσ
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) 𝔓.primeCompl_le_nonZeroDivisors

theorem isConj_of_isArithFrobAt [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (σ σ' : Gal(L/K)) (𝔓 𝔓' : Ideal (𝓞 L)) [𝔓.IsPrime] [𝔓'.IsPrime]
    (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) (hσ' : IsArithFrobAt (𝓞 K) σ' 𝔓')
    (hP : 𝔓.LiesOver 𝔭) (hP' : 𝔓'.LiesOver 𝔭) :
    IsConj σ σ' := by
  have := hP
  have := hP'
  have : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
  have : Finite (𝓞 L ⧸ 𝔓') := UnramifiedIn.finite_quotient K L hunr 𝔓' hP'
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    hunr.2 𝔓 (‹𝔓.IsPrime›.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓)) hP
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓' :=
    hunr.2 𝔓'
      (‹𝔓'.IsPrime›.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓')) hP'
  rw [eq_arithFrobAt_of_isArithFrobAt K L 𝔓 σ hσ,
    eq_arithFrobAt_of_isArithFrobAt K L 𝔓' σ' hσ']
  exact isConj_arithFrobAt (𝓞 K) Gal(L/K) 𝔓 𝔓' (hP.over.symm.trans hP'.over)

theorem exists_frobeniusClass [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭) :
    ∃ C : ConjClasses Gal(L/K),
      ∀ (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
        (_ : IsArithFrobAt (𝓞 K) σ 𝔓) (_ : 𝔓.LiesOver 𝔭),
        C = ConjClasses.mk σ := by
  obtain ⟨𝔓₀, hp₀, hlo₀, _⟩ :=
    exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := hp₀
  have : Finite (𝓞 L ⧸ 𝔓₀) := UnramifiedIn.finite_quotient K L hunr 𝔓₀ hlo₀
  refine ⟨ConjClasses.mk (arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀), fun σ 𝔓 _ hσ hP ↦ ?_⟩
  exact ConjClasses.mk_eq_mk_iff_isConj.mpr <|
    isConj_of_isArithFrobAt K L 𝔭 hunr (arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀) σ 𝔓₀ 𝔓
      (hσ := IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓₀) (hσ' := hσ)
      (hP := hlo₀) (hP' := hP)

def frobeniusClass [IsGalois K L] (𝔭 : Ideal (𝓞 K)) : ConjClasses Gal(L/K) :=
  open Classical in
  if h : 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 then
    have := h.1
    (exists_frobeniusClass K L 𝔭 h.2).choose
  else
    ConjClasses.mk 1

theorem frobeniusClass_eq_mk_of_isArithFrobAt [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hσ : IsArithFrobAt (𝓞 K) σ 𝔓)
    (hP : 𝔓.LiesOver 𝔭) :
    frobeniusClass K L 𝔭 = ConjClasses.mk σ := by
  rw [frobeniusClass, dif_pos ⟨‹𝔭.IsPrime›, hunr⟩]
  exact (exists_frobeniusClass K L 𝔭 hunr).choose_spec σ 𝔓 hσ hP

theorem orderOf_eq_finrank_of_isArithFrobAt
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ : Gal(L/K)) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h : Ideal.ramificationIdx' (𝔓.under (𝓞 K)) 𝔓 = 1)
    (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    orderOf σ = Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
  have hPbot : 𝔓 ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L h
  have hpbot : 𝔓.under (𝓞 K) ≠ ⊥ := Ideal.IsIntegral.comap_ne_bot (𝓞 K) hPbot
  have : 𝔓.IsMaximal := ‹𝔓.IsPrime›.isMaximal hPbot
  have : (𝔓.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓.under (𝓞 K)).IsPrime).isMaximal hpbot
  have : Finite (𝓞 L ⧸ 𝔓) := Ideal.finiteQuotientOfFreeOfNeBot 𝔓 hPbot
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    Ideal.ramificationIdx_eq_one_iff.mp
      ((Ideal.ramificationIdx'_eq_ramificationIdx (𝔓.under (𝓞 K)) 𝔓 hpbot).symm.trans h)
  rw [eq_arithFrobAt_of_isArithFrobAt K L 𝔓 σ hσ]
  let : Field (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ 𝔓) := Ideal.Quotient.field _
  have : Finite (𝓞 K ⧸ 𝔓.under (𝓞 K)) :=
    Ideal.finiteQuotientOfFreeOfNeBot (𝔓.under (𝓞 K)) hpbot
  have : Algebra.IsSeparable (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
    IsGalois.to_isSeparable
  have : Algebra.IsAlgebraic (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
    Algebra.IsAlgebraic.of_finite _ _
  let : Fintype (𝓞 K ⧸ 𝔓.under (𝓞 K)) := Fintype.ofFinite _
  set g₀ : MulAction.stabilizer Gal(L/K) 𝔓 :=
    ⟨arithFrobAt (𝓞 K) Gal(L/K) 𝔓,
      IsArithFrobAt.arithFrobAt_mem_stabilizer (𝓞 K) Gal(L/K) 𝔓⟩ with hg₀
  have hres :
      Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K) g₀ =
        FiniteField.frobeniusAlgEquivOfAlgebraic
          (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [hg₀, Ideal.Quotient.stabilizerHom_apply,
      FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ← Nat.card_eq_fintype_card]
    exact (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓).mk_apply b
  have hinj :
      Function.Injective (Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K)) := by
    rw [← MonoidHom.ker_eq_bot_iff, Ideal.Quotient.ker_stabilizerHom]
    show (Ideal.inertia Gal(L/K) 𝔓).subgroupOf (MulAction.stabilizer Gal(L/K) 𝔓) = ⊥
    rw [inertiaGroup_trivial_of_unramified K L 𝔓 h, Subgroup.bot_subgroupOf]
  calc
    orderOf (arithFrobAt (𝓞 K) Gal(L/K) 𝔓) = orderOf g₀ := by
      rw [hg₀, Subgroup.orderOf_mk]
    _ = orderOf (Ideal.Quotient.stabilizerHom 𝔓 (𝔓.under (𝓞 K)) Gal(L/K) g₀) :=
        (orderOf_injective _ hinj g₀).symm
    _ = orderOf (FiniteField.frobeniusAlgEquivOfAlgebraic
          (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓)) := by rw [hres]
    _ = Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) :=
        FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic _ _

theorem card_primesAbove_mul_finrank_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (𝔓₀ : Ideal (𝓞 L)) [𝔓₀.IsPrime] (hlo : 𝔓₀.LiesOver 𝔭) :
    Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
        * Module.finrank (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) (𝓞 L ⧸ 𝔓₀) =
      Nat.card Gal(L/K) := by
  have hpbot : 𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L hunr
  have he : Ideal.ramificationIdx' (𝔓₀.under (𝓞 K)) 𝔓₀ = 1 :=
    UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓₀ hlo
  have hP0bot : 𝔓₀ ≠ ⊥ := ne_bot_of_ramificationIdx_eq_one K L he
  have hunder : 𝔓₀.under (𝓞 K) = 𝔭 := hlo.over.symm
  have hp_under_bot : 𝔓₀.under (𝓞 K) ≠ ⊥ := hunder ▸ hpbot
  have : 𝔓₀.IsMaximal := ‹𝔓₀.IsPrime›.isMaximal hP0bot
  have : (𝔓₀.under (𝓞 K)).IsMaximal :=
    (inferInstance : (𝔓₀.under (𝓞 K)).IsPrime).isMaximal hp_under_bot
  have : Finite (𝓞 L ⧸ 𝔓₀) := UnramifiedIn.finite_quotient K L hunr 𝔓₀ hlo
  have : Algebra.IsSeparable (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) (𝓞 L ⧸ 𝔓₀) := by
    let : Field (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) := Ideal.Quotient.field _
    let : Field (𝓞 L ⧸ 𝔓₀) := Ideal.Quotient.field _
    exact IsGalois.to_isSeparable
  have : Finite (𝓞 K ⧸ 𝔓₀.under (𝓞 K)) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ hp_under_bot
  have H :=
    Ideal.ncard_primesOver_mul_card_inertia_mul_finrank
      (G := Gal(L/K)) (𝔓₀.under (𝓞 K)) 𝔓₀
  rw [inertiaGroup_trivial_of_unramified K L 𝔓₀ he, Subgroup.card_bot, mul_one,
      ← Ideal.inertiaDeg'_eq_inertiaDeg (𝔓₀.under (𝓞 K)) 𝔓₀,
      Ideal.inertiaDeg'_algebraMap (𝔓₀.under (𝓞 K)) 𝔓₀] at H
  have hset : (𝔓₀.under (𝓞 K)).primesOver (𝓞 L)
      = {𝔓 : Ideal (𝓞 L) | 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} := by
    ext 𝔓
    refine ⟨fun ⟨hp, hlo'⟩ ↦ ?_, fun ⟨hp, hlo', _⟩ ↦ ?_⟩
    · have := hlo'
      exact ⟨hp, hunder ▸ hlo', Ideal.ne_bot_of_liesOver_of_ne_bot hp_under_bot 𝔓⟩
    · exact ⟨hp, hunder ▸ hlo'⟩
  rwa [hset, ← Nat.card_coe_set_eq] at H

theorem finrank_residue_eq_orderOf
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ : Gal(L/K)) (C : ConjClasses Gal(L/K)) (hσ : ConjClasses.mk σ = C)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hCfrob : frobeniusClass K L 𝔭 = C)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hlo : 𝔓.LiesOver 𝔭) :
    Module.finrank (𝓞 K ⧸ 𝔓.under (𝓞 K)) (𝓞 L ⧸ 𝔓) = orderOf σ := by
  have hra := UnramifiedIn.ramificationIdx_eq_one K L hunr 𝔓 hlo
  have : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hlo
  obtain ⟨c, hc⟩ : IsConj (arithFrobAt (𝓞 K) Gal(L/K) 𝔓) σ := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj,
      ← frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 hunr _ 𝔓
        (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) hlo, hCfrob, hσ]
  rw [← hc.orderOf_eq, orderOf_eq_finrank_of_isArithFrobAt K L _ 𝔓 hra
    (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓)]

theorem card_primesAbove_mul_orderOf_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L]
    (σ : Gal(L/K)) (C : ConjClasses Gal(L/K)) (_hσ : ConjClasses.mk σ = C)
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (_hCfrob : frobeniusClass K L 𝔭 = C) :
    Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
        * orderOf σ =
      Nat.card Gal(L/K) := by
  obtain ⟨𝔓₀, hp₀, hlo₀, _⟩ :=
    exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  rw [← finrank_residue_eq_orderOf K L σ C _hσ 𝔭 hunr _hCfrob 𝔓₀ hlo₀]
  exact card_primesAbove_mul_finrank_eq K L 𝔭 hunr 𝔓₀ hlo₀

theorem finite_ramifiedIn [IsGalois K L] :
    {𝔭 : Ideal (𝓞 K) |
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭}.Finite := by
  let : Algebra (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  have : IsScalarTower (𝓞 K) (FractionRing (𝓞 K)) (FractionRing (𝓞 L)) :=
    FractionRing.isScalarTower_liftAlgebra (𝓞 K) (FractionRing (𝓞 L))
  have hbot : differentIdeal (𝓞 K) (𝓞 L) ≠ 0 := by
    rw [Ideal.zero_eq_bot]
    exact differentIdeal_ne_bot
  apply Set.Finite.subset
    ((Ideal.finite_factors hbot).image (fun v ↦ (v.asIdeal).under (𝓞 K)))
  rintro 𝔭 ⟨-, h𝔭bot, hnunr⟩
  simp only [UnramifiedIn, not_and, not_forall] at hnunr
  obtain ⟨𝔓, h𝔓max, h𝔓lo, h𝔓nu⟩ := hnunr h𝔭bot
  have := h𝔓max.isPrime
  have := h𝔓lo
  have h𝔓bot : 𝔓 ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot h𝔭bot 𝔓
  have hdvd : 𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    by_contra h
    exact h𝔓nu (not_dvd_differentIdeal_iff.mp h)
  exact ⟨⟨𝔓, h𝔓max.isPrime, h𝔓bot⟩, hdvd, h𝔓lo.over.symm⟩

section BadPrimesFinite

variable (m : ℕ)

omit [NumberField K] in

theorem exists_prime_dvd_natCast_mem
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (n : ℕ) (hn1 : 1 < n) (hmem : (n : 𝓞 K) ∈ 𝔭) :
    ∃ r : ℕ, r.Prime ∧ r ∣ n ∧ (r : 𝓞 K) ∈ 𝔭 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain ⟨r, hr, k, rfl⟩ := Nat.exists_prime_and_dvd (by lia : n ≠ 1)
    have hkpos : 0 < k := Nat.pos_of_ne_zero fun hk => by
      subst k
      simp only [mul_zero, Nat.not_lt_zero] at hn1
    have hcast : ((r * k : ℕ) : 𝓞 K) = (r : 𝓞 K) * (k : 𝓞 K) := by
      push_cast
      ring
    rw [hcast] at hmem
    rcases ‹𝔭.IsPrime›.mem_or_mem hmem with hrm | hkm
    · exact ⟨r, hr, ⟨k, rfl⟩, hrm⟩
    · by_cases hk1 : k = 1
      · subst hk1
        simp only [Nat.cast_one] at hkm
        exact absurd (Ideal.eq_top_of_isUnit_mem _ hkm isUnit_one) ‹𝔭.IsPrime›.ne_top
      · have hklt : k < r * k := (Nat.lt_mul_iff_one_lt_left hkpos).mpr hr.one_lt
        obtain ⟨s, hs, hsdvd, hsm⟩ := ih k hklt (by lia) hkm
        exact ⟨s, hs, hsdvd.trans ⟨r, by ring⟩, hsm⟩

theorem exists_primeFactor_natCast_mem_of_not_coprime
    [NeZero m] (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (hncop : ¬ (Ideal.absNorm 𝔭).Coprime m) :
    ∃ p ∈ m.primeFactors, (p : 𝓞 K) ∈ 𝔭 := by
  have hN0 : Ideal.absNorm 𝔭 ≠ 0 :=
    fun h ↦ h𝔭 (Ideal.absNorm_eq_zero_iff.mp h)
  have hN1' : Ideal.absNorm 𝔭 ≠ 1 :=
    fun h ↦ ‹𝔭.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  obtain ⟨r, hr, hrdvd, hrm⟩ :=
    exists_prime_dvd_natCast_mem K 𝔭 _ (by lia) (Ideal.absNorm_mem 𝔭)
  have hNdvd : Ideal.absNorm 𝔭 ∣ r ^ Module.finrank ℤ (𝓞 K) := by
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hrm)
    rw [Ideal.absNorm_span_singleton,
      show ((r : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (r : ℤ) by
        push_cast
        rfl,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
    exact hd
  obtain ⟨p, hp, hpdvd⟩ :=
    Nat.exists_prime_and_dvd (hncop : Nat.gcd (Ideal.absNorm 𝔭) m ≠ 1)
  have hpr : p ∣ r ^ Module.finrank ℤ (𝓞 K) :=
    (hpdvd.trans (Nat.gcd_dvd_left _ _)).trans hNdvd
  have hpeqr : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp (hp.dvd_of_dvd_pow hpr)
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpdvd.trans (Nat.gcd_dvd_right _ _), NeZero.ne m⟩,
    hpeqr ▸ hrm⟩

theorem finite_primes_natCast_mem (p : ℕ) (hp : p ≠ 0) :
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ (p : 𝓞 K) ∈ 𝔭}.Finite := by
  classical
  have hspan : (Ideal.span {(p : 𝓞 K)}) ≠ 0 := by
    simp only [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact_mod_cast hp
  have hfin := Ideal.finite_factors (R := 𝓞 K) hspan
  apply Set.Finite.ofFinset (hfin.toFinset.image (·.asIdeal))
  intro 𝔭
  simp only [Set.Finite.mem_toFinset, Finset.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact
      ⟨v.isPrime, v.ne_bot, (Ideal.dvd_iff_le.mp hv) (Ideal.mem_span_singleton_self _)⟩
  · rintro ⟨hprime, hne, hmem⟩
    exact
      ⟨⟨𝔭, hprime, hne⟩,
        Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem), rfl⟩

theorem finite_badPrimes [NeZero m] :
    {𝔭 : Ideal (𝓞 K) |
      𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (Ideal.absNorm 𝔭).Coprime m}.Finite := by
  classical
  refine Set.Finite.subset
    (Set.Finite.biUnion (s := (↑m.primeFactors : Set ℕ)) (Set.toFinite _) fun p _ ↦
      finite_primes_natCast_mem K p ?_)
    ?_
  · exact Nat.pos_of_mem_primeFactors (by assumption) |>.ne'
  · rintro 𝔭 ⟨hprime, hne, hncop⟩
    have := hprime
    obtain ⟨p, hp, hpmem⟩ := exists_primeFactor_natCast_mem_of_not_coprime K m 𝔭 hne hncop
    exact Set.mem_biUnion hp ⟨hprime, hne, hpmem⟩

end BadPrimesFinite

end Chebotarev

end

-- CyclotomicNormResidue.lean
noncomputable section

namespace Chebotarev

open NumberField

theorem cyclotomic_frobenius_acts_as_norm_power
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (𝔭 : Ideal (𝓞 K))
    [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭) (hcop : (Ideal.absNorm 𝔭).Coprime m)
    (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime] (hP : 𝔓.LiesOver 𝔭) :
    haveI : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
    ∀ ζ : L, ζ ∈ primitiveRoots m L →
      arithFrobAt (𝓞 K) Gal(L/K) 𝔓 ζ = ζ ^ Ideal.absNorm 𝔭 := by
  have : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 hP
  intro ζ hζmem
  set φ := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hζ : IsPrimitiveRoot ζ m := (mem_primitiveRoots (NeZero.pos m)).mp hζmem
  set z : 𝓞 L := hζ.toInteger
  have hzc : (algebraMap (𝓞 L) L) z = ζ := rfl
  have hzpow : z ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  set q := Ideal.absNorm 𝔭
  have h𝔭ne : 𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L hunr
  have hcopP : (Ideal.absNorm 𝔓).Coprime m := by
    rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔓 𝔭 ‹𝔭.IsPrime› h𝔭ne]
    exact Nat.Coprime.pow_left _ hcop
  have hN1 : Ideal.absNorm 𝔓 ≠ 1 := fun h ↦ ‹𝔓.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hmnotmem : (m : 𝓞 L) ∉ 𝔓 := by
    intro hmem
    have hd := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    rw [Ideal.absNorm_span_singleton, show ((m : ℕ) : 𝓞 L) = algebraMap ℤ (𝓞 L) (m : ℤ) by
        push_cast; rfl, Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
    exact hN1 ((hcopP.pow_right _).eq_one_of_dvd hd)
  have hqcard : q = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K)) := by
    change Ideal.absNorm 𝔭 = Nat.card (𝓞 K ⧸ 𝔓.under (𝓞 K))
    rw [show 𝔭 = 𝔓.under (𝓞 K) from Ideal.LiesOver.over (p := 𝔭) (P := 𝔓),
      Ideal.absNorm_apply, Submodule.cardQuot_apply]
  have key := (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓).apply_of_pow_eq_one hzpow hmnotmem
  rw [← hqcard] at key
  have hmap := congrArg (algebraMap (𝓞 L) L) key
  rwa [map_pow,
    show (algebraMap (𝓞 L) L) ((MulSemiringAction.toAlgHom (𝓞 K) (𝓞 L) φ) z) = φ ζ from rfl,
    hzc] at hmap

private theorem pow_natModEq_of_pow_eq {S : Type*} [CommRing S] [IsDomain S] {μ : S} {n : ℕ}
    [NeZero n] (hμ : IsPrimitiveRoot μ n) {a b : ℕ} (h : μ ^ a = μ ^ b) : a ≡ b [MOD n] :=
  hμ.eq_orderOf ▸ (hμ.isOfFinOrder (NeZero.ne n)).pow_eq_pow_iff_modEq.mp h

theorem autToPow_frobeniusClass_out
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr : UnramifiedIn K L 𝔭) (hcop : (Ideal.absNorm 𝔭).Coprime m) :
    hζ.autToPow K ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) =
      ZMod.unitOfCoprime (Ideal.absNorm 𝔭) hcop := by
  obtain ⟨𝔓, h𝔓prime, h𝔓lo, _⟩ := exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := h𝔓prime
  have := h𝔓lo
  have : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 h𝔓lo
  set φ : L ≃ₐ[K] L := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hclass : frobeniusClass K L 𝔭 = ConjClasses.mk φ :=
    frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 hunr φ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) h𝔓lo
  have hconj : IsConj ((frobeniusClass K L 𝔭).out) φ := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, ← hclass]
    exact Quotient.out_eq (frobeniusClass K L 𝔭)
  rw [isConj_iff_eq.mp ((hζ.autToPow K).map_isConj hconj)]
  have hact : φ ζ = ζ ^ Ideal.absNorm 𝔭 :=
    cyclotomic_frobenius_acts_as_norm_power K L m 𝔭 hunr hcop 𝔓 h𝔓lo ζ
      ((mem_primitiveRoots (NeZero.pos m)).mpr hζ)
  have hspec := hζ.autToPow_spec K φ
  rw [hact] at hspec
  apply Units.ext
  rw [ZMod.coe_unitOfCoprime, ← ZMod.natCast_zmod_val ((hζ.autToPow K φ : (ZMod m)ˣ) : ZMod m)]
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (pow_natModEq_of_pow_eq hζ hspec)

open scoped Pointwise in

private theorem smul_algebraMap_eq
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) [IsGalois K F]
    (σ : L ≃ₐ[K] L) (y : 𝓞 F) :
    haveI : IsScalarTower K F L := F.isScalarTower_mid'
    σ • (algebraMap (𝓞 F) (𝓞 L) y) = algebraMap (𝓞 F) (𝓞 L) ((σ.restrictNormal F) • y) := by
  have : IsScalarTower K F L := F.isScalarTower_mid'
  have hbridgeL : ∀ (g : L ≃ₐ[K] L) (x : 𝓞 L), ((g • x : 𝓞 L) : L) = g • (x : L) := fun g x ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := L ≃ₐ[K] L) (R := 𝓞 L) (S := L) g x 1).symm
  have hbridgeF : ∀ (g : F ≃ₐ[K] F) (z : 𝓞 F), ((g • z : 𝓞 F) : F) = g • ((z : F)) := fun g z ↦
    by simpa [Algebra.smul_def] using
      (smul_distrib_smul (G := F ≃ₐ[K] F) (R := 𝓞 F) (S := F) g z 1).symm
  have hcoe : ∀ z : 𝓞 F, ((algebraMap (𝓞 F) (𝓞 L) z : 𝓞 L) : L) = algebraMap F L (z : F) :=
    fun z ↦ by
      rw [RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L,
        RingOfIntegers.coe_eq_algebraMap, ← IsScalarTower.algebraMap_apply (𝓞 F) F L]
  rw [RingOfIntegers.ext_iff]
  change ((σ • algebraMap (𝓞 F) (𝓞 L) y : 𝓞 L) : L)
      = ((algebraMap (𝓞 F) (𝓞 L) ((σ.restrictNormal F) • y) : 𝓞 L) : L)
  rw [hbridgeL, hcoe y, hcoe ((σ.restrictNormal F) • y), hbridgeF, AlgEquiv.smul_def,
    AlgEquiv.smul_def, AlgEquiv.restrictNormal_commutes]

private theorem isArithFrobAt_restrictNormal
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) [IsGalois K F] (σ : L ≃ₐ[K] L)
    (𝔓 : Ideal (𝓞 L)) (hσ : IsArithFrobAt (𝓞 K) σ 𝔓) :
    haveI : IsScalarTower K F L := F.isScalarTower_mid'
    IsArithFrobAt (𝓞 K) (σ.restrictNormal F) (𝔓.under (𝓞 F)) := by
  have : IsScalarTower K F L := F.isScalarTower_mid'
  intro y
  rw [Ideal.under_under 𝔓, Ideal.under, Ideal.mem_comap, map_sub, map_pow,
    show (MulSemiringAction.toAlgHom (𝓞 K) (𝓞 F) (σ.restrictNormal F)) y
        = (σ.restrictNormal F) • y from rfl, ← smul_algebraMap_eq K L F σ y]
  exact hσ (algebraMap (𝓞 F) (𝓞 L) y)

private theorem unramifiedIn_intermediateField
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (F : IntermediateField K L) [IsGalois K F]
    (𝔭 : Ideal (𝓞 K)) (hunr : UnramifiedIn K L 𝔭) :
    UnramifiedIn K (↥F) 𝔭 := by
  have : IsScalarTower K F L := F.isScalarTower_mid'
  have : IsScalarTower (𝓞 K) (𝓞 F) (𝓞 L) := inferInstance
  refine ⟨hunr.1, fun 𝔮 h𝔮max h𝔮lo ↦ ?_⟩
  have := h𝔮lo
  have := h𝔮max.isPrime
  obtain ⟨𝔓, h𝔓prime, h𝔓lo, -⟩ := exists_prime_liesOver (↥F) L 𝔮
    (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔮)
  have := h𝔓prime
  have := h𝔓lo
  have : 𝔓.LiesOver 𝔭 := ⟨by rw [← Ideal.under_under (B := 𝓞 F) 𝔓, h𝔓lo.over.symm, h𝔮lo.over.symm]⟩
  have : Algebra.IsUnramifiedAt (𝓞 K) 𝔓 :=
    hunr.2 𝔓 (h𝔓prime.isMaximal (Ideal.ne_bot_of_liesOver_of_ne_bot hunr.1 𝔓)) inferInstance
  exact Algebra.IsUnramifiedAt.of_liesOver (𝓞 K) 𝔮 𝔓

private theorem frobeniusClass_fixedField_eq_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    frobeniusClass K (↥(IntermediateField.fixedField H)) 𝔭 = ConjClasses.mk 1 := by
  set F := IntermediateField.fixedField H with hF
  have : IsScalarTower K F L := F.isScalarTower_mid'
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  obtain ⟨𝔓, h𝔓p, h𝔓lo, -⟩ := exists_prime_liesOver K L 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := h𝔓p
  have := h𝔓lo
  have : Finite (𝓞 L ⧸ 𝔓) := UnramifiedIn.finite_quotient K L hunr 𝔓 h𝔓lo
  set σ : L ≃ₐ[K] L := arithFrobAt (𝓞 K) Gal(L/K) 𝔓
  have hclass : frobeniusClass K L 𝔭 = ConjClasses.mk σ :=
    frobeniusClass_eq_mk_of_isArithFrobAt K L 𝔭 hunr σ 𝔓
      (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓) h𝔓lo
  have hconj : IsConj σ ((frobeniusClass K L 𝔭).out) := by
    rw [← ConjClasses.mk_eq_mk_iff_isConj, hclass.symm]
    exact (Quotient.out_eq (frobeniusClass K L 𝔭)).symm
  have hσeq : σ = (frobeniusClass K L 𝔭).out := by
    obtain ⟨c, hc⟩ := hconj
    rw [SemiconjBy, mul_comm' (c : Gal(L/K)) σ] at hc
    exact mul_right_cancel hc
  have hσfix : σ ∈ F.fixingSubgroup := by
    rw [hF, IntermediateField.fixingSubgroup_fixedField]
    exact hσeq ▸ hmem
  have hrestr : σ.restrictNormal F = 1 :=
    MonoidHom.mem_ker.mp <| (IntermediateField.restrictNormalHom_ker F).ge hσfix
  have h𝔮lo : (𝔓.under (𝓞 F)).LiesOver 𝔭 :=
    ⟨by rw [← Ideal.under_under (B := 𝓞 F) 𝔓]; exact h𝔓lo.over⟩
  have := h𝔮lo
  have hfrobF : IsArithFrobAt (𝓞 K) (σ.restrictNormal F) (𝔓.under (𝓞 F)) :=
    isArithFrobAt_restrictNormal K L F σ 𝔓 (IsArithFrobAt.arithFrobAt (𝓞 K) Gal(L/K) 𝔓)
  rw [frobeniusClass_eq_mk_of_isArithFrobAt K (↥F) 𝔭 (unramifiedIn_intermediateField K L F 𝔭 hunr)
    (σ.restrictNormal F) (𝔓.under (𝓞 F)) hfrobF h𝔮lo, hrestr]

private theorem finrank_residue_fixedField_eq_one
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI : NumberField (IntermediateField.fixedField H) :=
      NumberField.of_intermediateField _
    ∀ 𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
      Module.finrank (𝓞 K ⧸ 𝔮.under (𝓞 K)) (𝓞 ↥(IntermediateField.fixedField H) ⧸ 𝔮) = 1 := by
  set F := IntermediateField.fixedField H
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  have hunrF : UnramifiedIn K (↥F) 𝔭 := unramifiedIn_intermediateField K L F 𝔭 hunr
  have hfc : frobeniusClass K (↥F) 𝔭 = ConjClasses.mk (1 : Gal(↥F/K)) :=
    frobeniusClass_fixedField_eq_one K L H 𝔭 hunr hmem
  intro 𝔮 h𝔮p h𝔮lo
  have := h𝔮p
  have := h𝔮lo
  rw [finrank_residue_eq_orderOf K (↥F) (1 : Gal(↥F/K)) (ConjClasses.mk 1) rfl 𝔭 hunrF hfc 𝔮
    h𝔮lo, orderOf_one]

private theorem card_primesOver_fixedField_eq_finrank
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    Nat.card {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)) //
        𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} =
      Module.finrank K ↥(IntermediateField.fixedField H) := by
  set F := IntermediateField.fixedField H
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  have hunrF : UnramifiedIn K (↥F) 𝔭 := unramifiedIn_intermediateField K L F 𝔭 hunr
  have hresdeg := finrank_residue_fixedField_eq_one K L H 𝔭 hunr hmem
  obtain ⟨𝔮₀, h𝔮₀p, h𝔮₀lo, -⟩ := exists_prime_liesOver K (↥F) 𝔭 (UnramifiedIn.ne_bot K L hunr)
  have := h𝔮₀p
  have := h𝔮₀lo
  have hcard := card_primesAbove_mul_finrank_eq K (↥F) 𝔭 hunrF 𝔮₀ h𝔮₀lo
  rw [hresdeg 𝔮₀ h𝔮₀p h𝔮₀lo, mul_one] at hcard
  rw [hcard, IsGalois.card_aut_eq_finrank K (↥F)]

private theorem absNorm_eq_of_liesOver_fixedField
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (hunr : UnramifiedIn K L 𝔭)
    (hmem : ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI : NumberField (IntermediateField.fixedField H) :=
      NumberField.of_intermediateField _
    ∀ 𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
      Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭 := by
  set F := IntermediateField.fixedField H
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  have hresdeg := finrank_residue_fixedField_eq_one K L H 𝔭 hunr hmem
  intro 𝔮 h𝔮p h𝔮lo
  have := h𝔮p
  have := h𝔮lo
  have hinert : (𝔮.under (𝓞 K)).inertiaDeg' 𝔮 = 1 := by
    rw [Ideal.inertiaDeg'_algebraMap]
    exact hresdeg 𝔮 h𝔮p h𝔮lo
  have hunder : 𝔮.under (𝓞 K) = 𝔭 := h𝔮lo.over.symm
  rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔮 (𝔮.under (𝓞 K)) inferInstance
    (hunder ▸ UnramifiedIn.ne_bot K L hunr), hinert, pow_one, hunder]

section CoprimeRestrictedComparison

variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (m : ℕ) [NeZero m]

private theorem primeIdealZetaSum_unramified_coprime_div_log_tendsto_one :
    Filter.Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
          / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  set Uc : Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m}
  set D : Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ (UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m)}
  have hdisj : Disjoint Uc D :=
    Set.disjoint_left.mpr fun 𝔭 hc hd ↦ hd.2.2 ⟨hc.2.1, hc.2.2⟩
  have hcover : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ Uc ∪ D := fun 𝔭 hp hne ↦ by
    by_cases h : UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m
    · exact Or.inl ⟨hp, h.1, h.2⟩
    · exact Or.inr ⟨hp, hne, h⟩
  have hDfin : D.Finite := by
    refine ((finite_ramifiedIn K L).union (finite_badPrimes K m)).subset ?_
    rintro 𝔭 ⟨hp, hne, hnot⟩
    by_cases hunr : UnramifiedIn K L 𝔭
    · exact Or.inr ⟨hp, hne, fun hcop ↦ hnot ⟨hunr, hcop⟩⟩
    · exact Or.inl ⟨hp, hne, hunr⟩
  obtain ⟨CD, hCD⟩ : ∃ CD : ℝ, ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), primeIdealZetaSum D s ≤ CD := by
    refine ⟨Nat.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ D ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    exact primeIdealZetaSum_le_card_of_finite K hDfin (by linarith)
  have hDzero : Filter.Tendsto (fun s : ℝ ↦ primeIdealZetaSum D s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
    have hL := tendsto_log_one_div_sub_one_atTop
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CD))
    filter_upwards [hCD, hL.eventually_gt_atTop 0] with s hub hLpos
    have hDnn : 0 ≤ primeIdealZetaSum D s := by
      rw [primeIdealZetaSum_def]
      exact tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (div_nonneg hDnn hLpos.le)]
    gcongr
  have hcomb : Filter.Tendsto (fun s : ℝ ↦
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s / Real.log (1 / (s - 1))
        - primeIdealZetaSum D s / Real.log (1 / (s - 1))) (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
    simpa using (primeIdealZetaSum_univ_tendsto_log K).sub hDzero
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hadd : primeIdealZetaSum Uc s + primeIdealZetaSum D s =
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s := by
    rw [← primeIdealZetaSum_union_of_disjoint hdisj hs,
      primeIdealZetaSum_eq_univ_of_forall_prime_mem hcover s]
  rw [← sub_div, ← hadd, add_sub_cancel_right]

omit [IsGalois K L] [NeZero m] in

private theorem finite_primesLiesOver_ne_bot (F : IntermediateField K L) [IsGalois K F]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] :
    haveI : NumberField F := NumberField.of_intermediateField F
    Finite {𝔮 : Ideal (𝓞 ↥F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} := by
  have : NumberField F := NumberField.of_intermediateField F
  have : Finite (𝔭.primesOver (𝓞 ↥F)) :=
    (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 ↥F)).to_subtype
  refine Finite.of_injective (β := 𝔭.primesOver (𝓞 ↥F)) (fun y ↦ ⟨y.1, y.2.1, y.2.2.1⟩)
    fun a b hab ↦ Subtype.ext ?_
  exact congrArg (Subtype.val : 𝔭.primesOver (𝓞 ↥F) → _) hab

omit [NeZero m] in

private theorem primeIdealZetaSum_under_eq_finrank_mul [IsMulCommutative Gal(L/K)]
    (H : Subgroup Gal(L/K))
    (hsplit : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → UnramifiedIn K L 𝔭 → (Ideal.absNorm 𝔭).Coprime m →
      Nat.card {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)) //
          𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} = Module.finrank K ↥(IntermediateField.fixedField H)
        ∧ ∀ 𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 →
            Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭)
    {s : ℝ} (hs : 1 < s) :
    haveI : IsGalois K (IntermediateField.fixedField H) :=
      IsGalois.of_fixedField_normal_subgroup H
    haveI : NumberField (IntermediateField.fixedField H) := NumberField.of_intermediateField _
    primeIdealZetaSum {𝔮 : Ideal (𝓞 ↥(IntermediateField.fixedField H)) | 𝔮.IsPrime ∧
        UnramifiedIn K L (𝔮.under (𝓞 K)) ∧ (Ideal.absNorm (𝔮.under (𝓞 K))).Coprime m} s
      = (Module.finrank K ↥(IntermediateField.fixedField H) : ℝ) * primeIdealZetaSum
          {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s := by
  set F := IntermediateField.fixedField H
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  set U : Set (Ideal (𝓞 K)) :=
    {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m}
  set V : Set (Ideal (𝓞 F)) :=
    {𝔮 | 𝔮.IsPrime ∧ UnramifiedIn K L (𝔮.under (𝓞 K)) ∧ (Ideal.absNorm (𝔮.under (𝓞 K))).Coprime m}
  set IU := {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ U ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}
  set IV := {𝔮 : Ideal (𝓞 F) // 𝔮 ∈ V ∧ 𝔮.IsPrime ∧ 𝔮 ≠ ⊥}
  have hφ_mem : ∀ 𝔮 : IV, (𝔮.1.under (𝓞 K)) ∈ U ∧ (𝔮.1.under (𝓞 K)).IsPrime
      ∧ (𝔮.1.under (𝓞 K)) ≠ ⊥ := fun 𝔮 ↦ by
    have := 𝔮.2.2.1
    exact ⟨⟨inferInstance, 𝔮.2.1.2.1, 𝔮.2.1.2.2⟩, inferInstance,
      Ideal.IsIntegral.comap_ne_bot (𝓞 K) 𝔮.2.2.2⟩
  set φ : IV → IU := fun 𝔮 ↦ ⟨𝔮.1.under (𝓞 K), hφ_mem 𝔮⟩
  set e := Equiv.sigmaFiberEquiv φ
  have hsummSig : Summable (fun p : Σ 𝔭 : IU, {𝔮 : IV // φ 𝔮 = 𝔭} ↦
      (Ideal.absNorm (e p).1 : ℝ) ^ (-s)) :=
    (e.summable_iff (f := fun 𝔮 : IV ↦ (Ideal.absNorm 𝔮.1 : ℝ) ^ (-s))).mpr
      (summable_prime_absNorm_rpow V hs)
  rw [primeIdealZetaSum_def, ← e.tsum_eq (fun 𝔮 : IV ↦ (Ideal.absNorm (𝔮.1) : ℝ) ^ (-s)),
    hsummSig.tsum_sigma, primeIdealZetaSum_def, ← tsum_mul_left]
  refine tsum_congr (fun 𝔭 ↦ ?_)
  have := 𝔭.2.2.1
  have hfibeq : {𝔮 : IV // φ 𝔮 = 𝔭} ≃
      {𝔮 : Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭.1 ∧ 𝔮 ≠ ⊥} :=
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.2.1, ⟨(Subtype.ext_iff.mp x.2).symm⟩, x.1.2.2.2⟩
      invFun := fun y ↦ ⟨⟨y.1, ⟨y.2.1, by
          have := y.2.1
          have := y.2.2.1
          exact (y.2.2.1.over ▸ 𝔭.2.1.2 : UnramifiedIn K L (y.1.under (𝓞 K)) ∧
            (Ideal.absNorm (y.1.under (𝓞 K))).Coprime m)⟩, y.2.1, y.2.2.2⟩,
        Subtype.ext (haveI := y.2.2.1; y.2.2.1.over.symm)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hconst : ∀ x : {𝔮 : IV // φ 𝔮 = 𝔭}, (Ideal.absNorm (e ⟨𝔭, x⟩).1 : ℝ) ^ (-s)
      = (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun x ↦ by
    change (Ideal.absNorm x.1.1 : ℝ) ^ (-s) = (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)
    rw [(hsplit 𝔭.1 𝔭.2.2.1 𝔭.2.1.2.1 𝔭.2.1.2.2).2 x.1.1 x.1.2.2.1 ⟨(Subtype.ext_iff.mp x.2).symm⟩]
  have : 𝔭.1.IsMaximal := 𝔭.2.2.1.isMaximal 𝔭.2.2.2
  have : Finite {𝔮 : Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭.1 ∧ 𝔮 ≠ ⊥} :=
    finite_primesLiesOver_ne_bot K L F 𝔭.1
  have : Finite {𝔮 : IV // φ 𝔮 = 𝔭} := Finite.of_equiv _ hfibeq.symm
  rw [tsum_congr hconst, tsum_const, Nat.card_congr hfibeq,
    (hsplit 𝔭.1 𝔭.2.2.1 𝔭.2.1.2.1 𝔭.2.1.2.2).1, nsmul_eq_mul, mul_comm]

omit [NeZero m] in

private theorem finrank_mul_unramified_coprime_le_univ
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (hH : ∀ 𝔭 : Ideal (𝓞 K), ∀ _ : 𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H)
    {s : ℝ} (hs : 1 < s) :
    (Module.finrank K ↥(IntermediateField.fixedField H) : ℝ) *
        primeIdealZetaSum
          {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
      ≤ primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 ↥(IntermediateField.fixedField H)))) s := by
  set F := IntermediateField.fixedField H
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  have hsplit : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → UnramifiedIn K L 𝔭 → (Ideal.absNorm 𝔭).Coprime m →
      Nat.card {𝔮 : Ideal (𝓞 F) // 𝔮.IsPrime ∧ 𝔮.LiesOver 𝔭 ∧ 𝔮 ≠ ⊥} = Module.finrank K ↥F
        ∧ ∀ 𝔮 : Ideal (𝓞 F), 𝔮.IsPrime → 𝔮.LiesOver 𝔭 → Ideal.absNorm 𝔮 = Ideal.absNorm 𝔭 :=
    fun 𝔭 h𝔭p h𝔭unr h𝔭cop ↦
      ⟨card_primesOver_fixedField_eq_finrank K L H 𝔭 h𝔭unr
          (hH 𝔭 h𝔭p (UnramifiedIn.ne_bot K L h𝔭unr) h𝔭unr h𝔭cop),
        absNorm_eq_of_liesOver_fixedField K L H 𝔭 h𝔭unr
          (hH 𝔭 h𝔭p (UnramifiedIn.ne_bot K L h𝔭unr) h𝔭unr h𝔭cop)⟩
  rw [← primeIdealZetaSum_under_eq_finrank_mul K L m H hsplit hs]
  exact primeIdealZetaSum_le_of_subset (Set.subset_univ _) hs

private theorem finrank_fixedField_le_one_of_forall_frobenius_mem_of_coprime
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (hH : ∀ 𝔭 : Ideal (𝓞 K), ∀ _ : 𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    Module.finrank K (IntermediateField.fixedField H) ≤ 1 := by
  set F := IntermediateField.fixedField H
  have : IsGalois K F := IsGalois.of_fixedField_normal_subgroup H
  have : NumberField F := NumberField.of_intermediateField F
  set d : ℕ := Module.finrank K ↥F
  rw [← Nat.cast_le (α := ℝ), Nat.cast_one]
  set A : ℝ → ℝ := fun s ↦ primeIdealZetaSum
    {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧ (Ideal.absNorm 𝔭).Coprime m} s
  set B : ℝ → ℝ := fun s ↦
    primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 ↥F))) s
  have hAtend : Filter.Tendsto (fun s ↦ A s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    primeIdealZetaSum_unramified_coprime_div_log_tendsto_one K L m
  have hBtend : Filter.Tendsto (fun s ↦ B s / Real.log (1 / (s - 1)))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    primeIdealZetaSum_univ_tendsto_log (↥F)
  have hLpos : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1), 0 < Real.log (1 / (s - 1)) :=
    tendsto_log_one_div_sub_one_atTop.eventually_gt_atTop 0
  have hev : ∀ᶠ s in nhdsWithin 1 (Set.Ioi 1),
      (d : ℝ) * (A s / Real.log (1 / (s - 1))) ≤ B s / Real.log (1 / (s - 1)) := by
    filter_upwards [hLpos, self_mem_nhdsWithin] with s hLs hs1
    simp only [Set.mem_Ioi] at hs1
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (finrank_mul_unramified_coprime_le_univ K L m H hH hs1) hLs.le
  have hlim := le_of_tendsto_of_tendsto (hAtend.const_mul (d : ℝ)) hBtend hev
  simpa using hlim

theorem subgroup_eq_top_of_forall_frobenius_mem_of_coprime
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m] (H : Subgroup Gal(L/K))
    (hH : ∀ 𝔭 : Ideal (𝓞 K), ∀ _ : 𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      (Ideal.absNorm 𝔭).Coprime m → ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    H = ⊤ := by
  rw [← Subgroup.card_eq_iff_eq_top]
  have hfk : Module.finrank K (IntermediateField.fixedField H) = 1 :=
    le_antisymm (finrank_fixedField_le_one_of_forall_frobenius_mem_of_coprime K L m H hH)
      Module.finrank_pos
  have htower := Module.finrank_mul_finrank K (IntermediateField.fixedField H) L
  rw [hfk, one_mul] at htower
  rw [IsGalois.card_aut_eq_finrank K L, ← htower, IntermediateField.finrank_fixedField_eq_card H]

end CoprimeRestrictedComparison

theorem subgroup_eq_top_of_forall_frobenius_mem
    (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (H : Subgroup Gal(L/K))
    (hH : ∀ 𝔭 : Ideal (𝓞 K), ∀ _ : 𝔭.IsPrime, 𝔭 ≠ ⊥ → UnramifiedIn K L 𝔭 →
      ((frobeniusClass K L 𝔭).out : L ≃ₐ[K] L) ∈ H) :
    H = ⊤ :=
  subgroup_eq_top_of_forall_frobenius_mem_of_coprime K L 1 H
    fun 𝔭 hp hne hunr _ ↦ hH 𝔭 hp hne hunr

end Chebotarev

end
open NumberField
open scoped Classical nonZeroDivisors

private def IdealCountHyp : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (c : ℕ) [NeZero c] (S : Subgroup (ZMod c)ˣ),
    (∀ a ∈ S, ∃ I : (Ideal (𝓞 K))⁰,
      (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c) = (a : ZMod c)) →
    ∃ κ C : ℝ, ∀ a ∈ S, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
        (Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod c) = (a : ZMod c)} : ℝ) - κ * N| ≤
          C * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)


-- ZetaProduct.lean
noncomputable section

open NumberField

namespace Chebotarev



abbrev galoisCharacter
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Type _ := Gal(L/K) →* ℂˣ

open Classical in

noncomputable def galoisCharacterOnIdeal (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) : ℂ :=
  ∏ 𝔭 ∈ (UniqueFactorizationMonoid.normalizedFactors 𝔞).toFinset,
    (if UnramifiedIn K L 𝔭 then (χ (frobeniusClass K L 𝔭).out : ℂ) else 0)
      ^ (UniqueFactorizationMonoid.normalizedFactors 𝔞).count 𝔭

open Classical in

private theorem galoisCharacterOnIdeal_eq_map_prod
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) :
    galoisCharacterOnIdeal K L χ 𝔞 =
      ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
        (fun 𝔭 ↦ if UnramifiedIn K L 𝔭 then (χ (frobeniusClass K L 𝔭).out : ℂ) else 0)).prod := by
  rw [galoisCharacterOnIdeal, Finset.prod_multiset_map_count]

open Classical in

theorem galoisCharacterOnIdeal_apply_prime
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    galoisCharacterOnIdeal K L χ 𝔭 =
      if UnramifiedIn K L 𝔭 then (χ (frobeniusClass K L 𝔭).out : ℂ) else 0 := by
  rw [galoisCharacterOnIdeal_eq_map_prod, UniqueFactorizationMonoid.normalizedFactors_irreducible
    (Ideal.prime_of_isPrime h𝔭 ‹_›).irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]

theorem galoisCharacterOnIdeal_mul
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {𝔞 𝔟 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) :
    galoisCharacterOnIdeal K L χ (𝔞 * 𝔟) =
      galoisCharacterOnIdeal K L χ 𝔞 * galoisCharacterOnIdeal K L χ 𝔟 := by
  rw [galoisCharacterOnIdeal_eq_map_prod, galoisCharacterOnIdeal_eq_map_prod,
    galoisCharacterOnIdeal_eq_map_prod, UniqueFactorizationMonoid.normalizedFactors_mul h𝔞 h𝔟,
    Multiset.map_add, Multiset.prod_add]

@[simp] theorem galoisCharacterOnIdeal_one
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) :
    galoisCharacterOnIdeal K L χ ⊤ = 1 := by
  rw [galoisCharacterOnIdeal_eq_map_prod, ← Ideal.one_eq_top,
    UniqueFactorizationMonoid.normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]

private theorem norm_galoisCharacter_out
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (c : ConjClasses Gal(L/K)) :
    ‖(χ c.out : ℂ)‖ = 1 :=
  (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite c.out)).norm_eq_one

open Classical in

private theorem norm_galoisCharacterOnIdeal_le_one
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) :
    ‖galoisCharacterOnIdeal K L χ 𝔞‖ ≤ 1 := by
  rw [galoisCharacterOnIdeal, norm_prod]
  refine Finset.prod_le_one (fun i _ ↦ norm_nonneg _) (fun 𝔭 _ ↦ ?_)
  rw [norm_pow]
  by_cases h : UnramifiedIn K L 𝔭
  · rw [if_pos h, norm_galoisCharacter_out, one_pow]
  · rw [if_neg h, norm_zero]
    exact zero_pow_le_one _

theorem exists_artinLSeries_eulerProduct_abelian
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb : IsMulCommutative Gal(L/K)] (χ : galoisCharacter K L) :
    ∀ s : ℂ, 1 < s.re →
      (∏' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹)
        = ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
            galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  intro s hs
  set w : Ideal (𝓞 K) → ℂ := galoisCharacterOnIdeal K L χ with hw
  rw [← weighted_eulerProduct_eq_tsum K (s := s) hs w (galoisCharacterOnIdeal_one K L χ)
    (fun {𝔞 𝔟} h𝔞 h𝔟 ↦ galoisCharacterOnIdeal_mul K L χ h𝔞 h𝔟)
    (norm_galoisCharacterOnIdeal_le_one K L χ)]
  set g : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} →
      {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} := fun 𝔭 ↦ ⟨𝔭.1, 𝔭.2.1, 𝔭.2.2.ne_bot⟩ with hg
  set f : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} → ℂ :=
    fun 𝔭 ↦ (1 - w 𝔭.1 * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ with hf
  have hg_inj : Function.Injective g := fun _ _ hab ↦
    Subtype.ext (congrArg (fun x : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦ x.1) hab)
  have hsupp : Function.mulSupport f ⊆ Set.range g := by
    intro 𝔭 hmem
    simp only [Function.mem_mulSupport, hf] at hmem
    have := 𝔭.2.1
    have hunr : UnramifiedIn K L 𝔭.1 := by
      by_contra hnr
      apply hmem
      rw [hw, galoisCharacterOnIdeal_apply_prime K L χ 𝔭.1 𝔭.2.2, if_neg hnr, zero_mul, sub_zero,
        inv_one]
    exact ⟨⟨𝔭.1, 𝔭.2.1, hunr⟩, rfl⟩
  rw [← hg_inj.tprod_eq hsupp]
  refine tprod_congr fun 𝔭 ↦ ?_
  simp only [hf, hg, hw]
  have := 𝔭.2.1
  rw [galoisCharacterOnIdeal_apply_prime K L χ 𝔭.1 𝔭.2.2.ne_bot, if_pos 𝔭.2.2]

private theorem prod_one_sub_nthRoots (f : ℕ) (hf : 0 < f) (Y : ℂ) :
    ∏ ζ ∈ Polynomial.nthRootsFinset f (1 : ℂ), (1 - ζ * Y) = 1 - Y ^ f := by
  rw [← (Complex.isPrimitiveRoot_exp f hf.ne').pow_sub_pow_eq_prod_sub_mul 1 Y hf, one_pow]

private noncomputable def charEval {G : Type*} [CommGroup G] [Finite G] (σ : G) :
    (G →* ℂˣ) →* ℂˣ := (CommGroup.monoidHomMonoidHomEquiv G ℂ).symm σ

private theorem charEval_apply {G : Type*} [CommGroup G] [Finite G] (σ : G) (φ : G →* ℂˣ) :
    charEval σ φ = φ σ := by rw [charEval, CommGroup.monoidHomMonoidHomEquiv_symm_apply_apply]

private theorem charEval_ker_card {G : Type*} [CommGroup G] [Finite G] (σ : G) :
    Nat.card (charEval σ).ker = Nat.card G / orderOf σ := by
  have h1 : (charEval σ).ker = (MonoidHom.domRestrictHom (Subgroup.zpowers σ) ℂˣ).ker := by
    ext φ
    simp only [MonoidHom.mem_ker, MonoidHom.domRestrictHom_apply,
      MonoidHom.domRestrict_eq_one_iff]
    refine ⟨fun hφ y hy ↦ ?_, fun hφ ↦ ?_⟩
    · rw [charEval_apply] at hφ
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
      rw [map_zpow, hφ, one_zpow]
    · rw [charEval_apply]
      exact hφ σ (Subgroup.mem_zpowers σ)
  rw [h1, CommGroup.card_domRestrictHom_ker]
  have hpos : 0 < orderOf σ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have key : Nat.card G = Nat.card (G ⧸ Subgroup.zpowers σ) * orderOf σ := by
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.zpowers σ), Nat.card_zpowers]
  rw [key, Nat.mul_div_cancel _ hpos]

open Finset in

private theorem prod_galoisCharacter_one_sub {G : Type*} [CommGroup G] [Finite G]
    [Fintype (G →* ℂˣ)] (σ : G) (Y : ℂ) :
    ∏ χ : G →* ℂˣ, (1 - ((χ σ : ℂˣ) : ℂ) * Y)
      = (1 - Y ^ orderOf σ) ^ (Nat.card G / orderOf σ) := by
  classical
  set f := orderOf σ with hf
  have hfpos : 0 < f := orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  set evC : (G →* ℂˣ) →* ℂ := (Units.coeHom ℂ).comp (charEval σ) with hevC
  have hevC_apply : ∀ χ : G →* ℂˣ, evC χ = ((χ σ : ℂˣ) : ℂ) := fun χ ↦ by
    rw [hevC, MonoidHom.comp_apply, Units.coeHom_apply, charEval_apply]
  have hfib1 : #{χ : G →* ℂˣ | evC χ = 1} = Nat.card (charEval σ).ker := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun χ ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, MonoidHom.mem_ker, hevC_apply]
    rw [Units.val_eq_one, ← charEval_apply σ χ]
  have huniform : ∀ c ∈ Set.range evC, #{χ : G →* ℂˣ | evC χ = c} = Nat.card (charEval σ).ker := by
    intro c hc
    rw [MonoidHom.card_fiber_eq_of_mem_range evC hc (⟨1, map_one _⟩ : (1 : ℂ) ∈ Set.range evC),
      hfib1]
  set t : Finset ℂ := Polynomial.nthRootsFinset f (1 : ℂ) with ht
  have hmaps : ∀ χ ∈ (Finset.univ : Finset (G →* ℂˣ)), evC χ ∈ t := by
    intro χ _
    rw [ht, Polynomial.mem_nthRootsFinset hfpos, hevC_apply,
      ← Units.val_pow_eq_pow_val, ← map_pow, pow_orderOf_eq_one, map_one, Units.val_one]
  have hsub : Finset.univ.image evC ⊆ t := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨χ, _, rfl⟩ := hc
    exact hmaps χ (Finset.mem_univ χ)
  have hcardG : Nat.card G = (Finset.univ.image evC).card * Nat.card (charEval σ).ker := by
    have hsum := Finset.card_eq_sum_card_image evC (Finset.univ : Finset (G →* ℂˣ))
    rw [show (Finset.univ : Finset (G →* ℂˣ)).card = Nat.card (G →* ℂˣ) by
      rw [Nat.card_eq_fintype_card, Finset.card_univ],
      CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity] at hsum
    rw [hsum, Finset.sum_congr rfl (fun c hc ↦ huniform c ?_), Finset.sum_const, smul_eq_mul]
    rw [Finset.mem_image] at hc
    obtain ⟨χ, _, rfl⟩ := hc
    exact Set.mem_range_self χ
  have himgcard : (Finset.univ.image evC).card = f := by
    have hdvd : f ∣ Nat.card G := orderOf_dvd_natCard σ
    have hkereq : Nat.card (charEval σ).ker = Nat.card G / f := charEval_ker_card σ
    rw [hkereq] at hcardG
    exact Nat.eq_of_mul_eq_mul_right (hkereq ▸ Nat.card_pos)
      (by rw [← hcardG, Nat.mul_div_cancel' hdvd])
  have himg : Finset.univ.image evC = t :=
    Finset.eq_of_subset_of_card_le hsub
      (by rw [himgcard, ht, (Complex.isPrimitiveRoot_exp f hfpos.ne').card_nthRootsFinset])
  have hfiber := Finset.prod_fiberwise_of_maps_to' (s := (Finset.univ : Finset (G →* ℂˣ)))
    (t := t) (g := evC) (f := fun c : ℂ ↦ 1 - c * Y) hmaps
  have hLHS : ∏ χ : G →* ℂˣ, (1 - ((χ σ : ℂˣ) : ℂ) * Y)
      = ∏ χ : G →* ℂˣ, (1 - evC χ * Y) :=
    Finset.prod_congr rfl fun χ _ ↦ by rw [hevC_apply]
  rw [hLHS, ← hfiber]
  have hinner : ∀ c ∈ t, (∏ _χ ∈ {χ ∈ (Finset.univ : Finset (G →* ℂˣ)) | evC χ = c},
      (1 - c * Y)) = (1 - c * Y) ^ Nat.card (charEval σ).ker := by
    intro c hc
    have hrange : c ∈ Set.range evC := by
      rw [← himg, Finset.mem_image] at hc
      obtain ⟨χ, _, rfl⟩ := hc
      exact Set.mem_range_self χ
    rw [Finset.prod_const, huniform c hrange]
  rw [Finset.prod_congr rfl hinner, charEval_ker_card σ, Finset.prod_pow, ht,
    prod_one_sub_nthRoots f hfpos Y]

private theorem cpow_neg_absNorm_eq_pow {a b : ℕ} (f : ℕ) (s : ℂ)
    (h : b = a ^ f) : ((b : ℂ)) ^ (-s) = ((a : ℂ) ^ (-s)) ^ f := by
  rw [h, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul]

theorem dedekindZeta_local_factor_eq_product_artin_local
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr : UnramifiedIn K L 𝔭) (s : ℂ) (_hs : 1 < s.re) :
    ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥},
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹
      = ∏' χ : galoisCharacter K L,
        (1 - (χ (frobeniusClass K L 𝔭).out : ℂ) * (Ideal.absNorm 𝔭 : ℂ) ^ (-s))⁻¹ := by
  classical
  open scoped IsMulCommutative in
  let : CommGroup Gal(L/K) := inferInstance
  set σ : Gal(L/K) := (frobeniusClass K L 𝔭).out
  set Y : ℂ := (Ideal.absNorm 𝔭 : ℂ) ^ (-s) with hY
  set f : ℕ := orderOf σ with hf
  have : Fintype Gal(L/K) := Fintype.ofFinite _
  have : Fintype (Gal(L/K) →* ℂˣ) := Fintype.ofFinite _
  have hfpos : 0 < f := hf ▸ orderOf_pos_iff.mpr (isOfFinOrder_of_finite σ)
  have hcount : Nat.card {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥}
      = Nat.card Gal(L/K) / f := by
    have hmul := card_primesAbove_mul_orderOf_eq K L σ (frobeniusClass K L 𝔭)
      (Quotient.out_eq _) 𝔭 _hunr rfl
    rw [← hf] at hmul
    exact (Nat.div_eq_of_eq_mul_left hfpos hmul.symm).symm
  have hRHS : (∏' χ : galoisCharacter K L,
        (1 - ((χ σ : ℂˣ) : ℂ) * Y)⁻¹)
      = ((1 - Y ^ f) ^ (Nat.card Gal(L/K) / f))⁻¹ := by
    rw [tprod_fintype, Finset.prod_inv_distrib, prod_galoisCharacter_one_sub σ Y, hf]
  have hpbot : 𝔭 ≠ ⊥ := UnramifiedIn.ne_bot K L _hunr
  have : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal hpbot
  have : Finite (𝔭.primesOver (𝓞 L)) := (IsDedekindDomain.primesOver_finite 𝔭 (𝓞 L)).to_subtype
  have : Finite {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} :=
    Finite.of_injective
      (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} ↦
        (⟨𝔓.1, 𝔓.2.1, 𝔓.2.2.1⟩ : 𝔭.primesOver (𝓞 L)))
      fun _ _ hab ↦ Subtype.ext (congrArg (fun P : 𝔭.primesOver (𝓞 L) => P.val) hab)
  have : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥} := Fintype.ofFinite _
  have hterm : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver 𝔭 ∧ 𝔓 ≠ ⊥},
      (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ = (1 - Y ^ f)⁻¹ := by
    intro 𝔓
    have := 𝔓.2.1
    have hlo : 𝔓.1.LiesOver 𝔭 := 𝔓.2.2.1
    have hdeg : (𝔓.1.under (𝓞 K)).inertiaDeg' 𝔓.1 = f := by
      rw [Ideal.inertiaDeg'_algebraMap, hf]
      exact finrank_residue_eq_orderOf K L σ (frobeniusClass K L 𝔭) (Quotient.out_eq _)
        𝔭 _hunr rfl 𝔓.1 hlo
    have : 𝔓.1.LiesOver (𝔓.1.under (𝓞 K)) := Ideal.over_under (A := 𝓞 K) (P := 𝔓.1)
    have hpubot : 𝔓.1.under (𝓞 K) ≠ ⊥ := hlo.over ▸ hpbot
    have : (𝔓.1.under (𝓞 K)).IsPrime := hlo.over ▸ ‹𝔭.IsPrime›
    have hnorm : Ideal.absNorm 𝔓.1 = Ideal.absNorm 𝔭 ^ f := by
      rw [Ideal.absNorm_eq_pow_inertiaDeg'_of_liesOver 𝔓.1 (𝔓.1.under (𝓞 K)) inferInstance hpubot,
        hdeg, ← hlo.over]
    rw [cpow_neg_absNorm_eq_pow f s hnorm, hY]
  rw [tprod_congr hterm, tprod_fintype, Finset.prod_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcount, hRHS, Nat.card_eq_fintype_card, inv_pow]

open Classical in

noncomputable def frobeniusIdeal (K L : Type) [Field K] [NumberField K] [Field L]
    [NumberField L] [Algebra K L] [IsGalois K L] [IsMulCommutative Gal(L/K)]
    (𝔞 : Ideal (𝓞 K)) : Gal(L/K) :=
  letI : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
    (fun 𝔭 ↦ (frobeniusClass K L 𝔭).out)).prod

open Classical in

@[simp] theorem frobeniusIdeal_apply_prime
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) :
    frobeniusIdeal K L 𝔭 = (frobeniusClass K L 𝔭).out := by
  let : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobeniusIdeal, UniqueFactorizationMonoid.normalizedFactors_irreducible
    (Ideal.prime_of_isPrime h𝔭 ‹_›).irreducible, normalize_eq, Multiset.map_singleton,
    Multiset.prod_singleton]

theorem frobeniusIdeal_mul
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] {𝔞 𝔟 : Ideal (𝓞 K)} (h𝔞 : 𝔞 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥) :
    frobeniusIdeal K L (𝔞 * 𝔟) = frobeniusIdeal K L 𝔞 * frobeniusIdeal K L 𝔟 := by
  let : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobeniusIdeal, frobeniusIdeal, frobeniusIdeal,
    UniqueFactorizationMonoid.normalizedFactors_mul h𝔞 h𝔟, Multiset.map_add, Multiset.prod_add]

@[simp] theorem frobeniusIdeal_one
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] :
    frobeniusIdeal K L ⊤ = 1 := by
  let : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  rw [frobeniusIdeal, ← Ideal.one_eq_top, UniqueFactorizationMonoid.normalizedFactors_one,
    Multiset.map_zero, Multiset.prod_zero]

open Classical in

theorem galoisCharacterOnIdeal_eq_char_frobeniusIdeal
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) {𝔞 : Ideal (𝓞 K)}
    (hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) :
    galoisCharacterOnIdeal K L χ 𝔞 = (χ (frobeniusIdeal K L 𝔞) : ℂ) := by
  let : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
  have hfrob : (χ (frobeniusIdeal K L 𝔞) : ℂ) =
      ((UniqueFactorizationMonoid.normalizedFactors 𝔞).map
        (fun 𝔭 ↦ (χ (frobeniusClass K L 𝔭).out : ℂ))).prod := by
    rw [frobeniusIdeal, map_multiset_prod, ← Units.coeHom_apply, map_multiset_prod,
      Multiset.map_map, Multiset.map_map]
    rfl
  rw [galoisCharacterOnIdeal_eq_map_prod, hfrob]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun 𝔭 h𝔭 ↦ ?_)
  rw [if_pos (hU 𝔭 h𝔭)]

open Classical in

private theorem unramifiedIn_of_mem_normalizedFactors_of_galoisCharacterOnIdeal_ne_zero
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {𝔞 𝔭 : Ideal (𝓞 K)} (h : galoisCharacterOnIdeal K L χ 𝔞 ≠ 0)
    (h𝔭 : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞) : UnramifiedIn K L 𝔭 := by
  by_contra hnr
  refine h ?_
  rw [galoisCharacterOnIdeal_eq_map_prod]
  exact Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨𝔭, h𝔭, if_neg hnr⟩)

open Classical in

theorem card_valueFibre_eq_card_unramifiedSupported_frobeniusValueFibre
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (ζ : ℂ) (hζ : ζ ≠ 0) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = ζ}
        = Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ} := by
  refine Nat.card_congr (Equiv.subtypeEquivRight fun 𝔞 ↦ and_congr_right fun h𝔞 ↦
    and_congr_right fun _hN ↦ ?_)
  constructor
  · intro hval
    have hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭 :=
      fun 𝔭 ↦ unramifiedIn_of_mem_normalizedFactors_of_galoisCharacterOnIdeal_ne_zero K L χ
        (hval ▸ hζ)
    exact ⟨hU, by rwa [← galoisCharacterOnIdeal_eq_char_frobeniusIdeal K L m χ hU]⟩
  · rintro ⟨hU, hfrob⟩
    rw [galoisCharacterOnIdeal_eq_char_frobeniusIdeal K L m χ hU]
    exact hfrob

theorem charFibre_mem_range {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (ζ : ℂˣ)
    (hζ : ζ ^ orderOf χ = 1) :
    ∃ g : G, χ g = ζ := by
  classical
  have : NeZero (orderOf χ) := ⟨(orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)).ne'⟩
  have : Finite (MonoidHom.range χ) :=
    Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  have hpow : ∀ g : G, (χ g) ^ orderOf χ = 1 := fun g ↦ by
    rw [← MonoidHom.pow_apply, pow_orderOf_eq_one, MonoidHom.one_apply]
  have hsub : MonoidHom.range χ ≤ rootsOfUnity (orderOf χ) ℂ := by
    rintro x ⟨g, rfl⟩
    exact (mem_rootsOfUnity (orderOf χ) (χ g)).mpr (hpow g)
  have hpowexp : ∀ g : G, (χ g) ^ Monoid.exponent (MonoidHom.range χ) = 1 := fun g ↦ by
    have hmem : χ g ∈ MonoidHom.range χ := ⟨g, rfl⟩
    simpa using congrArg Subtype.val (Monoid.pow_exponent_eq_one (⟨χ g, hmem⟩ : MonoidHom.range χ))
  have hoe : orderOf χ = Monoid.exponent (MonoidHom.range χ) := by
    apply Nat.dvd_antisymm
    · rw [orderOf_dvd_iff_pow_eq_one]
      exact MonoidHom.ext fun g ↦ by simpa [MonoidHom.pow_apply] using hpowexp g
    · rw [Monoid.exponent_dvd_iff_forall_pow_eq_one]
      rintro ⟨x, g, rfl⟩
      exact Subtype.ext (by simpa [Subgroup.coe_pow] using hpow g)
  have heq : MonoidHom.range χ = rootsOfUnity (orderOf χ) ℂ :=
    Subgroup.eq_of_le_of_card_ge hsub (by
      rw [Complex.card_rootsOfUnity, hoe,
        IsCyclic.exponent_eq_card (α := MonoidHom.range χ)])
  exact χ.mem_range.mp (heq ▸ (mem_rootsOfUnity (orderOf χ) ζ).mpr hζ)

theorem card_charFibre_eq_card_ker {G : Type*} [CommGroup G] [Finite G] (χ : G →* ℂˣ) (ζ : ℂˣ)
    (hζ : ζ ^ orderOf χ = 1) :
    Nat.card {g : G // χ g = ζ} = Nat.card (MonoidHom.ker χ) := by
  obtain ⟨g₀, hg₀⟩ := charFibre_mem_range χ ζ hζ
  refine Nat.card_congr ((Equiv.subtypeEquivProp ?_).trans (χ.fiberEquivKer g₀))
  ext g
  simp [Set.mem_preimage, hg₀]

section GapBAssembly

private theorem unramifiedIn_of_coprime_absNorm
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥) (hcop : (Ideal.absNorm 𝔭).Coprime m) :
    UnramifiedIn K L 𝔭 := by
  classical
  refine ⟨h𝔭, fun 𝔓 h𝔓max h𝔓lo ↦ ?_⟩
  have := h𝔓lo
  have : 𝔓.IsPrime := h𝔓max.isPrime
  rw [← not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L)]
  intro hdvd
  obtain ⟨ζ, hζ⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot K L
    (Set.mem_singleton m) (NeZero.ne m)
  set ζ𝓞 : 𝓞 L := hζ.toInteger with hζ𝓞
  have hpow : ζ𝓞 ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hdvd_pol : minpoly (𝓞 K) ζ𝓞 ∣ Polynomial.X ^ m - 1 := by
    refine minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral ζ𝓞) ?_
    simp [hpow]
  obtain ⟨g, hg⟩ := hdvd_pol
  have hkey : (m : 𝓞 L) * ζ𝓞 ^ (m - 1)
      = Polynomial.aeval ζ𝓞 (Polynomial.derivative (minpoly (𝓞 K) ζ𝓞))
        * Polynomial.aeval ζ𝓞 g := by
    have hder := congrArg (Polynomial.aeval ζ𝓞 ∘ Polynomial.derivative) hg
    simp only [Function.comp_apply, Polynomial.derivative_one,
      Polynomial.derivative_X_pow, Polynomial.derivative_mul, map_sub, map_mul, map_add,
      map_pow, Polynomial.aeval_X, minpoly.aeval, zero_mul, add_zero,
      sub_zero, Polynomial.aeval_C] at hder
    simpa using hder
  have hadj : Algebra.adjoin K {algebraMap (𝓞 L) L ζ𝓞} = ⊤ := by
    have : algebraMap (𝓞 L) L ζ𝓞 = ζ := hζ.coe_toInteger
    rw [this]
    exact IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  have hdiff_dvd : differentIdeal (𝓞 K) (𝓞 L)
      ∣ Ideal.span {Polynomial.aeval ζ𝓞 (Polynomial.derivative (minpoly (𝓞 K) ζ𝓞))} :=
    ⟨conductor (𝓞 K) ζ𝓞, by
      rw [← conductor_mul_differentIdeal (𝓞 K) K L ζ𝓞 hadj]; ring⟩
  have hmem : (m : 𝓞 L) * ζ𝓞 ^ (m - 1) ∈ 𝔓 := by
    rw [hkey]
    exact Ideal.mul_mem_right _ _
      ((Ideal.dvd_iff_le.mp (dvd_trans hdvd hdiff_dvd)) (Ideal.mem_span_singleton_self _))
  have hm𝔓 : ((m : ℕ) : 𝓞 L) ∈ 𝔓 := by
    rcases ‹𝔓.IsPrime›.mem_or_mem hmem with h | h
    · exact h
    · exact absurd (Ideal.eq_top_of_isUnit_mem _ h
        ((IsUnit.of_pow_eq_one hpow (NeZero.ne m)).pow _)) ‹𝔓.IsPrime›.ne_top
  have hm𝔭 : ((m : ℕ) : 𝓞 K) ∈ 𝔭 := by
    have hmap : algebraMap (𝓞 K) (𝓞 L) ((m : ℕ) : 𝓞 K) ∈ 𝔓 := by
      rwa [map_natCast]
    rw [h𝔓lo.over]
    exact Ideal.mem_comap.mpr hmap
  have hdvd_norm : Ideal.absNorm 𝔭 ∣ m ^ Module.finrank ℤ (𝓞 K) := by
    have hle : Ideal.span {((m : ℕ) : 𝓞 K)} ≤ 𝔭 :=
      (Ideal.span_singleton_le_iff_mem _).mpr hm𝔭
    have hd := Ideal.absNorm_dvd_absNorm_of_le hle
    rwa [Ideal.absNorm_span_singleton, show ((m : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (m : ℤ) by
        push_cast; rfl,
      Algebra.norm_algebraMap, Int.natAbs_pow, Int.natAbs_natCast] at hd
  exact absurd (Ideal.absNorm_eq_one_iff.mp
      (Nat.eq_one_of_dvd_coprimes (hcop.pow_right _) dvd_rfl hdvd_norm))
    ‹𝔭.IsPrime›.ne_top

private theorem autToPow_frobeniusIdeal
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (𝔠 : Ideal (𝓞 K)) (h𝔠 : 𝔠 ≠ ⊥)
    (hcop : (Ideal.absNorm 𝔠).Coprime m) :
    hζ.autToPow K (frobeniusIdeal K L 𝔠) = ZMod.unitOfCoprime (Ideal.absNorm 𝔠) hcop := by
  classical
  revert h𝔠 hcop
  induction 𝔠 using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact fun h𝔠 _ ↦ absurd rfl h𝔠
  | h₂ u hu =>
      intro _ hcop
      obtain rfl : u = ⊤ := Ideal.isUnit_iff.mp hu
      rw [frobeniusIdeal_one, map_one]
      exact Units.ext (by simp [ZMod.coe_unitOfCoprime])
  | h₃ a p ha hp ih =>
      intro hpa hcop
      have hp' : p ≠ ⊥ := hp.ne_zero
      have ha' : a ≠ ⊥ := ha
      have : p.IsPrime := Ideal.isPrime_of_prime hp
      have hsplit : Ideal.absNorm (p * a) = Ideal.absNorm p * Ideal.absNorm a :=
        map_mul Ideal.absNorm p a
      have hcp : (Ideal.absNorm p).Coprime m :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro _ rfl) (hsplit ▸ hcop)
      have hca : (Ideal.absNorm a).Coprime m :=
        Nat.Coprime.coprime_dvd_left (Dvd.intro_left _ rfl) (hsplit ▸ hcop)
      rw [frobeniusIdeal_mul K L hp' ha', map_mul,
        frobeniusIdeal_apply_prime K L p hp',
        autToPow_frobeniusClass_out K L m hζ p
          (unramifiedIn_of_coprime_absNorm K L m p hp' hcp) hcp,
        ih ha' hca]
      exact Units.ext (by push_cast [ZMod.coe_unitOfCoprime, hsplit]; ring)

open nonZeroDivisors in

private theorem card_good_fibre_eq_card_residue
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
    [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    {ζ : L} (hζ : IsPrimitiveRoot ζ m) (h : Gal(L/K)) (X : ℕ) :
    Nat.card {𝔠 : Ideal (𝓞 K) // 𝔠 ≠ ⊥ ∧ Ideal.absNorm 𝔠 ≤ X ∧
        (Ideal.absNorm 𝔠).Coprime m ∧ frobeniusIdeal K L 𝔠 = h}
      = Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ X ∧
        ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m))
          = ((hζ.autToPow K h : (ZMod m)ˣ) : ZMod m)} := by
  classical
  refine Nat.card_congr
    { toFun := fun 𝔠 ↦ ⟨⟨𝔠.1, mem_nonZeroDivisors_of_ne_zero 𝔠.2.1⟩, 𝔠.2.2.1, by
        obtain ⟨𝔠, h0, hX, hcp, hfr⟩ := 𝔠
        subst hfr
        rw [autToPow_frobeniusIdeal K L m hζ 𝔠 h0 hcp, ZMod.coe_unitOfCoprime]⟩
      invFun := fun I ↦ ⟨(I.1 : Ideal (𝓞 K)), ?_⟩
      left_inv := fun 𝔠 ↦ Subtype.ext rfl
      right_inv := fun I ↦ Subtype.ext (Subtype.ext rfl) }
  have h0 : (I.1 : Ideal (𝓞 K)) ≠ ⊥ := by
    simpa using nonZeroDivisors.coe_ne_zero I.1
  have hcp : (Ideal.absNorm (I.1 : Ideal (𝓞 K))).Coprime m := by
    refine (ZMod.isUnit_iff_coprime _ m).mp ?_
    rw [I.2.2]
    exact (hζ.autToPow K h).isUnit
  have hfr : frobeniusIdeal K L (I.1 : Ideal (𝓞 K)) = h := by
    refine hζ.autToPow_injective (K := K) ?_
    rw [autToPow_frobeniusIdeal K L m hζ _ h0 hcp]
    exact Units.ext (by rw [ZMod.coe_unitOfCoprime, I.2.2])
  exact ⟨h0, I.2.1, hcp, hfr⟩

private noncomputable def badPart (K : Type) [Field K] [NumberField K] (m : ℕ)
    (𝔞 : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter
    fun 𝔭 ↦ ¬(Ideal.absNorm 𝔭).Coprime m).prod

private noncomputable def goodPart (K : Type) [Field K] [NumberField K] (m : ℕ)
    (𝔞 : Ideal (𝓞 K)) : Ideal (𝓞 K) :=
  ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter
    fun 𝔭 ↦ (Ideal.absNorm 𝔭).Coprime m).prod

section BadGoodSplit

variable (K : Type) [Field K] [NumberField K] (m : ℕ)

private theorem prod_filter_normalizedFactors_ne_bot (𝔞 : Ideal (𝓞 K))
    (p : Ideal (𝓞 K) → Prop) [DecidablePred p] :
    ((UniqueFactorizationMonoid.normalizedFactors 𝔞).filter p).prod ≠ ⊥ :=
  Multiset.prod_ne_zero fun h0 ↦ (UniqueFactorizationMonoid.prime_of_normalized_factor _
    (Multiset.mem_of_mem_filter h0)).ne_zero rfl

private theorem goodPart_mul_badPart (𝔞 : Ideal (𝓞 K)) (h𝔞 : 𝔞 ≠ ⊥) :
    goodPart K m 𝔞 * badPart K m 𝔞 = 𝔞 := by
  rw [goodPart, badPart, ← Multiset.prod_add, Multiset.filter_add_not]
  exact Ideal.prod_normalizedFactors_eq_self h𝔞

private theorem badPart_ne_bot (𝔞 : Ideal (𝓞 K)) : badPart K m 𝔞 ≠ ⊥ :=
  prod_filter_normalizedFactors_ne_bot K 𝔞 _

private theorem goodPart_ne_bot (𝔞 : Ideal (𝓞 K)) : goodPart K m 𝔞 ≠ ⊥ :=
  prod_filter_normalizedFactors_ne_bot K 𝔞 _

private theorem absNorm_goodPart_coprime (𝔞 : Ideal (𝓞 K)) :
    (Ideal.absNorm (goodPart K m 𝔞)).Coprime m := by
  rw [goodPart, map_multiset_prod]
  refine Multiset.prod_induction (fun n : ℕ ↦ n.Coprime m) _
    (fun a b ha hb ↦ Nat.Coprime.mul_left ha hb) (Nat.coprime_one_left m) fun n hn ↦ ?_
  obtain ⟨𝔭, h𝔭, rfl⟩ := Multiset.mem_map.mp hn
  exact (Multiset.mem_filter.mp h𝔭).2

private theorem mem_factors_badPart {𝔞 : Ideal (𝓞 K)} {𝔭 : Ideal (𝓞 K)}
    (h𝔭 : 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors (badPart K m 𝔞)) :
    𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞 ∧ ¬(Ideal.absNorm 𝔭).Coprime m := by
  classical
  rw [badPart, UniqueFactorizationMonoid.normalizedFactors_prod_of_prime (fun 𝔮 h𝔮 ↦
    UniqueFactorizationMonoid.prime_of_normalized_factor _
      (Multiset.mem_of_mem_filter h𝔮))] at h𝔭
  exact ⟨Multiset.mem_of_mem_filter h𝔭, (Multiset.mem_filter.mp h𝔭).2⟩

private theorem coprime_absNorm_of_mem_factors_of_coprime {𝔠 : Ideal (𝓞 K)}
    (hcop : (Ideal.absNorm 𝔠).Coprime m) {𝔮 : Ideal (𝓞 K)}
    (h𝔮 : 𝔮 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠) :
    (Ideal.absNorm 𝔮).Coprime m :=
  Nat.Coprime.coprime_dvd_left
    (Ideal.absNorm_dvd_absNorm_of_le
      (Ideal.le_of_dvd (UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors h𝔮))) hcop

private theorem goodPart_mul_eq {𝔠 𝔟 : Ideal (𝓞 K)} (h𝔠 : 𝔠 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hc : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, (Ideal.absNorm 𝔭).Coprime m)
    (hb : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    goodPart K m (𝔠 * 𝔟) = 𝔠 := by
  classical
  rw [goodPart, UniqueFactorizationMonoid.normalizedFactors_mul h𝔠 h𝔟, Multiset.filter_add,
    Multiset.filter_eq_self.mpr hc, Multiset.filter_eq_nil.mpr hb, add_zero]
  exact Ideal.prod_normalizedFactors_eq_self h𝔠

private theorem badPart_mul_eq {𝔠 𝔟 : Ideal (𝓞 K)} (h𝔠 : 𝔠 ≠ ⊥) (h𝔟 : 𝔟 ≠ ⊥)
    (hc : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, (Ideal.absNorm 𝔭).Coprime m)
    (hb : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    badPart K m (𝔠 * 𝔟) = 𝔟 := by
  classical
  rw [badPart, UniqueFactorizationMonoid.normalizedFactors_mul h𝔠 h𝔟, Multiset.filter_add,
    Multiset.filter_eq_nil.mpr (fun 𝔭 h𝔭 ↦ not_not.mpr (hc 𝔭 h𝔭)),
    Multiset.filter_eq_self.mpr hb, zero_add]
  exact Ideal.prod_normalizedFactors_eq_self h𝔟

end BadGoodSplit

end GapBAssembly

section FibrePartition

open UniqueFactorizationMonoid in

private theorem card_fibre_eq_card_good_fibre
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (g : Gal(L/K)) (N : ℕ) {𝔟 : Ideal (𝓞 K)} (h𝔟 : 𝔟 ≠ ⊥)
    (hbU : ∀ 𝔭 ∈ normalizedFactors 𝔟, UnramifiedIn K L 𝔭)
    (hbn : ∀ 𝔭 ∈ normalizedFactors 𝔟, ¬(Ideal.absNorm 𝔭).Coprime m) :
    Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobeniusIdeal K L 𝔞 = g ∧ badPart K m 𝔞 = 𝔟}
        = Nat.card {𝔠 : Ideal (𝓞 K) // 𝔠 ≠ ⊥ ∧ Ideal.absNorm 𝔠 ≤ N / Ideal.absNorm 𝔟 ∧
            (Ideal.absNorm 𝔠).Coprime m ∧ frobeniusIdeal K L 𝔠 = g * (frobeniusIdeal K L 𝔟)⁻¹} := by
  classical
  have hNb : 0 < Ideal.absNorm 𝔟 :=
    Nat.pos_of_ne_zero fun h ↦ h𝔟 (Ideal.absNorm_eq_zero_iff.mp h)
  refine Nat.card_congr
    { toFun := fun 𝔞 ↦ ⟨goodPart K m 𝔞.1, goodPart_ne_bot K m 𝔞.1, ?_, ?_, ?_⟩
      invFun := fun 𝔠 ↦ ⟨𝔠.1 * 𝔟, ?_, ?_, ?_, ?_, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · obtain ⟨𝔞, h0, hN, _, _, hbad⟩ := 𝔞
    have hgood : goodPart K m 𝔞 * 𝔟 = 𝔞 := hbad ▸ goodPart_mul_badPart K m 𝔞 h0
    refine (Nat.le_div_iff_mul_le hNb).mpr ?_
    rw [← map_mul Ideal.absNorm, hgood]
    exact hN
  · exact absNorm_goodPart_coprime K m 𝔞.1
  · obtain ⟨𝔞, h0, _, _, hfr, hbad⟩ := 𝔞
    have hgood : goodPart K m 𝔞 * 𝔟 = 𝔞 := hbad ▸ goodPart_mul_badPart K m 𝔞 h0
    refine eq_mul_inv_of_mul_eq ?_
    rw [← frobeniusIdeal_mul K L (goodPart_ne_bot K m 𝔞) h𝔟, hgood, hfr]
  · exact mul_ne_zero 𝔠.2.1 h𝔟
  · obtain ⟨𝔠, h0, hN, _, _⟩ := 𝔠
    rw [map_mul Ideal.absNorm]
    exact (Nat.le_div_iff_mul_le hNb).mp hN
  · obtain ⟨𝔠, h0, _, hcop, _⟩ := 𝔠
    intro 𝔭 h𝔭
    rw [normalizedFactors_mul h0 h𝔟, Multiset.mem_add] at h𝔭
    rcases h𝔭 with h𝔭 | h𝔭
    · have : 𝔭.IsPrime := Ideal.isPrime_of_prime (prime_of_normalized_factor _ h𝔭)
      exact unramifiedIn_of_coprime_absNorm K L m 𝔭
        (prime_of_normalized_factor _ h𝔭).ne_zero
        (coprime_absNorm_of_mem_factors_of_coprime K m hcop h𝔭)
    · exact hbU 𝔭 h𝔭
  · obtain ⟨𝔠, h0, _, _, hfr⟩ := 𝔠
    rw [frobeniusIdeal_mul K L h0 h𝔟, hfr, inv_mul_cancel_right]
  · obtain ⟨𝔠, h0, _, hcop, _⟩ := 𝔠
    exact badPart_mul_eq K m h0 h𝔟
      (fun 𝔭 h𝔭 ↦ coprime_absNorm_of_mem_factors_of_coprime K m hcop h𝔭) hbn
  · rintro ⟨𝔞, h0, _, _, _, hbad⟩
    apply Subtype.ext
    simp only
    rw [← hbad, goodPart_mul_badPart K m 𝔞 h0]
  · rintro ⟨𝔠, h0, _, hcop, _⟩
    apply Subtype.ext
    simp only
    exact goodPart_mul_eq K m h0 h𝔟
      (fun 𝔭 h𝔭 ↦ coprime_absNorm_of_mem_factors_of_coprime K m hcop h𝔭) hbn

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
  [IsCyclotomicExtension {m} K L]

open UniqueFactorizationMonoid in

private def IsBadPart (N : ℕ) (𝔟 : Ideal (𝓞 K)) : Prop :=
  𝔟 ≠ ⊥ ∧ (∀ 𝔭 ∈ normalizedFactors 𝔟, UnramifiedIn K L 𝔭 ∧ ¬(Ideal.absNorm 𝔭).Coprime m) ∧
    Ideal.absNorm 𝔟 ≤ N

omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] [NeZero m]
  [IsCyclotomicExtension {m} K L] in

private theorem finite_isBadPart (N : ℕ) : {𝔟 : Ideal (𝓞 K) | IsBadPart K L m N 𝔟}.Finite :=
  (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).subset fun _ h𝔟 ↦ h𝔟.2.2

open UniqueFactorizationMonoid in

private instance finite_L2 (g : Gal(L/K)) (N : ℕ) :
    Finite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
      (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g} := by
  have : Finite {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ N} :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).to_subtype
  exact Finite.of_injective (β := {I : Ideal (𝓞 K) // Ideal.absNorm I ≤ N})
    (fun 𝔞 ↦ ⟨𝔞.1, 𝔞.2.2.1⟩)
    (fun _ _ hab ↦ Subtype.ext (by simpa using hab))

omit [FiniteDimensional K L] [NeZero m] [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in

private theorem card_L2_eq_sum_fibres (g : Gal(L/K)) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g}
        = ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              frobeniusIdeal K L 𝔞 = g ∧ badPart K m 𝔞 = 𝔟} := by
  classical
  set L2 := {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
    (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g}
  have hbadmem : ∀ 𝔞 : L2, IsBadPart K L m N (badPart K m 𝔞.1) := by
    rintro ⟨𝔞, h0, hN, hU, _⟩
    refine ⟨badPart_ne_bot K m 𝔞, fun 𝔭 h𝔭 ↦ ?_, ?_⟩
    · exact ⟨hU 𝔭 (mem_factors_badPart K m h𝔭).1, (mem_factors_badPart K m h𝔭).2⟩
    · have hdvd : badPart K m 𝔞 ∣ 𝔞 := by
        rw [badPart]
        conv_rhs => rw [← Ideal.prod_normalizedFactors_eq_self h0]
        exact Multiset.prod_dvd_prod_of_le (Multiset.filter_le _ _)
      exact le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero
        (fun h ↦ h0 (Ideal.absNorm_eq_zero_iff.mp h)))
        (Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hdvd))) hN
  set F : L2 → (finite_isBadPart K L m N).toFinset :=
    fun 𝔞 ↦ ⟨badPart K m 𝔞.1, (finite_isBadPart K L m N).mem_toFinset.mpr (hbadmem 𝔞)⟩
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv F).symm, Nat.card_sigma,
    ← Finset.sum_coe_sort (finite_isBadPart K L m N).toFinset]
  refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.1, x.1.2.1, x.1.2.2.1, x.1.2.2.2.1, x.1.2.2.2.2,
        Subtype.ext_iff.mp x.2⟩
      invFun := fun y ↦ ⟨⟨y.1, y.2.1, y.2.2.1, y.2.2.2.1, y.2.2.2.2.1⟩,
        Subtype.ext y.2.2.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

open UniqueFactorizationMonoid nonZeroDivisors in

private theorem card_L2_eq_sum_residue {ζ : L} (hζ : IsPrimitiveRoot ζ m) (g : Gal(L/K)) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g}
        = ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          Nat.card {I : (Ideal (𝓞 K))⁰ //
            Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N / Ideal.absNorm 𝔟 ∧
              ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m))
                = ((hζ.autToPow K (g * (frobeniusIdeal K L 𝔟)⁻¹) : (ZMod m)ˣ) : ZMod m)} := by
  rw [card_L2_eq_sum_fibres K L m g N]
  refine Finset.sum_congr rfl fun 𝔟 h𝔟 ↦ ?_
  rw [Set.Finite.mem_toFinset] at h𝔟
  obtain ⟨h0, hbfac, _⟩ := h𝔟
  rw [card_fibre_eq_card_good_fibre K L m g N h0 (fun 𝔭 h ↦ (hbfac 𝔭 h).1)
      (fun 𝔭 h ↦ (hbfac 𝔭 h).2),
    card_good_fibre_eq_card_residue K L m hζ (g * (frobeniusIdeal K L 𝔟)⁻¹) (N / Ideal.absNorm 𝔟)]

end FibrePartition

section L2Assembly

open nonZeroDivisors in

private noncomputable def realizedResidues (K : Type) [Field K] [NumberField K] (m : ℕ)
    [NeZero m] : Subgroup (ZMod m)ˣ where
  carrier := {a : (ZMod m)ˣ | ∃ 𝔟 : (Ideal (𝓞 K))⁰,
    ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod m)) = (a : ZMod m)}
  one_mem' := ⟨1, by
    rw [Submonoid.coe_one, Ideal.one_eq_top, Ideal.absNorm_top, Nat.cast_one, Units.val_one]⟩
  mul_mem' := by
    rintro a b ⟨𝔟₁, h₁⟩ ⟨𝔟₂, h₂⟩
    exact ⟨𝔟₁ * 𝔟₂, by rw [Submonoid.coe_mul, map_mul, Nat.cast_mul, h₁, h₂, Units.val_mul]⟩
  inv_mem' := by
    rintro a ⟨𝔟, h⟩
    refine ⟨𝔟 ^ (orderOf a - 1), ?_⟩
    have hpow : ((𝔟 ^ (orderOf a - 1) : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K))
        = (𝔟 : Ideal (𝓞 K)) ^ (orderOf a - 1) := by push_cast; ring
    have hinv : a⁻¹ = a ^ (orderOf a - 1) := inv_eq_of_mul_eq_one_right
      (by rw [← pow_succ', Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one])
    rw [hpow, map_pow, Nat.cast_pow, h, hinv, Units.val_pow_eq_pow_val]

open nonZeroDivisors in

private theorem autToPow_range_le_realizedResidues
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    (hζ.autToPow K).range ≤ realizedResidues K m := by
  set R := realizedResidues K m with hR
  set H := Subgroup.comap (hζ.autToPow K) R with hH
  have hHtop : H = ⊤ := by
    refine subgroup_eq_top_of_forall_frobenius_mem_of_coprime K L m H
      (fun 𝔭 h𝔭p h𝔭ne h𝔭unr h𝔭cop ↦ ?_)
    have := h𝔭p
    rw [hH, Subgroup.mem_comap, autToPow_frobeniusClass_out K L m hζ 𝔭 h𝔭unr h𝔭cop]
    exact ⟨⟨𝔭, mem_nonZeroDivisors_of_ne_zero h𝔭ne⟩, by rw [ZMod.coe_unitOfCoprime]⟩
  intro a ha
  obtain ⟨g, rfl⟩ := ha
  have : g ∈ H := hHtop ▸ Subgroup.mem_top g
  rwa [hH, Subgroup.mem_comap] at this

open nonZeroDivisors in

private theorem realizes_autToPow_range
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    ∀ a ∈ (hζ.autToPow K).range, ∃ 𝔟 : (Ideal (𝓞 K))⁰,
      ((Ideal.absNorm (𝔟 : Ideal (𝓞 K)) : ZMod m)) = (a : ZMod m) :=
  fun _ ha ↦ autToPow_range_le_realizedResidues K L m hζ ha

private theorem pow_count_dvd_prod {α : Type*} [CommMonoid α] [DecidableEq α] (a : α)
    (s : Multiset α) : a ^ s.count a ∣ s.prod :=
  (Multiset.prod_replicate (s.count a) a) ▸
    Multiset.prod_dvd_prod_of_le (Multiset.le_count_iff_replicate_le.mp le_rfl)

private theorem prod_pow_count_normalizedFactors_eq (K : Type) [Field K] [NumberField K]
    (P : Finset (Ideal (𝓞 K))) {𝔠 : Ideal (𝓞 K)} (h0 : 𝔠 ≠ ⊥)
    (hP : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔠, 𝔭 ∈ P) :
    𝔠 = ∏ 𝔭 ∈ P, 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔠).count 𝔭 := by
  conv_lhs => rw [← Ideal.prod_normalizedFactors_eq_self h0]
  rw [Finset.prod_multiset_count]
  refine Finset.prod_subset (fun 𝔭 h ↦ hP 𝔭 (Multiset.mem_toFinset.mp h)) ?_
  intro 𝔭 _ hnotin
  rw [Multiset.count_eq_zero.mpr (fun h ↦ hnotin (Multiset.mem_toFinset.mpr h)), pow_zero]

private theorem count_normalizedFactors_le_log {K : Type} [Field K] [NumberField K]
    {𝔭 𝔟 : Ideal (𝓞 K)} (h𝔭p : 𝔭.IsPrime) (h𝔭0 : 𝔭 ≠ ⊥) (hb0 : 𝔟 ≠ ⊥) {N : ℕ}
    (hbN : Ideal.absNorm 𝔟 ≤ N) :
    (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 ≤ Nat.log 2 N := by
  have hk : 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 ∣ 𝔟 := by
    have hd := pow_count_dvd_prod 𝔭 (UniqueFactorizationMonoid.normalizedFactors 𝔟)
    rwa [Ideal.prod_normalizedFactors_eq_self hb0] at hd
  have hN𝔭2 : 2 ≤ Ideal.absNorm 𝔭 := by
    have h1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ h𝔭p.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ h𝔭0 (Ideal.absNorm_eq_zero_iff.mp h)
    omega
  have hb0' : Ideal.absNorm 𝔟 ≠ 0 := fun h ↦ hb0 (Ideal.absNorm_eq_zero_iff.mp h)
  have hdvd : Ideal.absNorm 𝔭 ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭
      ∣ Ideal.absNorm 𝔟 := by
    have := Ideal.absNorm_dvd_absNorm_of_le (Ideal.le_of_dvd hk); rwa [map_pow] at this
  exact Nat.le_log_of_pow_le (by norm_num) (le_trans (Nat.pow_le_pow_left hN𝔭2 _)
    (le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0') hdvd) hbN))

private theorem absNorm_rpow_eq_prod_attach_count (K : Type) [Field K] [NumberField K]
    (P : Finset (Ideal (𝓞 K))) {𝔟 : Ideal (𝓞 K)} (h0 : 𝔟 ≠ ⊥)
    (hP : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, 𝔭 ∈ P) (e : ℝ) :
    (Ideal.absNorm 𝔟 : ℝ) ^ e = ∏ 𝔭 ∈ P.attach, (((Ideal.absNorm 𝔭.1 : ℝ)) ^ e) ^
      (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭.1 := by
  have hNprod : Ideal.absNorm 𝔟 =
      ∏ 𝔭 ∈ P, (Ideal.absNorm 𝔭) ^ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 := by
    conv_lhs => rw [prod_pow_count_normalizedFactors_eq K P h0 hP, map_prod]
    exact Finset.prod_congr rfl fun 𝔭 _ ↦ by rw [map_pow]
  rw [Finset.prod_attach P
    (fun 𝔭 ↦ (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^
      (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭), hNprod]
  push_cast
  rw [← Real.finsetProd_rpow P _ (fun 𝔭 _ ↦ by positivity) e]
  refine Finset.prod_congr rfl fun 𝔭 _ ↦ ?_
  rw [← Real.rpow_natCast ((Ideal.absNorm 𝔭 : ℝ)) _,
    ← Real.rpow_natCast (((Ideal.absNorm 𝔭 : ℝ)) ^ e) _,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity), mul_comm]

private theorem sum_rpow_le_euler_prod (K : Type) [Field K] [NumberField K]
    (P : Finset (Ideal (𝓞 K))) (hPprime : ∀ 𝔭 ∈ P, 𝔭.IsPrime ∧ 𝔭 ≠ ⊥)
    (N : ℕ) (BF : Finset (Ideal (𝓞 K)))
    (hBF : ∀ 𝔟 ∈ BF, 𝔟 ≠ ⊥ ∧
      (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔟, 𝔭 ∈ P) ∧ Ideal.absNorm 𝔟 ≤ N)
    (e : ℝ) (hxlt : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ e < 1) :
    ∑ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟 : ℝ)) ^ e
      ≤ ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)⁻¹ := by
  classical
  set Kn := Nat.log 2 N with hKn
  have hx0 : ∀ 𝔭 ∈ P, (0 : ℝ) ≤ ((Ideal.absNorm 𝔭 : ℝ)) ^ e :=
    fun 𝔭 _ ↦ Real.rpow_nonneg (by positivity) e
  set cnt : Ideal (𝓞 K) → ((𝔭 : Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ) :=
    fun 𝔟 𝔭 _ ↦ (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 with hcnt
  set F : ((𝔭 : Ideal (𝓞 K)) → 𝔭 ∈ P → ℕ) → ℝ :=
    fun g ↦ ∏ 𝔭 ∈ P.attach, (((Ideal.absNorm 𝔭.1 : ℝ)) ^ e) ^ (g 𝔭.1 𝔭.2) with hF
  have hterm : ∀ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟 : ℝ)) ^ e = F (cnt 𝔟) := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbP, _⟩ := hBF 𝔟 h𝔟
    simpa only [hF, hcnt] using absNorm_rpow_eq_prod_attach_count K P hb0 hbP e
  have hmaps : ∀ 𝔟 ∈ BF, cnt 𝔟 ∈ P.pi (fun _ ↦ Finset.range (Kn + 1)) := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbP, hbN⟩ := hBF 𝔟 h𝔟
    rw [Finset.mem_pi]; intro 𝔭 h𝔭
    rw [hcnt]; simp only; rw [Finset.mem_range, Nat.lt_succ_iff]
    obtain ⟨h𝔭p, h𝔭0⟩ := hPprime 𝔭 h𝔭
    exact count_normalizedFactors_le_log h𝔭p h𝔭0 hb0 hbN
  have hinj : Set.InjOn cnt BF := by
    intro 𝔞 ha 𝔟 hb hcnteq
    obtain ⟨ha0, haP, _⟩ := hBF 𝔞 ha
    obtain ⟨hb0, hbP, _⟩ := hBF 𝔟 hb
    have hcc : ∀ 𝔭 ∈ P, (UniqueFactorizationMonoid.normalizedFactors 𝔞).count 𝔭
        = (UniqueFactorizationMonoid.normalizedFactors 𝔟).count 𝔭 :=
      fun 𝔭 h𝔭 ↦ congrFun (congrFun hcnteq 𝔭) h𝔭
    rw [prod_pow_count_normalizedFactors_eq K P ha0 haP,
      prod_pow_count_normalizedFactors_eq K P hb0 hbP]
    exact Finset.prod_congr rfl fun 𝔭 h𝔭 ↦ by rw [hcc 𝔭 h𝔭]
  calc ∑ 𝔟 ∈ BF, ((Ideal.absNorm 𝔟 : ℝ)) ^ e
      = ∑ 𝔟 ∈ BF, F (cnt 𝔟) := Finset.sum_congr rfl hterm
    _ = ∑ g ∈ BF.image cnt, F g := (Finset.sum_image (fun a ha b hb ↦ hinj ha hb)).symm
    _ ≤ ∑ g ∈ P.pi (fun _ ↦ Finset.range (Kn + 1)), F g := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun g _ _ ↦
          Finset.prod_nonneg fun 𝔭 _ ↦ pow_nonneg (hx0 𝔭.1 𝔭.2) _)
        intro g hg
        rw [Finset.mem_image] at hg
        obtain ⟨𝔟, h𝔟, rfl⟩ := hg
        exact hmaps 𝔟 h𝔟
    _ = ∏ 𝔭 ∈ P, ∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k := by
        rw [Finset.prod_sum P (fun _ ↦ Finset.range (Kn + 1))
          (fun 𝔭 k ↦ (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k)]
    _ ≤ ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)⁻¹ := by
        refine Finset.prod_le_prod
          (fun 𝔭 h𝔭 ↦ Finset.sum_nonneg fun k _ ↦ pow_nonneg (hx0 𝔭 h𝔭) k) (fun 𝔭 h𝔭 ↦ ?_)
        have h1x : 0 < 1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e := by have := hxlt 𝔭 h𝔭; linarith
        have hkey := geom_sum_mul (((Ideal.absNorm 𝔭 : ℝ)) ^ e) (Kn + 1)
        have hxK : (0 : ℝ) ≤ (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ (Kn + 1) := pow_nonneg (hx0 𝔭 h𝔭) _
        have hmul : (∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k)
            * (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)
            = 1 - (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ (Kn + 1) := by nlinarith [hkey]
        have hle : (∑ k ∈ Finset.range (Kn + 1), (((Ideal.absNorm 𝔭 : ℝ)) ^ e) ^ k)
            * (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e) ≤ 1 := by rw [hmul]; linarith
        rw [← le_div_iff₀ h1x] at hle; rwa [one_div] at hle

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
  [IsCyclotomicExtension {m} K L]

omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] [NeZero m]
  [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in

private theorem badFinset_subset_of_le {N M : ℕ} (hNM : N ≤ M) :
    (finite_isBadPart K L m N).toFinset ⊆ (finite_isBadPart K L m M).toFinset := by
  intro 𝔟 h
  rw [Set.Finite.mem_toFinset] at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.trans hNM⟩

omit [NumberField L] [FiniteDimensional K L] [IsMulCommutative Gal(L/K)]
  [IsCyclotomicExtension {m} K L] in
open UniqueFactorizationMonoid in

private theorem sum_rpow_badFinset_le (N : ℕ) (e : ℝ)
    (hxlt : ∀ 𝔭 ∈ (finite_badPrimes K m).toFinset, ((Ideal.absNorm 𝔭 : ℝ)) ^ e < 1) :
    ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e
      ≤ ∏ 𝔭 ∈ (finite_badPrimes K m).toFinset, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e)⁻¹ := by
  refine sum_rpow_le_euler_prod K (finite_badPrimes K m).toFinset (fun 𝔭 h𝔭 ↦ ?_) N _
    (fun 𝔟 h𝔟 ↦ ?_) e hxlt
  · rw [Set.Finite.mem_toFinset] at h𝔭; exact ⟨h𝔭.1, h𝔭.2.1⟩
  · rw [Set.Finite.mem_toFinset] at h𝔟
    refine ⟨h𝔟.1, fun 𝔭 h𝔭 ↦ ?_, h𝔟.2.2⟩
    have hprime := prime_of_normalized_factor 𝔭 h𝔭
    rw [Set.Finite.mem_toFinset]
    exact ⟨Ideal.isPrime_of_prime hprime, hprime.ne_zero, (h𝔟.2.1 𝔭 h𝔭).2⟩

open nonZeroDivisors in

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem exists_kappa_uniform {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    ∃ κ₀ C₀ : ℝ, ∀ a ∈ (hζ.autToPow K).range, ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N ∧
            ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m)) = (a : ZMod m)} : ℝ)
          - κ₀ * N|
        ≤ C₀ * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) :=
  (show IdealCountHyp from hCount.out) K m (hζ.autToPow K).range
    (realizes_autToPow_range K L m hζ)

private theorem abs_sub_kappa_mul_div_le {N Nb : ℕ} {RCb κ₀ C₀ α e₂ : ℝ} (hNb : 0 < Nb)
    (hαnn : 0 ≤ α) (hαe₂ : α = -e₂) (hC₀nn : 0 ≤ C₀)
    (heff : |RCb - κ₀ * ((N / Nb : ℕ) : ℝ)| ≤ C₀ * ((N / Nb : ℕ) : ℝ) ^ α) :
    |RCb - κ₀ * ((N : ℝ) / (Nb : ℝ))| ≤ C₀ * (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ + |κ₀| := by
  have hbposR : (0 : ℝ) < (Nb : ℝ) := by exact_mod_cast hNb
  have hWle : ((N / Nb : ℕ) : ℝ) ≤ (N : ℝ) / (Nb : ℝ) := by
    rw [le_div_iff₀ hbposR]; exact_mod_cast Nat.div_mul_le_self N Nb
  have hWslack : (N : ℝ) / (Nb : ℝ) - ((N / Nb : ℕ) : ℝ) ≤ 1 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hbposR]
    have hlt : N < (N / Nb + 1) * Nb := by
      have hm := Nat.mod_lt N hNb; have hdm := Nat.div_add_mod N Nb
      rw [add_mul, one_mul, mul_comm]; omega
    have : (N : ℝ) < ((N / Nb : ℕ) + 1) * (Nb : ℝ) := by exact_mod_cast hlt
    nlinarith [this]
  have hpow_le : ((N / Nb : ℕ) : ℝ) ^ α ≤ (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ := by
    have heq : (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ = ((N : ℝ) / (Nb : ℝ)) ^ α := by
      rw [Real.div_rpow (Nat.cast_nonneg N) hbposR.le, div_eq_mul_inv]
      congr 1
      rw [hαe₂, Real.rpow_neg hbposR.le, inv_inv]
    rw [heq]
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) hWle hαnn
  calc |RCb - κ₀ * ((N : ℝ) / (Nb : ℝ))|
      ≤ |RCb - κ₀ * ((N / Nb : ℕ) : ℝ)|
        + |κ₀ * ((N / Nb : ℕ) : ℝ) - κ₀ * ((N : ℝ) / (Nb : ℝ))| := by
        simpa using abs_add_le (RCb - κ₀ * ((N / Nb : ℕ) : ℝ))
          (κ₀ * ((N / Nb : ℕ) : ℝ) - κ₀ * ((N : ℝ) / (Nb : ℝ)))
    _ ≤ C₀ * ((N / Nb : ℕ) : ℝ) ^ α + |κ₀| * 1 := by
        gcongr
        rw [← mul_sub, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_le]
        constructor <;> [linarith [hWle]; linarith [hWslack]]
    _ ≤ C₀ * ((N : ℝ) ^ α * (Nb : ℝ) ^ e₂) + |κ₀| := by rw [mul_one]; gcongr
    _ = C₀ * (N : ℝ) ^ α * (Nb : ℝ) ^ e₂ + |κ₀| := by ring

private theorem ciSup_sum_inv_absNorm_sub_le
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {d : ℕ} {e₂ E₂ : ℝ} (he₂ : e₂ = (d : ℝ)⁻¹ - 1)
    (hE₂nn : 0 ≤ E₂)
    (hEuler : ∀ M : ℕ, ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset,
        ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ ≤ E₂)
    (N : ℕ) (hN1 : 1 ≤ N) :
    (⨆ M : ℕ, ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹)
        - ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹
      ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) * E₂ := by
  set Tfun : ℕ → ℝ :=
    fun N ↦ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹ with hTfun
  have hTmono : Monotone Tfun := fun N M hNM ↦
    Finset.sum_le_sum_of_subset_of_nonneg (badFinset_subset_of_le K L m hNM)
      (fun 𝔟 _ _ ↦ by positivity)
  have hNrpow_nn : (0 : ℝ) ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [sub_le_iff_le_add]
  refine ciSup_le fun M ↦ ?_
  rcases le_or_gt N M with hNM | hMN
  · have hsub : (finite_isBadPart K L m N).toFinset ⊆ (finite_isBadPart K L m M).toFinset :=
      badFinset_subset_of_le K L m hNM
    have hdiff : Tfun M - Tfun N
        = ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset \ (finite_isBadPart K L m N).toFinset,
            ((Ideal.absNorm 𝔟 : ℝ))⁻¹ := by
      simp only [hTfun]
      rw [sub_eq_iff_eq_add', ← Finset.sum_sdiff hsub, add_comm]
    have hperb : ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset \ (finite_isBadPart K L m N).toFinset,
          ((Ideal.absNorm 𝔟 : ℝ))⁻¹
        ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) *
          ∑ 𝔟 ∈ (finite_isBadPart K L m M).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (fun 𝔟 h𝔟 ↦ ?_))
        (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          (fun 𝔟 _ _ ↦ mul_nonneg hNrpow_nn (Real.rpow_nonneg (by positivity) _)))
      rw [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset] at h𝔟
      obtain ⟨hin, hnotin⟩ := h𝔟
      have hb0 : Ideal.absNorm 𝔟 ≠ 0 := fun h ↦ hin.1 (Ideal.absNorm_eq_zero_iff.mp h)
      have hNb : N < Ideal.absNorm 𝔟 := by
        by_contra h; push Not at h; exact hnotin ⟨hin.1, hin.2.1, h⟩
      have hbposR : (0 : ℝ) < (Ideal.absNorm 𝔟 : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero hb0
      have hNbR : (N : ℝ) ≤ (Ideal.absNorm 𝔟 : ℝ) := by exact_mod_cast hNb.le
      have hsplit : (Ideal.absNorm 𝔟 : ℝ)⁻¹
          = (Ideal.absNorm 𝔟 : ℝ) ^ e₂ * (Ideal.absNorm 𝔟 : ℝ) ^ (-(d : ℝ)⁻¹) := by
        rw [← Real.rpow_add hbposR, he₂,
          (by ring : ((d : ℝ)⁻¹ - 1) + (-(d : ℝ)⁻¹) = -1), Real.rpow_neg_one]
      rw [hsplit, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hN1) hNbR (neg_nonpos.mpr (by positivity)))
        (le_of_lt (Real.rpow_pos_of_pos hbposR _))
    have : Tfun M - Tfun N ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) * E₂ :=
      hdiff ▸ le_trans hperb (mul_le_mul_of_nonneg_left (hEuler M) hNrpow_nn)
    linarith
  · have : Tfun M ≤ Tfun N := hTmono hMN.le
    nlinarith [mul_nonneg hNrpow_nn hE₂nn]

private theorem card_finite_isBadPart_le
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] {α e₂ E₂ : ℝ} (hαnn : 0 ≤ α) (hαe₂ : α = -e₂)
    (N : ℕ) (hNα_nn : 0 ≤ (N : ℝ) ^ α)
    (hsumE₂ : ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ ≤ E₂) :
    (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ) ≤ (N : ℝ) ^ α * E₂ := by
  calc (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ)
      = ∑ _𝔟 ∈ (finite_isBadPart K L m N).toFinset, (1 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    _ ≤ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, (N : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ := by
        refine Finset.sum_le_sum fun 𝔟 h𝔟 ↦ ?_
        rw [Set.Finite.mem_toFinset] at h𝔟
        have hbpos : 0 < Ideal.absNorm 𝔟 :=
          Nat.pos_of_ne_zero fun h ↦ h𝔟.1 (Ideal.absNorm_eq_zero_iff.mp h)
        have hbposR : (0 : ℝ) < (Ideal.absNorm 𝔟 : ℝ) := by exact_mod_cast hbpos
        have hbNR : (Ideal.absNorm 𝔟 : ℝ) ≤ (N : ℝ) := by exact_mod_cast h𝔟.2.2
        have h1eq : (1 : ℝ) = (Ideal.absNorm 𝔟 : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ := by
          rw [← Real.rpow_add hbposR, hαe₂, neg_add_cancel, Real.rpow_zero]
        rw [h1eq]
        exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hbposR.le hbNR hαnn)
          (Real.rpow_pos_of_pos hbposR _).le
    _ = (N : ℝ) ^ α * ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          (Ideal.absNorm 𝔟 : ℝ) ^ e₂ := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) ^ α * E₂ := mul_le_mul_of_nonneg_left hsumE₂ hNα_nn

open UniqueFactorizationMonoid nonZeroDivisors in

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem card_fibre_bound_two_le {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    (hd : 2 ≤ Module.finrank ℚ K) :
    ∃ κ C' : ℝ, ∀ g : Gal(L/K), ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g} : ℝ)
          - κ * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  set d : ℕ := Module.finrank ℚ K
  set α : ℝ := 1 - (d : ℝ)⁻¹ with hα
  set e₂ : ℝ := (d : ℝ)⁻¹ - 1 with he₂
  have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by lia)
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have he₂neg : e₂ < 0 := by
    have hle : (d : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := by gcongr
    rw [he₂]; linarith [hle, (by norm_num : (2 : ℝ)⁻¹ < 1)]
  have hαnn : 0 ≤ α := by rw [hα]; linarith [he₂neg, he₂]
  have hαe₂ : α = -e₂ := by rw [hα, he₂]; ring
  set P : Finset (Ideal (𝓞 K)) := (finite_badPrimes K m).toFinset with hP
  have hN𝔭2 : ∀ 𝔭 ∈ P, (2 : ℝ) ≤ (Ideal.absNorm 𝔭 : ℝ) := by
    intro 𝔭 h𝔭
    rw [hP, Set.Finite.mem_toFinset] at h𝔭
    have h1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ h𝔭.1.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ h𝔭.2.1 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast (show 2 ≤ Ideal.absNorm 𝔭 by lia)
  have hxlt : ∀ e : ℝ, e < 0 → ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ e < 1 := by
    intro e he 𝔭 h𝔭
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith [hN𝔭2 𝔭 h𝔭]) he
  have hxlt1 : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ (-1 : ℝ) < 1 := hxlt _ (by norm_num)
  have hxlt2 : ∀ 𝔭 ∈ P, ((Ideal.absNorm 𝔭 : ℝ)) ^ e₂ < 1 := hxlt _ he₂neg
  set E₁ : ℝ := ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ (-1 : ℝ))⁻¹
  set E₂ : ℝ := ∏ 𝔭 ∈ P, (1 - ((Ideal.absNorm 𝔭 : ℝ)) ^ e₂)⁻¹ with hE₂
  obtain ⟨κ₀, C₀, hunif⟩ := exists_kappa_uniform K L m hζ
  set Tfun : ℕ → ℝ :=
    fun N ↦ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ))⁻¹ with hTfun
  have hTfun_eq : ∀ N, Tfun N
      = ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ (-1 : ℝ) := by
    intro N
    rw [hTfun]; refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
    rw [Real.rpow_neg_one]
  have hTbdd : ∀ N, Tfun N ≤ E₁ := fun N ↦ by
    rw [hTfun_eq N]; exact sum_rpow_badFinset_le K L m N (-1) hxlt1
  have hTmono : Monotone Tfun := by
    intro N M hNM
    exact Finset.sum_le_sum_of_subset_of_nonneg (badFinset_subset_of_le K L m hNM)
      (fun 𝔟 _ _ ↦ by positivity)
  set T : ℝ := ⨆ N, Tfun N
  have hTbddAbove : BddAbove (Set.range Tfun) := ⟨E₁, fun y ⟨N, hN⟩ ↦ hN ▸ hTbdd N⟩
  have hTfun_le_T : ∀ N, Tfun N ≤ T := fun N ↦ le_ciSup hTbddAbove N
  have hE₂nn : 0 ≤ E₂ := by
    rw [hE₂]; refine Finset.prod_nonneg fun 𝔭 h𝔭 ↦ ?_
    have := hxlt2 𝔭 h𝔭; positivity
  have htail : ∀ N : ℕ, 1 ≤ N → T - Tfun N ≤ (N : ℝ) ^ (-(d : ℝ)⁻¹) * E₂ := fun N hN1 ↦
    ciSup_sum_inv_absNorm_sub_le K L m he₂ hE₂nn
      (fun M ↦ sum_rpow_badFinset_le K L m M e₂ hxlt2) N hN1
  refine ⟨κ₀ * T, (C₀ + 2 * |κ₀|) * E₂, fun g N hN1 ↦ ?_⟩
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hNα_nn : (0 : ℝ) ≤ (N : ℝ) ^ α := Real.rpow_nonneg (Nat.cast_nonneg N) _
  rw [card_L2_eq_sum_residue K L m hζ g N, Nat.cast_sum]
  set a : Ideal (𝓞 K) → (ZMod m)ˣ :=
    fun 𝔟 ↦ hζ.autToPow K (g * (frobeniusIdeal K L 𝔟)⁻¹)
  set RC : Ideal (𝓞 K) → ℝ := fun 𝔟 ↦
    (Nat.card {I : (Ideal (𝓞 K))⁰ // Ideal.absNorm (I : Ideal (𝓞 K)) ≤ N / Ideal.absNorm 𝔟 ∧
      ((Ideal.absNorm (I : Ideal (𝓞 K)) : ZMod m)) = ((a 𝔟 : (ZMod m)ˣ) : ZMod m)} : ℝ)
  change |(∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, RC 𝔟) - κ₀ * T * (N : ℝ)| ≤ _
  have hamem : ∀ 𝔟, a 𝔟 ∈ (hζ.autToPow K).range := fun 𝔟 ↦ ⟨_, rfl⟩
  have hC₀nn : 0 ≤ C₀ := by
    have h := hunif 1 (one_mem _) 1 (le_refl 1)
    simp only [Nat.cast_one, Real.one_rpow, mul_one] at h
    exact le_trans (abs_nonneg _) h
  have hbadmem : ∀ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
      𝔟 ≠ ⊥ ∧ Ideal.absNorm 𝔟 ≤ N := fun 𝔟 h𝔟 ↦ by
    rw [Set.Finite.mem_toFinset] at h𝔟; exact ⟨h𝔟.1, h𝔟.2.2⟩
  have hperbad : ∀ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
      |RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ))|
        ≤ C₀ * (N : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ + |κ₀| := by
    intro 𝔟 h𝔟
    obtain ⟨hb0, hbN⟩ := hbadmem 𝔟 h𝔟
    have hbpos : 0 < Ideal.absNorm 𝔟 :=
      Nat.pos_of_ne_zero fun h ↦ hb0 (Ideal.absNorm_eq_zero_iff.mp h)
    exact abs_sub_kappa_mul_div_le hbpos hαnn hαe₂ hC₀nn
      (hunif (a 𝔟) (hamem 𝔟) _ ((Nat.one_le_div_iff hbpos).mpr hbN))
  have hsum_div : ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, (N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)
      = (N : ℝ) * Tfun N := by
    rw [hTfun, Finset.mul_sum]
    refine Finset.sum_congr rfl fun 𝔟 _ ↦ ?_
    rw [div_eq_mul_inv]
  have hsumE₂ : ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, ((Ideal.absNorm 𝔟 : ℝ)) ^ e₂ ≤ E₂ :=
    sum_rpow_badFinset_le K L m N e₂ hxlt2
  have hcard_le : (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ) ≤ (N : ℝ) ^ α * E₂ :=
    card_finite_isBadPart_le K L m hαnn hαe₂ N hNα_nn hsumE₂
  have hA : |∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
        (RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)))|
      ≤ (C₀ + |κ₀|) * ((N : ℝ) ^ α * E₂) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    calc ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          |RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ))|
        ≤ ∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
            (C₀ * (N : ℝ) ^ α * (Ideal.absNorm 𝔟 : ℝ) ^ e₂ + |κ₀|) :=
          Finset.sum_le_sum hperbad
      _ = C₀ * (N : ℝ) ^ α * (∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
            (Ideal.absNorm 𝔟 : ℝ) ^ e₂)
          + |κ₀| * (((finite_isBadPart K L m N).toFinset.card : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ C₀ * (N : ℝ) ^ α * E₂ + |κ₀| * ((N : ℝ) ^ α * E₂) := by
          refine add_le_add (mul_le_mul_of_nonneg_left hsumE₂ (mul_nonneg hC₀nn hNα_nn))
            (mul_le_mul_of_nonneg_left hcard_le (abs_nonneg _))
      _ = (C₀ + |κ₀|) * ((N : ℝ) ^ α * E₂) := by ring
  have hB : |κ₀ * ((∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
        (N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)) - T * (N : ℝ))|
      ≤ |κ₀| * ((N : ℝ) ^ α * E₂) := by
    rw [hsum_div, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have hTrw : (N : ℝ) * Tfun N - T * (N : ℝ) = -((N : ℝ) * (T - Tfun N)) := by ring
    rw [hTrw, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg N)
      (sub_nonneg.mpr (hTfun_le_T N)))]
    refine le_trans (mul_le_mul_of_nonneg_left (htail N hN1) (Nat.cast_nonneg N)) ?_
    rw [← mul_assoc, hα]
    have hNmul : (N : ℝ) * (N : ℝ) ^ (-(d : ℝ)⁻¹) = (N : ℝ) ^ (1 - (d : ℝ)⁻¹) := by
      nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
      rw [← Real.rpow_add hNposR, sub_eq_add_neg]
    rw [hNmul]
  have hdecomp : (∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset, RC 𝔟) - κ₀ * T * (N : ℝ)
      = (∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          (RC 𝔟 - κ₀ * ((N : ℝ) / (Ideal.absNorm 𝔟 : ℝ))))
        + κ₀ * ((∑ 𝔟 ∈ (finite_isBadPart K L m N).toFinset,
          (N : ℝ) / (Ideal.absNorm 𝔟 : ℝ)) - T * (N : ℝ)) := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]; ring
  rw [hdecomp]
  refine le_trans (abs_add_le _ _) ?_
  have hgoal : (C₀ + 2 * |κ₀|) * E₂ * (N : ℝ) ^ α
      = (C₀ + |κ₀|) * ((N : ℝ) ^ α * E₂) + |κ₀| * ((N : ℝ) ^ α * E₂) := by ring
  rw [hgoal]
  exact add_le_add hA hB

open Polynomial Finset in

private theorem associated_natCast_sub_one_pow {A : Type*} [CommRing A] [IsDomain A] {p k : ℕ}
    [hp : Fact p.Prime] {ζ' : A} (hζ' : IsPrimitiveRoot ζ' (p ^ (k + 1))) :
    Associated (p : A) ((ζ' - 1) ^ (p ^ k * (p - 1))) := by
  have hcard : (primitiveRoots (p ^ (k + 1)) A).card = p ^ k * (p - 1) := by
    rw [hζ'.card_primitiveRoots, Nat.totient_prime_pow_succ hp.out]
  have heval : (p : A) = ∏ μ ∈ primitiveRoots (p ^ (k + 1)) A, (1 - μ) := by
    have h1 := eval_one_cyclotomic_prime_pow (R := A) k (p := p)
    rw [cyclotomic_eq_prod_X_sub_primitiveRoots hζ'] at h1
    simp only [eval_prod, eval_sub, eval_X, eval_C] at h1
    rw [← h1]
  rw [heval]
  have hpos : 0 < p ^ (k + 1) := pow_pos hp.out.pos _
  have hassoc : ∀ μ ∈ primitiveRoots (p ^ (k + 1)) A, Associated (1 - μ) (ζ' - 1) := by
    intro μ hμ
    have hμp : IsPrimitiveRoot μ (p ^ (k + 1)) := isPrimitiveRoot_of_mem_primitiveRoots hμ
    obtain ⟨j, _, rfl⟩ := hζ'.eq_pow_of_pow_eq_one hμp.pow_eq_one
    have hjc : j.Coprime (p ^ (k + 1)) := (hζ'.pow_iff_coprime hpos j).mp hμp
    rw [show (1 : A) - ζ' ^ j = -(ζ' ^ j - 1) by ring]
    exact (hζ'.associated_sub_one_pow_sub_one_of_coprime hjc).neg_right.symm
  calc Associated (∏ μ ∈ primitiveRoots (p ^ (k + 1)) A, (1 - μ))
        (∏ _μ ∈ primitiveRoots (p ^ (k + 1)) A, (ζ' - 1)) := Associated.prod _ _ _ hassoc
    _ = (ζ' - 1) ^ (p ^ k * (p - 1)) := by rw [Finset.prod_const, hcard]

private theorem two_le_pow_mul_pred {p k : ℕ} (hp : p.Prime) (hbad : ¬ (p = 2 ∧ k = 0)) :
    2 ≤ p ^ k * (p - 1) := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr fun h ↦ hbad ⟨rfl, h⟩
    calc 2 = 2 ^ 1 * (2 - 1) := by norm_num
      _ ≤ 2 ^ k * (2 - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hk)
  · have hp3 : 3 ≤ p := hp.two_le.lt_of_ne (Ne.symm hp2)
    calc 2 ≤ 1 * (p - 1) := by lia
      _ ≤ p ^ k * (p - 1) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ hp.pos)

private theorem factorization_two_ne_one_of_mod_four {m : ℕ} (hm0 : m ≠ 0) (hm : m % 4 ≠ 2) :
    m.factorization 2 ≠ 1 := by
  intro hf
  have h2dvd : 2 ∣ m := by
    have h : (2 : ℕ) ^ 1 ∣ m :=
      (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mpr (by lia)
    simpa using h
  have h4ndvd : ¬ 4 ∣ m := fun h4 ↦
    absurd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hm0).mp
      (by rwa [show (4 : ℕ) = 2 ^ 2 by norm_num] at h4)) (by lia)
  exact hm (by omega)

private theorem span_singleton_natCast_eq_of_finrank_eq_one
    (hd1 : Module.finrank ℚ K = 1) (p : ℕ) (hp : p.Prime) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hmem : (p : 𝓞 K) ∈ 𝔭) : Ideal.span {(p : 𝓞 K)} = 𝔭 := by
  have hrank : Module.finrank ℤ (𝓞 K) = 1 := by rw [NumberField.RingOfIntegers.rank, hd1]
  have hNspan : Ideal.absNorm (Ideal.span {(p : 𝓞 K)}) = p := by
    rw [Ideal.absNorm_span_singleton,
      show ((p : ℕ) : 𝓞 K) = algebraMap ℤ (𝓞 K) (p : ℤ) by push_cast; rfl,
      Algebra.norm_algebraMap, hrank, Int.natAbs_pow, Int.natAbs_natCast, pow_one]
  have hle : Ideal.span {(p : 𝓞 K)} ≤ 𝔭 := (Ideal.span_singleton_le_iff_mem _).mpr hmem
  obtain ⟨C, hC⟩ := Ideal.dvd_iff_le.mpr hle
  have hNmul : Ideal.absNorm 𝔭 * Ideal.absNorm C = p := by rw [← map_mul, ← hC, hNspan]
  have hN𝔭1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ ‹𝔭.IsPrime›.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  have hN𝔭eq : Ideal.absNorm 𝔭 = p :=
    (Nat.Prime.eq_one_or_self_of_dvd hp _ ⟨_, hNmul.symm⟩).resolve_left hN𝔭1
  have hNC1 : Ideal.absNorm C = 1 := by
    rw [hN𝔭eq] at hNmul
    exact Nat.eq_of_mul_eq_mul_left hp.pos (by rwa [mul_one])
  rw [hC, Ideal.absNorm_eq_one_iff.mp hNC1, Ideal.mul_top]

omit [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] in

private theorem coprime_absNorm_of_unramified_of_finrank_eq_one
    (hd1 : Module.finrank ℚ K = 1) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime] (h𝔭 : 𝔭 ≠ ⊥)
    (hunr : UnramifiedIn K L 𝔭) (hm : m % 4 ≠ 2) : (Ideal.absNorm 𝔭).Coprime m := by
  classical
  by_contra hncop
  obtain ⟨p, hpm, hpmem𝔭⟩ := exists_primeFactor_natCast_mem_of_not_coprime K m 𝔭 h𝔭 hncop
  have hp : p.Prime := (Nat.mem_primeFactors.mp hpm).1
  have : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpm
  have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hpm).2.2
  set v := m.factorization p with hv
  have hv1 : 1 ≤ v := by rw [hv]; exact hp.factorization_pos_of_dvd hm0 hpdvd
  obtain ⟨k, hk⟩ : ∃ k, v = k + 1 := ⟨v - 1, by lia⟩
  have hbad : ¬ (p = 2 ∧ k = 0) := by
    rintro ⟨rfl, rfl⟩
    exact factorization_two_ne_one_of_mod_four hm0 hm (by rw [← hv, hk])
  have hpvdvd : p ^ v ∣ m := by rw [hv]; exact Nat.ordProj_dvd m p
  obtain ⟨ζm, hζm⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m) (NeZero.ne m)
  set q := m / p ^ v with hq
  have hqdvd : q ∣ m := Nat.div_dvd_of_dvd hpvdvd
  have hq0 : q ≠ 0 := Nat.div_ne_zero_iff.mpr
    ⟨pow_ne_zero _ hp.ne_zero, Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpvdvd⟩
  set ζ' : 𝓞 L := hζm.toInteger ^ q
  have hmq : m / q = p ^ (k + 1) := by rw [hq, Nat.div_div_self hpvdvd hm0, ← hk]
  have hζ' : IsPrimitiveRoot ζ' (p ^ (k + 1)) := by
    have h := hζm.toInteger_isPrimitiveRoot.pow_of_dvd hq0 hqdvd
    rwa [hmq] at h
  have hassoc : Associated (p : 𝓞 L) ((ζ' - 1) ^ (p ^ k * (p - 1))) :=
    associated_natCast_sub_one_pow hζ'
  have hφ2 : 2 ≤ p ^ k * (p - 1) := two_le_pow_mul_pred hp hbad
  have hspan𝔭 : Ideal.span {(p : 𝓞 K)} = 𝔭 :=
    span_singleton_natCast_eq_of_finrank_eq_one K hd1 p hp 𝔭 hpmem𝔭
  have : 𝔭.IsMaximal := ‹𝔭.IsPrime›.isMaximal h𝔭
  obtain ⟨𝔓, h𝔓max, h𝔓lo⟩ :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral (R := 𝓞 K) (S := 𝓞 L) 𝔭
  have : 𝔓.IsPrime := h𝔓max.isPrime
  have := h𝔓lo
  have hnotdvd : ¬ 𝔓 ∣ differentIdeal (𝓞 K) (𝓞 L) := by
    rw [not_dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L)]
    exact hunr.2 𝔓 h𝔓max h𝔓lo
  apply hnotdvd
  have hdvd2 : 𝔓 ^ 2 ∣ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
    have hmapeq : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
      rw [← hspan𝔭, Ideal.map_span, Set.image_singleton, map_natCast]
    have hspanL : Ideal.span {(p : 𝓞 L)} = (Ideal.span {ζ' - 1}) ^ (p ^ k * (p - 1)) := by
      rw [Ideal.span_singleton_pow]
      exact Ideal.span_singleton_eq_span_singleton.mpr hassoc
    have hpmem𝔓 : (p : 𝓞 L) ∈ 𝔓 := by
      have h1 : algebraMap (𝓞 K) (𝓞 L) (p : 𝓞 K) ∈ 𝔓 := by
        rw [h𝔓lo.over] at hpmem𝔭; exact hpmem𝔭
      rwa [map_natCast] at h1
    have hsub𝔓 : ζ' - 1 ∈ 𝔓 := by
      have hpow : (ζ' - 1) ^ (p ^ k * (p - 1)) ∈ 𝔓 := by
        obtain ⟨u, hu⟩ := hassoc
        rw [← hu]; exact Ideal.mul_mem_right _ _ hpmem𝔓
      exact ‹𝔓.IsPrime›.mem_of_pow_mem _ hpow
    have hdvd1 : 𝔓 ∣ Ideal.span {ζ' - 1} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hsub𝔓)
    rw [hmapeq, hspanL]
    exact dvd_trans (pow_dvd_pow 𝔓 hφ2) (pow_dvd_pow_of_dvd hdvd1 _)
  simpa using pow_sub_one_dvd_differentIdeal (𝓞 K) 𝔓 2 h𝔭 hdvd2

open UniqueFactorizationMonoid in

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem card_fibre_bound_eq_one {ζ : L} (hζ : IsPrimitiveRoot ζ m)
    (hd1 : Module.finrank ℚ K = 1) (hm : m % 4 ≠ 2) :
    ∃ κ C' : ℝ, ∀ g : Gal(L/K), ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧ frobeniusIdeal K L 𝔞 = g} : ℝ)
          - κ * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨κ₀, C₀, hunif⟩ := exists_kappa_uniform K L m hζ
  refine ⟨κ₀, C₀, fun g N hN1 ↦ ?_⟩
  have hbadtop : (finite_isBadPart K L m N).toFinset = {⊤} := by
    refine Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun 𝔟 h𝔟 ↦ ?_⟩
    · rw [Set.Finite.mem_toFinset]
      refine ⟨by rw [Ne, ← Ideal.one_eq_top]; exact one_ne_zero, fun 𝔭 h𝔭 ↦ ?_, ?_⟩
      · rw [← Ideal.one_eq_top, normalizedFactors_one] at h𝔭
        exact absurd h𝔭 (Multiset.notMem_zero _)
      · rw [Ideal.absNorm_top]; exact hN1
    · rw [Set.Finite.mem_toFinset] at h𝔟
      obtain ⟨h0, hfac, _⟩ := h𝔟
      by_contra htop
      have hfac0 : normalizedFactors 𝔟 ≠ 0 := by
        intro h
        have : 𝔟 = 1 := by
          have hp := Ideal.prod_normalizedFactors_eq_self h0
          rw [h, Multiset.prod_zero] at hp; exact hp.symm
        rw [Ideal.one_eq_top] at this; exact htop this
      obtain ⟨𝔭, h𝔭⟩ := Multiset.exists_mem_of_ne_zero hfac0
      have hprime := prime_of_normalized_factor 𝔭 h𝔭
      have : 𝔭.IsPrime := Ideal.isPrime_of_prime hprime
      exact (hfac 𝔭 h𝔭).2 (coprime_absNorm_of_unramified_of_finrank_eq_one K L m hd1 𝔭
        hprime.ne_zero (hfac 𝔭 h𝔭).1 hm)
  rw [card_L2_eq_sum_residue K L m hζ g N, hbadtop, Finset.sum_singleton,
    frobeniusIdeal_one, inv_one, mul_one, Ideal.absNorm_top, Nat.div_one]
  exact hunif (hζ.autToPow K g) ⟨g, rfl⟩ N hN1

end L2Assembly

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem exists_card_frobeniusIdeal_fibre_sub_kappa_mul_le
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) :
    ∃ κ C' : ℝ, ∀ g : Gal(L/K), ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobeniusIdeal K L 𝔞 = g} : ℝ)
          - κ * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  obtain ⟨ζ, hζ⟩ :=
    IsCyclotomicExtension.exists_isPrimitiveRoot K L (Set.mem_singleton m) (NeZero.ne m)
  rcases Nat.lt_or_ge (Module.finrank ℚ K) 2 with hlt | hge
  · have hd1 : Module.finrank ℚ K = 1 := le_antisymm (by lia) Module.finrank_pos
    exact card_fibre_bound_eq_one K L m hζ hd1 hm
  · exact card_fibre_bound_two_le K L m hζ hge

private theorem card_unramifiedSupported_frobeniusValueFibre_eq_sum
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (ζ : ℂ) (N : ℕ) :
    Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ}
        = ∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ}, Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
            (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
              frobeniusIdeal K L 𝔞 = g.1} := by
  classical
  have hfinN : Finite {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N} :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).to_subtype
  have hfin : ∀ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
      Finite {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobeniusIdeal K L 𝔞 = g.1} := fun g ↦
    Finite.of_injective
      (fun a ↦ (⟨a.1, a.2.2.1⟩ : {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N}))
      (fun _ _ hab ↦ by ext1; simpa using hab)
  rw [← Nat.card_sigma]
  refine (Nat.card_congr (Equiv.ofBijective
    (fun a ↦ (⟨a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, by rw [a.2.2.2.2.2]; exact a.1.2⟩ :
      {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ})) ⟨?_, ?_⟩)).symm
  · rintro ⟨⟨g₁, hg₁⟩, ⟨𝔞, ha1, ha2, haU, ha3⟩⟩ ⟨⟨g₂, hg₂⟩, ⟨𝔟, hb1, hb2, hbU, hb3⟩⟩ hab
    have h𝔞𝔟 : 𝔞 = 𝔟 := congrArg Subtype.val hab
    subst h𝔞𝔟
    have hg : g₁ = g₂ := ha3.symm.trans hb3
    subst hg
    rfl
  · rintro ⟨𝔞, h1, h2, hU, h3⟩
    exact ⟨⟨⟨frobeniusIdeal K L 𝔞, h3⟩, ⟨𝔞, h1, h2, hU, rfl⟩⟩, rfl⟩

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem exists_card_galoisCharacterOnIdeal_eq_const_mul_add_pow
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∃ C C' : ℝ, ∀ ζ : ℂ, ζ ^ orderOf χ = 1 → ∀ N : ℕ, 1 ≤ N →
      |(Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = ζ} : ℝ)
          - C * (N : ℝ)|
        ≤ C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨κ, C₂, hL2⟩ := exists_card_frobeniusIdeal_fibre_sub_kappa_mul_le K L m hm
  set κ₀ : ℕ := Nat.card (MonoidHom.ker χ) with hκ₀
  refine ⟨(κ₀ : ℝ) * κ, (κ₀ : ℝ) * C₂, fun ζ hζ N hN ↦ ?_⟩
  set P : ℝ := (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) with hP
  have hord : 0 < orderOf χ := orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)
  have hζ0 : ζ ≠ 0 := by
    intro h; subst h
    rw [zero_pow hord.ne'] at hζ
    exact zero_ne_one hζ
  set ζu : ℂˣ := Units.mk0 ζ hζ0
  have hζuval : (ζu : ℂ) = ζ := rfl
  have hζun : ζu ^ orderOf χ = 1 := by
    apply Units.ext; push_cast; rw [hζuval]; exact hζ
  set B : ℝ := (Nat.card {𝔞 : Ideal (𝓞 K) //
      𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
        (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
          (χ (frobeniusIdeal K L 𝔞) : ℂ) = ζ} : ℝ) with hB
  have hAB : (Nat.card {𝔞 : Ideal (𝓞 K) //
      𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = ζ} : ℝ) = B := by
    rw [hB]
    exact congrArg _
      (card_valueFibre_eq_card_unramifiedSupported_frobeniusValueFibre K L m χ ζ hζ0 N)
  rw [hAB]
  have hpart : B = ∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
      (Nat.card {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
          (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
            frobeniusIdeal K L 𝔞 = g.1} : ℝ) := by
    rw [hB, card_unramifiedSupported_frobeniusValueFibre_eq_sum K L m χ ζ N, Nat.cast_sum]
  have hSκ₀ : Nat.card {g : Gal(L/K) // (χ g : ℂ) = ζ} = κ₀ := by
    rw [hκ₀]
    have heq : {g : Gal(L/K) // (χ g : ℂ) = ζ} = {g : Gal(L/K) // χ g = ζu} := by
      congr 1; ext g
      rw [← hζuval]
      exact ⟨fun h ↦ Units.ext h, fun h ↦ congrArg Units.val h⟩
    rw [heq]
    let : CommGroup Gal(L/K) := { mul_comm := mul_comm' }
    exact card_charFibre_eq_card_ker χ ζu hζun
  have hcardℝ : (Fintype.card {g : Gal(L/K) // (χ g : ℂ) = ζ} : ℝ) = (κ₀ : ℝ) := by
    rw [← Nat.card_eq_fintype_card, hSκ₀]
  rw [hpart]
  calc
    |∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
          (Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobeniusIdeal K L 𝔞 = g.1} : ℝ)
          - (κ₀ : ℝ) * κ * N|
        = |∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
            ((Nat.card {𝔞 : Ideal (𝓞 K) //
              𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
                (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                  frobeniusIdeal K L 𝔞 = g.1} : ℝ) - κ * N)| := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardℝ]
          ring_nf
    _ ≤ ∑ g : {g : Gal(L/K) // (χ g : ℂ) = ζ},
          |(Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧
              (∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭) ∧
                frobeniusIdeal K L 𝔞 = g.1} : ℝ) - κ * N| :=
          Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g : {g : Gal(L/K) // (χ g : ℂ) = ζ}, C₂ * P :=
          Finset.sum_le_sum fun g _ ↦ hL2 g.1 N hN
    _ = (κ₀ : ℝ) * C₂ * P := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardℝ]; ring

private theorem sum_nthRootsFinset_eq_zero {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} {n : ℕ} (hζ : IsPrimitiveRoot ζ n) (hn : 1 < n) :
    ∑ v ∈ Polynomial.nthRootsFinset n (1 : R), v = 0 := by
  classical
  have hn0 : n ≠ 0 := by lia
  have hζ0 : ζ ≠ 0 := hζ.ne_zero hn0
  have hmem : ∀ {z : R}, z ∈ Polynomial.nthRootsFinset n (1 : R) ↔ z ^ n = 1 := fun {z} ↦
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hn0) 1
  have himg : (Polynomial.nthRootsFinset n (1 : R)).image (ζ * ·) =
      Polynomial.nthRootsFinset n 1 := by
    refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
      (Finset.card_image_of_injective _ (mul_right_injective₀ hζ0)).ge
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact hmem.mpr (by rw [mul_pow, hζ.pow_eq_one, one_mul, hmem.mp hv])
  have hshift : ∑ v ∈ Polynomial.nthRootsFinset n (1 : R), v =
      ζ * ∑ v ∈ Polynomial.nthRootsFinset n 1, v := by
    nth_rewrite 1 [← himg]
    rw [Finset.sum_image fun a _ b _ h ↦ mul_right_injective₀ hζ0 h, Finset.mul_sum]
  rcases mul_eq_zero.mp (by rw [sub_mul, one_mul, ← hshift, sub_self] :
      (ζ - 1) * ∑ v ∈ Polynomial.nthRootsFinset n (1 : R), v = 0) with h | h
  · exact absurd (sub_eq_zero.mp h) (hζ.ne_one hn)
  · exact h

private theorem galoisCharacterOnIdeal_mem_insert_zero_nthRootsFinset
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (𝔞 : Ideal (𝓞 K)) :
    galoisCharacterOnIdeal K L χ 𝔞 ∈
      insert (0 : ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1) := by
  classical
  by_cases hU : ∀ 𝔭 ∈ UniqueFactorizationMonoid.normalizedFactors 𝔞, UnramifiedIn K L 𝔭
  · refine Finset.mem_insert_of_mem
      (Polynomial.mem_nthRootsFinset (orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)) 1 |>.mpr ?_)
    rw [galoisCharacterOnIdeal_eq_char_frobeniusIdeal K L m χ hU,
      ← Units.val_pow_eq_pow_val, ← MonoidHom.pow_apply, pow_orderOf_eq_one,
      MonoidHom.one_apply, Units.val_one]
  · push Not at hU
    obtain ⟨𝔭, h𝔭, hram⟩ := hU
    rw [galoisCharacterOnIdeal_eq_map_prod,
      Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨𝔭, h𝔭, if_neg hram⟩)]
    exact Finset.mem_insert_self _ _

private theorem sum_galoisCharacterOnIdeal_eq_sum_card_sub_mul
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (χ : galoisCharacter K L) (hord2 : 1 < orderOf χ) (C₀ : ℝ)
    (N : ℕ) [Fintype {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N}] :
    ∑ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        galoisCharacterOnIdeal K L χ 𝔞.1
      = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1,
          (((Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
              - C₀ * N : ℝ) : ℂ) * v := by
  classical
  obtain ⟨ζ₀, hζ₀⟩ : ∃ z : ℂ, IsPrimitiveRoot z (orderOf χ) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ (by lia)⟩
  have h0R : (0 : ℂ) ∉ Polynomial.nthRootsFinset (orderOf χ) 1 := fun h ↦ by
    rw [Polynomial.mem_nthRootsFinset (by lia) 1, zero_pow (by lia)] at h
    exact zero_ne_one h
  calc ∑ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        galoisCharacterOnIdeal K L χ 𝔞.1
      = ∑ v ∈ insert (0 : ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1),
          ∑ 𝔞 ∈ (Finset.univ : Finset {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N})
            with galoisCharacterOnIdeal K L χ 𝔞.1 = v, v :=
        (Finset.sum_fiberwise_of_maps_to'
          (fun 𝔞 _ ↦ galoisCharacterOnIdeal_mem_insert_zero_nthRootsFinset K L m χ 𝔞.1)
          fun z : ℂ ↦ z).symm
    _ = ∑ v ∈ insert (0 : ℂ) (Polynomial.nthRootsFinset (orderOf χ) 1),
          (Nat.card {𝔞 : Ideal (𝓞 K) //
            𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℂ) * v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [Finset.sum_const, nsmul_eq_mul]
        refine congrArg (· * v) (congrArg (Nat.cast : ℕ → ℂ) ?_)
        rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
        exact Nat.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter
          (fun 𝔞 : Ideal (𝓞 K) ↦ 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N)
          (fun 𝔞 ↦ galoisCharacterOnIdeal K L χ 𝔞 = v)).trans
          (Equiv.subtypeEquivRight fun 𝔞 ↦ and_assoc))
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, (Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℂ) * v := by
        rw [Finset.sum_insert h0R, mul_zero, zero_add]
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, ((((Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
            - C₀ * N : ℝ) : ℂ) * v + ((C₀ * N : ℝ) : ℂ) * v) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        push_cast
        ring
    _ = ∑ v ∈ Polynomial.nthRootsFinset (orderOf χ) 1, (((Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
            - C₀ * N : ℝ) : ℂ) * v := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum,
          sum_nthRootsFinset_eq_zero hζ₀ hord2, mul_zero, add_zero]

private theorem finite_nonzeroIdeal_absNorm_le (K : Type) [Field K] [NumberField K] (N : ℕ) :
    Finite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N} :=
  haveI : Finite {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N} :=
    (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 K) N).to_subtype
  Finite.of_injective (fun a ↦ (⟨a.1, a.2.2⟩ : {𝔞 : Ideal (𝓞 K) // Ideal.absNorm 𝔞 ≤ N}))
    fun _ _ hab ↦ Subtype.ext (by simpa using hab)

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem character_sum_geometry_of_numbers_bound
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ N : ℕ,
      ‖∑' 𝔞 : {𝔞 : Ideal (𝓞 K) //
                𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N},
        galoisCharacterOnIdeal K L χ 𝔞.1‖
        ≤ C * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
  classical
  obtain ⟨C₀, C', hcount⟩ := exists_card_galoisCharacterOnIdeal_eq_const_mul_add_pow K L m hm χ _hχ
  refine ⟨(orderOf χ : ℝ) * C', fun N ↦ ?_⟩
  have hC' : 0 ≤ C' := (abs_nonneg _).trans (by simpa using hcount 1 (one_pow _) 1 le_rfl)
  rcases Nat.eq_zero_or_pos N with rfl | hN1
  · have : IsEmpty {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ 0} :=
      ⟨fun 𝔞 ↦ 𝔞.2.1 (Ideal.absNorm_eq_zero_iff.mp (Nat.le_zero.mp 𝔞.2.2))⟩
    rw [tsum_empty, norm_zero]
    positivity
  have hord0 : orderOf χ ≠ 0 := (orderOf_pos_iff.mpr (isOfFinOrder_of_finite χ)).ne'
  have hord2 : 1 < orderOf χ :=
    lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr hord0) fun h ↦ _hχ (orderOf_eq_one_iff.mp h.symm)
  obtain ⟨ζ₀, hζ₀⟩ : ∃ z : ℂ, IsPrimitiveRoot z (orderOf χ) :=
    ⟨_, Complex.isPrimitiveRoot_exp _ hord0⟩
  set R : Finset ℂ := Polynomial.nthRootsFinset (orderOf χ) (1 : ℂ) with hR
  have hmemR : ∀ {z : ℂ}, z ∈ R ↔ z ^ orderOf χ = 1 := fun {z} ↦
    Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hord0) 1
  have := finite_nonzeroIdeal_absNorm_le K N
  have := Fintype.ofFinite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N}
  rw [tsum_fintype, sum_galoisCharacterOnIdeal_eq_sum_card_sub_mul K L m χ hord2 C₀ N]
  calc ‖∑ v ∈ R, (((Nat.card {𝔞 : Ideal (𝓞 K) //
        𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
          - C₀ * N : ℝ) : ℂ) * v‖
      ≤ ∑ v ∈ R, ‖(((Nat.card {𝔞 : Ideal (𝓞 K) //
          𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ N ∧ galoisCharacterOnIdeal K L χ 𝔞 = v} : ℝ)
            - C₀ * N : ℝ) : ℂ) * v‖ := norm_sum_le _ _
    _ ≤ ∑ _v ∈ R, C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun v hv ↦ ?_
        rw [norm_mul, Complex.norm_eq_one_of_pow_eq_one (hmemR.mp hv) hord0, mul_one,
          Complex.norm_real, Real.norm_eq_abs]
        exact hcount v (hmemR.mp hv) N hN1
    _ = (orderOf χ : ℝ) * C' * (N : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹) := by
        rw [Finset.sum_const, hR, hζ₀.card_nthRootsFinset, nsmul_eq_mul]
        ring

private noncomputable def galoisCharacterCoeff
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (n : ℕ) : ℂ :=
  ∑' 𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}, galoisCharacterOnIdeal K L χ 𝔞.1.1

private theorem finite_nonzeroIdeal_absNorm_eq
    (K : Type) [Field K] [NumberField K] (n : ℕ) :
    Finite {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n} :=
  Set.Finite.to_subtype <| Set.Finite.of_finite_image (f := fun I : NonzeroIdeal K ↦ I.1)
    ((Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).subset (by rintro _ ⟨⟨I, _⟩, rfl, rfl⟩; rfl))
    (fun _ _ _ _ ↦ Subtype.ext)

@[simp] private theorem galoisCharacterCoeff_zero
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) : galoisCharacterCoeff K L χ 0 = 0 := by
  have : IsEmpty {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = 0} :=
    ⟨fun 𝔞 ↦ 𝔞.1.2 (Ideal.absNorm_eq_zero_iff.mp 𝔞.2)⟩
  rw [galoisCharacterCoeff, tsum_empty]

private theorem norm_galoisCharacterCoeff_le
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (n : ℕ) :
    ‖galoisCharacterCoeff K L χ n‖ ≤ (idealNormMultiplicity K n : ℝ) := by
  have := finite_nonzeroIdeal_absNorm_eq K n
  have := Fintype.ofFinite {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}
  calc ‖galoisCharacterCoeff K L χ n‖
      ≤ ∑' 𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n},
          ‖galoisCharacterOnIdeal K L χ 𝔞.1.1‖ :=
        norm_tsum_le_tsum_norm Summable.of_finite
    _ = ∑ 𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n},
          ‖galoisCharacterOnIdeal K L χ 𝔞.1.1‖ := tsum_fintype _
    _ ≤ ∑ _𝔞 : {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = n}, (1 : ℝ) :=
        Finset.sum_le_sum fun 𝔞 _ ↦ norm_galoisCharacterOnIdeal_le_one K L χ 𝔞.1.1
    _ = (idealNormMultiplicity K n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, idealNormMultiplicity,
          Nat.card_eq_fintype_card]
        simp [Finset.card_univ]

private theorem sum_galoisCharacterCoeff_eq_tsum_absNorm_le
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, galoisCharacterCoeff K L χ k =
      ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n},
        galoisCharacterOnIdeal K L χ 𝔞.1 := by
  classical
  have := finite_nonzeroIdeal_absNorm_le K n
  have := Fintype.ofFinite {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n}
  rw [tsum_fintype, ← Finset.sum_fiberwise_of_maps_to (t := Finset.Icc 1 n)
      (g := fun 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n} ↦ Ideal.absNorm 𝔞.1)
      (fun 𝔞 _ ↦ Finset.mem_Icc.mpr
        ⟨Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔞.2.1), 𝔞.2.2⟩)
      (fun 𝔞 ↦ galoisCharacterOnIdeal K L χ 𝔞.1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [galoisCharacterCoeff, ← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
  have := finite_nonzeroIdeal_absNorm_eq K k
  have := Fintype.ofFinite {𝔞 : NonzeroIdeal K // Ideal.absNorm 𝔞.1 = k}
  rw [tsum_fintype]
  exact Fintype.sum_equiv
    { toFun := fun ⟨⟨𝔞, h𝔞ne⟩, hnorm⟩ ↦
        (⟨⟨𝔞, h𝔞ne, hnorm.le.trans (Finset.mem_Icc.mp hk).2⟩, hnorm⟩ :
          {x : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥ ∧ Ideal.absNorm 𝔞 ≤ n} // Ideal.absNorm x.1 = k})
      invFun := fun ⟨⟨𝔞, h𝔞⟩, hnorm⟩ ↦ ⟨⟨𝔞, h𝔞.1⟩, hnorm⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl } _ _ fun _ ↦ rfl

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem sum_galoisCharacterCoeff_isBigO
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, galoisCharacterCoeff K L χ k)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 - (Module.finrank ℚ K : ℝ)⁻¹)) := by
  obtain ⟨C, hC⟩ := character_sum_geometry_of_numbers_bound K L m hm χ _hχ
  refine Asymptotics.isBigO_iff.mpr ⟨C, Filter.Eventually.of_forall fun n ↦ ?_⟩
  rw [sum_galoisCharacterCoeff_eq_tsum_absNorm_le K L χ n,
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact hC n

private theorem sum_norm_galoisCharacterCoeff_isBigO
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) :
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, ‖galoisCharacterCoeff K L χ k‖)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ (1 : ℝ)) := by
  refine (Asymptotics.isBigO_of_le Filter.atTop fun n ↦ ?_).trans
    (sum_idealNormMultiplicity_isBigO K)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)]
  exact Finset.sum_le_sum fun k _ ↦ norm_galoisCharacterCoeff_le K L χ k

private theorem lseries_galoisCharacterCoeff_eq_tsum
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (s : ℂ) (hs : 1 < s.re) :
    LSeries (galoisCharacterCoeff K L χ) s =
      ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
        galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s) := by
  classical
  set e := Equiv.sigmaFiberEquiv (fun I : NonzeroIdeal K ↦ Ideal.absNorm I.1) with he
  have hsummable : Summable fun I : NonzeroIdeal K ↦
      ‖galoisCharacterOnIdeal K L χ I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun I ↦ ?_)
      (hasSum_nonzeroIdeal_absNorm_cpow K hs).summable.norm
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_galoisCharacterOnIdeal_le_one K L χ I.1)
  have hsummable_sigma : Summable fun p : Σ n, {I : NonzeroIdeal K // Ideal.absNorm I.1 = n} ↦
      galoisCharacterOnIdeal K L χ (e p).1 * (Ideal.absNorm (e p).1 : ℂ) ^ (-s) :=
    (e.summable_iff (f := fun I : NonzeroIdeal K ↦
      galoisCharacterOnIdeal K L χ I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s))).mpr hsummable.of_norm
  have hfiber_val : ∀ n : ℕ,
      (∑' y : {I : NonzeroIdeal K // Ideal.absNorm I.1 = n},
        galoisCharacterOnIdeal K L χ (y.1).1 * (Ideal.absNorm (y.1).1 : ℂ) ^ (-s))
        = galoisCharacterCoeff K L χ n * (n : ℂ) ^ (-s) := fun n ↦ by
    have hconst : ∀ y : {I : NonzeroIdeal K // Ideal.absNorm I.1 = n},
        galoisCharacterOnIdeal K L χ (y.1).1 * (Ideal.absNorm (y.1).1 : ℂ) ^ (-s) =
          galoisCharacterOnIdeal K L χ (y.1).1 * (n : ℂ) ^ (-s) := fun y ↦ by rw [y.2]
    rw [tsum_congr hconst, tsum_mul_right, galoisCharacterCoeff]
  rw [show LSeries (galoisCharacterCoeff K L χ) s =
      ∑' n, galoisCharacterCoeff K L χ n * (n : ℂ) ^ (-s) from
    tsum_congr fun n ↦ LSeries.term_def₀ (galoisCharacterCoeff_zero K L χ) s n,
    ← e.tsum_eq (fun I : NonzeroIdeal K ↦
      galoisCharacterOnIdeal K L χ I.1 * (Ideal.absNorm I.1 : ℂ) ^ (-s)),
    hsummable_sigma.tsum_sigma]
  exact (tsum_congr hfiber_val).symm

open MeasureTheory Set in
private theorem setIntegral_Ioi_one_mul_cpow_eq_mellin (S : ℝ → ℂ) (hS : ∀ t < 1, S t = 0) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), S t * (t : ℂ) ^ (-(s + 1)) = mellin S (-s) := by
  rw [mellin, show (∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (-s - 1) • S t) =
      ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-s - 1) • S t from ?_]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [smul_eq_mul]
    ring_nf
  · have hinter : Ioi (0 : ℝ) ∩ Ioi (1 : ℝ) = Ioi (1 : ℝ) :=
      inter_eq_right.mpr (Ioi_subset_Ioi (by norm_num))
    rw [← hinter, ← setIntegral_indicator measurableSet_Ioi]
    refine setIntegral_congr_ae measurableSet_Ioi ?_
    filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 1 from
      ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 1} = 0)] with t ht _
    rw [indicator_apply]
    by_cases h1 : t ∈ Ioi (1 : ℝ)
    · rw [if_pos h1]
    · rw [if_neg h1, hS t (lt_of_le_of_ne (not_lt.mp (by simpa using h1)) ht), smul_zero]

open Filter Topology Set MeasureTheory Asymptotics in

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem artinLSeries_analytic_extension
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∃ Lf : ℂ → ℂ,
      AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} ∧
      (∀ s : ℂ, 1 < s.re →
        Lf s =
          ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
            galoisCharacterOnIdeal K L χ 𝔞.1 *
              (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) := by
  classical
  set r : ℝ := 1 - (Module.finrank ℚ K : ℝ)⁻¹ with hr_def
  have hrinv : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [inv_pos]; exact_mod_cast Module.finrank_pos
  have hr0 : 0 ≤ r := by
    rw [hr_def, sub_nonneg, inv_le_one_iff₀]; right; exact_mod_cast Module.finrank_pos
  have hr1 : r < 1 := by rw [hr_def]; linarith
  set S : ℝ → ℂ := fun t ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, galoisCharacterCoeff K L χ k with hS_def
  have hS_zero : ∀ t : ℝ, t < 1 → S t = 0 := fun t ht ↦ by
    change ∑ k ∈ Finset.Icc 1 ⌊t⌋₊, galoisCharacterCoeff K L χ k = 0
    rw [Nat.floor_eq_zero.mpr ht, Finset.Icc_eq_empty (by norm_num), Finset.sum_empty]
  have hS_bigO : S =O[Filter.atTop] (fun t : ℝ ↦ t ^ r) :=
    ((sum_galoisCharacterCoeff_isBigO K L m hm χ _hχ).comp_tendsto
      tendsto_nat_floor_atTop).trans <|
      isEquivalent_nat_floor.isBigO.rpow hr0 (Filter.eventually_ge_atTop 0)
  refine ⟨fun s ↦ s * mellin S (-s), ?_, fun s hs ↦ ?_⟩
  · refine DifferentiableOn.analyticOn (fun s₀ hs₀ ↦ ?_)
      (isOpen_lt continuous_const Complex.continuous_re)
    have hs₀' : r < s₀.re := hs₀
    have hfc : LocallyIntegrableOn S (Ioi (0 : ℝ)) := by
      simpa only [one_mul] using (locallyIntegrableOn_mul_sum_Icc (a := 0) (m := 1)
        (galoisCharacterCoeff K L χ) le_rfl (locallyIntegrableOn_const 1)).mono_set
          Set.Ioi_subset_Ici_self
    have hf_top : S =O[Filter.atTop] (fun t : ℝ ↦ t ^ (-(-r))) := by rw [neg_neg]; exact hS_bigO
    have hf_bot : S =O[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (-(-s₀.re - 1))) :=
      Filter.EventuallyEq.trans_isBigO
        (by filter_upwards [Ioo_mem_nhdsGT one_pos] with t ht using
          hS_zero t (Set.mem_Ioo.mp ht).2) (Asymptotics.isBigO_zero _ _)
    have hmellin : DifferentiableAt ℂ (mellin S) (-s₀) :=
      mellin_differentiableAt_of_isBigO_rpow hfc hf_top (by rw [Complex.neg_re]; linarith)
        hf_bot (by rw [Complex.neg_re]; linarith)
    exact (differentiableAt_id.mul (hmellin.comp s₀ differentiableAt_id.neg)).differentiableWithinAt
  · have hssum : LSeriesSummable (galoisCharacterCoeff K L χ) s :=
      LSeriesSummable_of_sum_norm_bigO (sum_norm_galoisCharacterCoeff_isBigO K L χ) zero_le_one
        (by exact_mod_cast hs)
    rw [← lseries_galoisCharacterCoeff_eq_tsum K L χ s hs,
      LSeries_eq_mul_integral (galoisCharacterCoeff K L χ) hr0
        (lt_of_lt_of_le hr1 (by exact_mod_cast hs.le)) hssum
        (sum_galoisCharacterCoeff_isBigO K L m hm χ _hχ),
      setIntegral_Ioi_one_mul_cpow_eq_mellin S hS_zero s]

open Filter Topology Set in

private theorem logDedekindZeta_re_tendsto_atTop
    (L : Type) [Field L] [NumberField L] :
    Tendsto (fun s : ℝ ↦ Real.log (NumberField.dedekindZeta L (s : ℂ)).re)
      (𝓝[>] (1 : ℝ)) atTop := by
  obtain ⟨C, hC⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded L
  have hlog : Tendsto (fun s : ℝ ↦ Real.log (1 / (s - 1)) + -C) (𝓝[>] (1 : ℝ)) atTop :=
    tendsto_log_one_div_sub_one_atTop.atTop_add tendsto_const_nhds
  refine tendsto_atTop_mono' _ ?_ hlog
  filter_upwards [hC] with s hs
  linarith [(abs_le.mp hs).1]

open Filter Topology Set in

private theorem analytic_log_norm_le_of_apply_eq_zero {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f 1) (hf0 : f 1 = 0)
    (hne : ¬ ∀ᶠ z in 𝓝 (1 : ℂ), f z = 0) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖f (s : ℂ)‖ ≤ -Real.log (1 / (s - 1)) + C := by
  obtain ⟨n, g, hg_an, hg_ne, hg_eq⟩ :=
    (AnalyticAt.exists_eventuallyEq_pow_smul_nonzero_iff hf).mpr hne
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · refine absurd ?_ hg_ne
      have := hg_eq.self_of_nhds
      rw [pow_zero, one_smul] at this
      rw [← this, hf0]
    · exact h
  have hg_cont : ContinuousAt g 1 := hg_an.continuousAt
  have hCg : ∀ᶠ z in 𝓝 (1 : ℂ), ‖g z‖ ≤ ‖g 1‖ + 1 := by
    filter_upwards [hg_cont.norm.eventually (Metric.ball_mem_nhds ‖g 1‖ one_pos)] with z hz
    rw [Real.dist_eq] at hz
    linarith [(abs_lt.mp hz).2]
  have hg0 : ∀ᶠ z in 𝓝 (1 : ℂ), g z ≠ 0 := hg_cont.eventually_ne hg_ne
  refine ⟨‖g 1‖ + 1, ?_⟩
  have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hIoo : Set.Ioo (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [hmap.eventually hg_eq, hmap.eventually hCg, hmap.eventually hg0, hIoo]
    with s hfeq hgle hgne hsmem
  obtain ⟨hs1, hs2⟩ := hsmem
  have hpos : (0 : ℝ) < s - 1 := by linarith
  have hlt1 : s - 1 < 1 := by linarith
  have hgpos : (0 : ℝ) < ‖g (s : ℂ)‖ := norm_pos_iff.mpr hgne
  have hnorm : ‖f (s : ℂ)‖ = (s - 1) ^ n * ‖g (s : ℂ)‖ := by
    rw [hfeq, norm_smul, norm_pow]
    congr 2
    rw [show ((s : ℂ) - 1) = (((s - 1 : ℝ)) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg hpos.le]
  rw [hnorm, Real.log_mul (by positivity) hgpos.ne', Real.log_pow]
  have hlog_neg : Real.log (s - 1) < 0 := Real.log_neg hpos hlt1
  have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_step : (n : ℝ) * Real.log (s - 1) ≤ Real.log (s - 1) := by
    nlinarith [hn_ge, hlog_neg]
  have hloginv : -Real.log (1 / (s - 1)) = Real.log (s - 1) := by
    rw [one_div, Real.log_inv, neg_neg]
  rw [hloginv]
  have hgle' : Real.log ‖g (s : ℂ)‖ ≤ ‖g 1‖ + 1 := by
    calc Real.log ‖g (s : ℂ)‖ ≤ Real.log (‖g 1‖ + 1) :=
          Real.log_le_log hgpos hgle
      _ ≤ ‖g 1‖ + 1 := Real.log_le_self (by positivity)
  linarith

local instance galoisCharacter.instFintype
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] : Fintype (galoisCharacter K L) :=
  Fintype.ofFinite _

noncomputable def artinDirichletSeries
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (s : ℂ) : ℂ :=
  ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
    galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)

private theorem norm_one_sub_inv_sub_one_le {y : ℂ} (hy : ‖y‖ ≤ 1 / 2) :
    ‖(1 - y)⁻¹ - 1‖ ≤ 2 * ‖y‖ := by
  have hyne1 : (1 : ℂ) - y ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hy)
  have heq : (1 - y)⁻¹ - 1 = y * (1 - y)⁻¹ := by field_simp; ring
  rw [heq, norm_mul]
  have hnorm_lb : (2 : ℝ)⁻¹ ≤ ‖(1 : ℂ) - y‖ :=
    calc (2 : ℝ)⁻¹ = 1 - 1 / 2 := by norm_num
      _ ≤ 1 - ‖y‖ := by linarith
      _ ≤ ‖(1 : ℂ)‖ - ‖y‖ := by rw [norm_one]
      _ ≤ ‖(1 : ℂ) - y‖ := norm_sub_norm_le 1 y
  have hinv : ‖(1 - y)⁻¹‖ ≤ 2 := by
    rw [norm_inv, show (2 : ℝ) = (2⁻¹ : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) hnorm_lb
  rw [mul_comm 2 ‖y‖]
  gcongr

private theorem two_le_absNorm {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {𝔭 : Ideal R} (hp : 𝔭.IsPrime) (hb : 𝔭 ≠ ⊥) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have hne0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ hb (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  lia

private theorem norm_absNorm_cpow_neg_le_half {R : Type*} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] {s : ℂ} (hs : 1 < s.re)
    (𝔭 : {𝔭 : Ideal R // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}) :
    ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ ≤ 1 / 2 := by
  have h2le : 2 ≤ Ideal.absNorm 𝔭.1 := two_le_absNorm 𝔭.2.1 𝔭.2.2
  have hpos : 0 < Ideal.absNorm 𝔭.1 := by lia
  rw [Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re]
  have hb2 : (2 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := by exact_mod_cast h2le
  have hb1 : (1 : ℝ) ≤ (Ideal.absNorm 𝔭.1 : ℝ) := one_le_two.trans hb2
  calc (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s.re)
      ≤ (Ideal.absNorm 𝔭.1 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hb1 (by linarith)
    _ = ((Ideal.absNorm 𝔭.1 : ℝ))⁻¹ := Real.rpow_neg_one _
    _ ≤ (2 : ℝ)⁻¹ := by rw [inv_le_inv₀ (by linarith) (by norm_num)]; exact hb2
    _ = 1 / 2 := by norm_num

private theorem summable_norm_primeIdeal_factor_sub_one
    (L : Type) [Field L] [NumberField L] {s : ℂ} (hs : 1 < s.re) :
    Summable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1‖ := by
  have hsum : Summable fun 𝔞 : NonzeroIdeal L ↦ ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)‖ :=
    (hasSum_nonzeroIdeal_absNorm_cpow L hs).summable.norm
  have hsumP : Summable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(Ideal.absNorm 𝔓.1 : ℂ) ^ (-s)‖ :=
    hsum.comp_injective (i := fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      (⟨𝔓.1, 𝔓.2.2⟩ : NonzeroIdeal L))
      (fun a b h ↦ Subtype.ext (by simpa using h))
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun 𝔓 ↦ ?_) (hsumP.mul_left 2)
  exact norm_one_sub_inv_sub_one_le (norm_absNorm_cpow_neg_le_half (R := 𝓞 L) hs 𝔓)

private theorem hasProd_primeIdeal_factor
    (L : Type) [Field L] [NumberField L] {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹) (NumberField.dedekindZeta L s) := by
  have hmul : Multipliable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ := by
    simpa using multipliable_one_add_of_summable
      (f := fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1)
      (summable_norm_primeIdeal_factor_sub_one L hs)
  rw [dedekindZeta_eq_tprod_primeIdeal L hs]
  exact hmul.hasProd

private theorem multipliable_primeIdeal_factor_subtype
    (L : Type) [Field L] [NumberField L] {s : ℂ} (hs : 1 < s.re)
    (p : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} → Prop) :
    Multipliable fun 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} ↦
      (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ := by
  have hsum : Summable ((fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
      ‖(1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1‖) ∘ (↑) :
      {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} → ℝ) :=
    (summable_norm_primeIdeal_factor_sub_one L hs).subtype p
  simpa using multipliable_one_add_of_summable
    (f := fun 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // p 𝔓} ↦
      (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ - 1) hsum

private theorem multipliable_artinLocalFactor
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {s : ℂ} (hs : 1 < s.re) :
    Multipliable fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ := by
  have hsum : Summable fun 𝔞 : NonzeroIdeal K ↦ ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)‖ :=
    (hasSum_nonzeroIdeal_absNorm_cpow K hs).summable.norm
  have hsumP : Summable fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ :=
    hsum.comp_injective (i := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (⟨𝔭.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩ : NonzeroIdeal K))
      (fun _ _ h ↦ Subtype.ext (by simpa using h))
  have hsummable : Summable fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ‖(1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun 𝔭 ↦ ?_) (hsumP.mul_left 2)
    set y : ℂ := (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s) with hy
    have hynorm : ‖y‖ ≤ 1 / 2 := by
      rw [hy, norm_mul, norm_galoisCharacter_out, one_mul]
      exact norm_absNorm_cpow_neg_le_half (R := 𝓞 K) hs
        ⟨𝔭.1, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩
    calc ‖(1 - y)⁻¹ - 1‖ ≤ 2 * ‖y‖ := norm_one_sub_inv_sub_one_le hynorm
      _ = 2 * ‖(Ideal.absNorm 𝔭.1 : ℂ) ^ (-s)‖ := by
          rw [hy, norm_mul, norm_galoisCharacter_out, one_mul]
  simpa using multipliable_one_add_of_summable
    (f := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-s))⁻¹ - 1) hsummable

private def underUP
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))}) :
    {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} :=
  ⟨𝔓.1.under (𝓞 K), by have := 𝔓.2.1; exact inferInstance, 𝔓.2.2.2⟩

@[simp] private theorem underUP_val
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))}) :
    (underUP K L 𝔓).1 = 𝔓.1.under (𝓞 K) := rfl

private def fiberUnderEquiv
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (c : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}) :
    {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ UnramifiedIn K L (𝔓.under (𝓞 K))} //
        underUP K L 𝔓 = c} ≃
      {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, ⟨by
    have h := congrArg Subtype.val 𝔓.2; rw [underUP_val] at h; rw [← h]⟩, 𝔓.1.2.2.1⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.2, by
      have := 𝔔.2.1; have := 𝔔.2.2.1; rw [← 𝔔.2.2.1.over]; exact c.2.2⟩, by
    have := 𝔔.2.1; have := 𝔔.2.2.1
    exact Subtype.ext (by rw [underUP_val]; exact 𝔔.2.2.1.over.symm)⟩
  left_inv 𝔓 := by ext; rfl
  right_inv 𝔔 := by ext; rfl

private def unramifiedFlattenEquiv
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // UnramifiedIn K L (𝔓.1.under (𝓞 K))} ≃
      {𝔔 : Ideal (𝓞 L) // 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧ UnramifiedIn K L (𝔔.under (𝓞 K))} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, 𝔓.1.2.2, 𝔓.2⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.1⟩, 𝔔.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def ramifiedFlattenEquiv
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} // ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))} ≃
      {𝔔 : Ideal (𝓞 L) // 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔔.under (𝓞 K))} where
  toFun 𝔓 := ⟨𝔓.1.1, 𝔓.1.2.1, 𝔓.1.2.2, 𝔓.2⟩
  invFun 𝔔 := ⟨⟨𝔔.1, 𝔔.2.1, 𝔔.2.2.1⟩, 𝔔.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem tprod_unramified_eq_prod_artinDirichletSeries
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))},
        (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹)
      = ∏' χ : galoisCharacter K L, artinDirichletSeries K L χ s := by
  classical
  set F : Ideal (𝓞 L) → ℂ := fun 𝔭 ↦ (1 - (Ideal.absNorm 𝔭 : ℂ) ^ (-s))⁻¹ with hF
  set G : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} → ℂ :=
    fun c ↦ ∏' χ : galoisCharacter K L,
      (1 - (χ (frobeniusClass K L c.1).out : ℂ) * (Ideal.absNorm c.1 : ℂ) ^ (-s))⁻¹ with hG

  have hmulU : Multipliable fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      UnramifiedIn K L (𝔓.under (𝓞 K))} ↦ F 𝔓.1 := by
    have hsumU : Summable ((fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} ↦
        ‖(1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ - 1‖) ∘ (↑) :
        {x : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          UnramifiedIn K L (x.1.under (𝓞 K))} → ℝ) :=
      (summable_norm_primeIdeal_factor_sub_one L hs).subtype
        (fun 𝔓 ↦ UnramifiedIn K L (𝔓.1.under (𝓞 K)))
    have hmul1 : Multipliable fun 𝔓 : {x : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        UnramifiedIn K L (x.1.under (𝓞 K))} ↦ F 𝔓.1.1 := by
      simpa [hF] using multipliable_one_add_of_summable
        (f := fun 𝔓 : {x : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
            UnramifiedIn K L (x.1.under (𝓞 K))} ↦
          (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ - 1) hsumU
    exact (Equiv.multipliable_iff (unramifiedFlattenEquiv K L).symm).mpr hmul1
  have hfibHasProd : ∀ c : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      HasProd (fun 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c} ↦ F 𝔓.1.1) (G c) := by
    intro c
    have : c.1.IsPrime := c.2.1
    have : c.1.IsMaximal := c.2.1.isMaximal (UnramifiedIn.ne_bot K L c.2.2)
    have : Finite (c.1.primesOver (𝓞 L)) :=
      (IsDedekindDomain.primesOver_finite c.1 (𝓞 L)).to_subtype
    have : Finite {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} :=
      Finite.of_injective
        (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} ↦
          (⟨𝔓.1, 𝔓.2.1, 𝔓.2.2.1⟩ : c.1.primesOver (𝓞 L)))
        (fun _ _ hab ↦ Subtype.ext (congrArg (fun P : c.1.primesOver (𝓞 L) => P.val) hab))
    have : Finite {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
        UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c} :=
      Finite.of_equiv _ (fiberUnderEquiv K L c).symm
    have hval : (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          UnramifiedIn K L (𝔓.under (𝓞 K))} // underUP K L 𝔓 = c}, F 𝔓.1.1) = G c := by
      simp only [hG]
      rw [← dedekindZeta_local_factor_eq_product_artin_local K L c.1 c.2.2 s hs,
        ← (fiberUnderEquiv K L c).tprod_eq
          (fun 𝔔 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓.LiesOver c.1 ∧ 𝔓 ≠ ⊥} ↦ F 𝔔.1)]
      rfl
    rw [← hval]
    exact (Multipliable.of_finite).hasProd
  have hsig : HasProd G (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      UnramifiedIn K L (𝔓.under (𝓞 K))}, F 𝔓.1) :=
    ((Equiv.sigmaFiberEquiv (underUP K L)).hasProd_iff.mpr hmulU.hasProd).sigma hfibHasProd
  rw [← hsig.tprod_eq]
  simp only [hG]
  simp_rw [tprod_fintype]
  rw [Multipliable.tprod_finsetProd (s := (Finset.univ : Finset (galoisCharacter K L)))
    (f := fun χ : galoisCharacter K L ↦
      fun c : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
        (1 - (χ (frobeniusClass K L c.1).out : ℂ) * (Ideal.absNorm c.1 : ℂ) ^ (-s))⁻¹)
    (fun χ _ ↦ multipliable_artinLocalFactor K L χ hs)]
  refine Finset.prod_congr rfl fun χ _ ↦ ?_
  rw [artinDirichletSeries, ← exists_artinLSeries_eulerProduct_abelian K L χ s hs]

private theorem dedekindZeta_eq_unramifiedNested_mul_ramifiedNested
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹) *
        ∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
          ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹ := by

  let f : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} → ℂ :=
    fun 𝔓 ↦ (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹
  let S : Set {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} :=
    {𝔓 | UnramifiedIn K L (𝔓.1.under (𝓞 K))}
  have hSU := (multipliable_primeIdeal_factor_subtype L hs
    (fun 𝔓 ↦ UnramifiedIn K L (𝔓.1.under (𝓞 K)))).hasProd
  have hSUc := (multipliable_primeIdeal_factor_subtype L hs
    (fun 𝔓 ↦ ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K)))).hasProd
  exact ((hSU.mul_compl (f := f) (s := S) hSUc).unique
    (hasProd_primeIdeal_factor L hs)).symm

private theorem tprod_unramifiedNested_eq_prod_artin
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹)
      = ∏' χ : galoisCharacter K L, artinDirichletSeries K L χ s := by
  rw [← tprod_unramified_eq_prod_artinDirichletSeries K L hs]
  exact Equiv.tprod_eq (unramifiedFlattenEquiv K L)
    (fun 𝔔 ↦ (1 - (Ideal.absNorm 𝔔.1 : ℂ) ^ (-s))⁻¹)

private theorem tprod_ramifiedNested_eq_ramified
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    {s : ℂ} :
    (∏' 𝔓 : {𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥} //
        ¬ UnramifiedIn K L (𝔓.1.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1.1 : ℂ) ^ (-s))⁻¹)
      = ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ :=
  Equiv.tprod_eq (ramifiedFlattenEquiv K L) fun 𝔔 ↦ (1 - (Ideal.absNorm 𝔔.1 : ℂ) ^ (-s))⁻¹

theorem dedekindZeta_eq_prod_artinDirichletSeries
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {s : ℂ} (hs : 1 < s.re) :
    NumberField.dedekindZeta L s =
      (∏' χ : galoisCharacter K L, artinDirichletSeries K L χ s) *
        ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))},
          (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-s))⁻¹ := by
  rw [dedekindZeta_eq_unramifiedNested_mul_ramifiedNested K L hs,
    tprod_unramifiedNested_eq_prod_artin K L hs, tprod_ramifiedNested_eq_ramified K L]

private instance finite_ramifiedAbove
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Finite {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} := by
  classical
  have : Finite {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭} :=
    (finite_ramifiedIn K L).to_subtype
  have : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭},
      Finite (𝔭.1.primesOver (𝓞 L)) := fun 𝔭 ↦ by
    have : 𝔭.1.IsPrime := 𝔭.2.1
    have : 𝔭.1.IsMaximal := 𝔭.2.1.isMaximal 𝔭.2.2.1
    exact (IsDedekindDomain.primesOver_finite 𝔭.1 (𝓞 L)).to_subtype
  refine Finite.of_injective
    (fun 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} ↦
      (show Σ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭},
          𝔭.1.primesOver (𝓞 L) by
        haveI := 𝔓.2.1
        exact ⟨⟨𝔓.1.under (𝓞 K), inferInstance, Ideal.under_ne_bot (A := 𝓞 K) 𝔓.2.2.1, 𝔓.2.2.2⟩,
          ⟨𝔓.1, 𝔓.2.1, Ideal.over_under (A := 𝓞 K) (P := 𝔓.1)⟩⟩))
    (fun a b hab ↦ Subtype.ext (by simpa using congrArg (fun x ↦ (x.2 : Ideal (𝓞 L))) hab))

private theorem dedekindZeta_eq_ofReal_re
    (L : Type) [Field L] [NumberField L] {s : ℝ} (hs : 1 < s) :
    NumberField.dedekindZeta L (s : ℂ) = ((NumberField.dedekindZeta L (s : ℂ)).re : ℂ) := by
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  set g : ℕ → ℝ := fun n ↦ (idealNormMultiplicity L n : ℝ) * (n : ℝ) ^ (-s) with hg
  have key : ∀ n : ℕ,
      (idealNormMultiplicity L n : ℂ) * (n : ℂ) ^ (-(s : ℂ)) = ((g n : ℝ) : ℂ) := by
    intro n
    have hcast : ((n : ℝ) ^ (-s) : ℝ) = ((n : ℂ) ^ (-(s : ℂ))) := by
      rw [Complex.ofReal_cpow (Nat.cast_nonneg n) (-s)]; norm_cast
    rw [hg]; push_cast [hcast]; ring
  have hval : NumberField.dedekindZeta L (s : ℂ) = ((∑' n, g n : ℝ) : ℂ) := by
    rw [dedekindZeta_eq_tsum_idealNormMultiplicity L hs', Complex.ofReal_tsum]
    exact tsum_congr key
  rw [hval, Complex.ofReal_re]

open Filter Topology Set in

private theorem log_norm_ramified_factor_bounded
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb : IsMulCommutative Gal(L/K)] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      |Real.log ‖∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹‖| ≤
        C := by
  classical
  have : Fintype {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))} := Fintype.ofFinite _
  set R : ℝ → ℂ := fun s ↦ ∏ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹ with hR
  have hbase : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (Ideal.absNorm 𝔓.1 : ℂ) ≠ 0 := fun 𝔓 ↦ by
    have hne0 : Ideal.absNorm 𝔓.1 ≠ 0 := fun h ↦ 𝔓.2.2.1 (Ideal.absNorm_eq_zero_iff.mp h)
    exact_mod_cast hne0
  have hden1 : ∀ 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(1 : ℂ))) ≠ 0 :=
    fun 𝔓 ↦ by
    have h2 : 2 ≤ Ideal.absNorm 𝔓.1 := two_le_absNorm 𝔓.2.1 𝔓.2.2.1
    have hlt : ‖(Ideal.absNorm 𝔓.1 : ℂ) ^ (-(1 : ℂ))‖ < 1 := by
      rw [Complex.cpow_neg_one, norm_inv, Complex.norm_natCast]
      exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (by lia : 1 < Ideal.absNorm 𝔓.1))
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hcont : ContinuousAt R 1 := by
    rw [ContinuousAt, hR]
    refine tendsto_finsetProd _ fun 𝔓 _ ↦ ?_
    have hcpow : ContinuousAt (fun s : ℝ ↦ (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ))) 1 :=
      (continuousAt_const_cpow (hbase 𝔓)).comp Complex.continuous_ofReal.continuousAt.neg
    exact (continuousAt_const.sub hcpow).inv₀ (by simpa using hden1 𝔓)
  have hR1_ne : R 1 ≠ 0 :=
    hR ▸ Finset.prod_ne_zero_iff.mpr fun 𝔓 _ ↦ inv_ne_zero (by simpa using hden1 𝔓)
  have hlogcont : ContinuousAt (fun s : ℝ ↦ Real.log ‖R s‖) 1 :=
    hcont.norm.log (norm_ne_zero_iff.mpr hR1_ne)
  refine ⟨|Real.log ‖R 1‖| + 1, ?_⟩
  have hev : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ),
      |Real.log ‖R s‖ - Real.log ‖R 1‖| ≤ 1 := by
    filter_upwards [hlogcont (Metric.closedBall_mem_nhds (Real.log ‖R 1‖) one_pos)] with s hs
    simpa only [Set.mem_preimage, Metric.mem_closedBall, Real.dist_eq] using hs
  filter_upwards [nhdsWithin_le_nhds hev] with s hs
  rw [show (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹) = R s
    by rw [hR]; exact tprod_fintype _]
  have htri : |Real.log ‖R s‖| ≤ |Real.log ‖R s‖ - Real.log ‖R 1‖| + |Real.log ‖R 1‖| := by
    simpa using abs_add_le (Real.log ‖R s‖ - Real.log ‖R 1‖) (Real.log ‖R 1‖)
  linarith

open Filter Topology Set in

private theorem log_dedekindZeta_re_sub_sum_log_norm_artinDirichlet_bounded
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      |Real.log (NumberField.dedekindZeta L (s : ℂ)).re -
        ∑ χ : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖| ≤ C := by
  obtain ⟨C, hC⟩ := log_norm_ramified_factor_bounded K L
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hCs hs1
  simp only [mem_Ioi] at hs1
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs1
  have hpos : 0 < (NumberField.dedekindZeta L (s : ℂ)).re :=
    dedekindZeta_re_pos_of_one_lt L s hs1
  have hfact : NumberField.dedekindZeta L (s : ℂ) =
      (∏ χ : galoisCharacter K L, artinDirichletSeries K L χ (s : ℂ)) *
        ∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
            ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹ := by
    rw [dedekindZeta_eq_prod_artinDirichletSeries K L hs', tprod_fintype]
  have hnorm : ‖NumberField.dedekindZeta L (s : ℂ)‖ = (NumberField.dedekindZeta L (s : ℂ)).re := by
    rw [dedekindZeta_eq_ofReal_re L hs1, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Complex.ofReal_re]
  have hprodχ_ne : (∏ χ : galoisCharacter K L, artinDirichletSeries K L χ (s : ℂ)) ≠ 0 := fun h0 ↦
    hpos.ne' (by rw [hfact, h0, zero_mul, Complex.zero_re])
  have hR_ne : (∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
      ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹) ≠ 0 :=
    fun h0 ↦ hpos.ne' (by rw [hfact, h0, mul_zero, Complex.zero_re])
  have hχ_ne : ∀ χ ∈ (Finset.univ : Finset (galoisCharacter K L)),
      ‖artinDirichletSeries K L χ (s : ℂ)‖ ≠ 0 := fun χ _ ↦
    norm_ne_zero_iff.mpr fun hχ0 ↦ hprodχ_ne (Finset.prod_eq_zero (Finset.mem_univ χ) hχ0)
  have hsplit : Real.log (NumberField.dedekindZeta L (s : ℂ)).re =
      (∑ χ : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖) +
        Real.log ‖∏' 𝔓 : {𝔓 : Ideal (𝓞 L) // 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          ¬ UnramifiedIn K L (𝔓.under (𝓞 K))}, (1 - (Ideal.absNorm 𝔓.1 : ℂ) ^ (-(s : ℂ)))⁻¹‖ := by
    rw [← hnorm, hfact, norm_mul,
      Real.log_mul (norm_ne_zero_iff.mpr hprodχ_ne) (norm_ne_zero_iff.mpr hR_ne),
      norm_prod, Real.log_prod hχ_ne]
  rw [hsplit]
  simpa using hCs

private theorem analyticAt_one_of_analyticOn_finrankDomain (K : Type) [Field K] [NumberField K]
    {Lf : ℂ → ℂ} (hLf : AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re}) :
    AnalyticAt ℂ Lf 1 := by
  have hmem : (1 : ℂ) ∈ {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} := by
    have hdpos : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := by
      have : 0 < Module.finrank ℚ K := Module.finrank_pos
      positivity
    simp only [Set.mem_ofPred_eq, Complex.one_re]; linarith
  exact hLf.analyticAt ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hmem)

open Filter Topology Set in

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem artinDirichletSeries_norm_le_of_ne_one
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ' : galoisCharacter K L) (hχ' : χ' ≠ 1) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ‖artinDirichletSeries K L χ' (s : ℂ)‖ ≤ C := by
  obtain ⟨Lf', hLf'_an, hLf'_eq⟩ := artinLSeries_analytic_extension K L m hm χ' hχ'
  have hcont : ContinuousAt Lf' 1 :=
    (analyticAt_one_of_analyticOn_finrankDomain K hLf'_an).continuousAt
  have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hbdd : ∀ᶠ z in 𝓝 (1 : ℂ), ‖Lf' z‖ ≤ ‖Lf' 1‖ + 1 := by
    filter_upwards [hcont.norm.eventually (Metric.ball_mem_nhds ‖Lf' 1‖ one_pos)] with z hz
    rw [Real.dist_eq] at hz
    linarith [(abs_lt.mp hz).2]
  refine ⟨‖Lf' 1‖ + 1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hmap.eventually hbdd] with s hs1 hbdd_s
  simp only [mem_Ioi] at hs1
  have heq : artinDirichletSeries K L χ' (s : ℂ) = Lf' (s : ℂ) := by
    rw [artinDirichletSeries, ← hLf'_eq (s : ℂ) (by simpa using hs1)]
  rwa [heq]

open Filter Topology Set in

private theorem log_norm_artinDirichletSeries_one_le
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [_hAb : IsMulCommutative Gal(L/K)] :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L 1 (s : ℂ)‖ ≤ Real.log (1 / (s - 1)) + C := by
  obtain ⟨C, hC⟩ := logDedekindZeta_sub_log_inv_sub_one_bounded K
  refine ⟨C, ?_⟩
  filter_upwards [hC, self_mem_nhdsWithin] with s hCs hs1
  simp only [mem_Ioi] at hs1
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs1
  have hζ := hasSum_nonzeroIdeal_absNorm_cpow K hs'
  have hnorm_eq : ∀ 𝔞 : NonzeroIdeal K,
      ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ = ((Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))).re := by
    intro 𝔞
    have hpos : 0 < Ideal.absNorm 𝔞.1 :=
      Nat.pos_of_ne_zero fun h ↦ 𝔞.2 (Ideal.absNorm_eq_zero_iff.mp h)
    have hcast : (Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ)) =
        (((Ideal.absNorm 𝔞.1 : ℝ) ^ (-s) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]; norm_cast
    rw [hcast, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
  have hsum_norm : Summable fun 𝔞 : NonzeroIdeal K ↦ ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ :=
    hζ.summable.norm
  have hsum_norm_eq : (∑' 𝔞 : NonzeroIdeal K, ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖)
      = (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [tsum_congr hnorm_eq, ← Complex.re_tsum hζ.summable, hζ.tsum_eq]
  have hterm : ∀ 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
      ‖galoisCharacterOnIdeal K L 1 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ ≤
        ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ := by
    intro 𝔞
    rw [norm_mul]
    calc ‖galoisCharacterOnIdeal K L 1 𝔞.1‖ * ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖
        ≤ 1 * ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ := by
          gcongr; exact norm_galoisCharacterOnIdeal_le_one K L 1 𝔞.1
      _ = ‖(Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ := one_mul _
  have hsum_term : Summable fun 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥} ↦
      ‖galoisCharacterOnIdeal K L 1 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-(s : ℂ))‖ :=
    hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have hL1_le : ‖artinDirichletSeries K L 1 (s : ℂ)‖ ≤ (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [artinDirichletSeries]
    refine (norm_tsum_le_tsum_norm hsum_term).trans ?_
    rw [← hsum_norm_eq]
    exact Summable.tsum_le_tsum hterm hsum_term hsum_norm
  have hζ_ge1 : (1 : ℝ) ≤ (NumberField.dedekindZeta K (s : ℂ)).re := by
    rw [← hsum_norm_eq]
    refine le_trans ?_ (hsum_norm.le_tsum (⟨⊤, by simp⟩ : NonzeroIdeal K) fun 𝔞 _ ↦ norm_nonneg _)
    rw [Ideal.absNorm_top, Nat.cast_one, Complex.one_cpow, norm_one]
  have hlog_le : Real.log ‖artinDirichletSeries K L 1 (s : ℂ)‖ ≤
      Real.log (NumberField.dedekindZeta K (s : ℂ)).re := by
    rcases eq_or_lt_of_le (norm_nonneg (artinDirichletSeries K L 1 (s : ℂ))) with h0 | h0
    · rw [← h0, Real.log_zero]
      exact Real.log_nonneg hζ_ge1
    · exact Real.log_le_log h0 hL1_le
  exact hlog_le.trans (by linarith [abs_le.mp hCs])

open Classical in
private theorem sum_ite_pole_zero_cancel
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] {χ : galoisCharacter K L} (hχ : χ ≠ 1) (a : ℝ) :
    ∑ χ' : galoisCharacter K L, (if χ' = 1 then a else if χ' = χ then -a else 0) = 0 := by
  have hsplit : ∀ χ' : galoisCharacter K L,
      (if χ' = 1 then a else if χ' = χ then -a else 0) =
        (if χ' = 1 then a else 0) + (if χ' = χ then -a else 0) := fun χ' ↦ by
    by_cases h1 : χ' = 1
    · rw [if_pos h1, if_pos h1, if_neg (h1 ▸ Ne.symm hχ), add_zero]
    · rw [if_neg h1, if_neg h1]; by_cases hc : χ' = χ <;> simp [hc]
  rw [Finset.sum_congr rfl fun χ' _ ↦ hsplit χ', Finset.sum_add_distrib,
    Finset.sum_ite_eq' Finset.univ (1 : galoisCharacter K L), Finset.sum_ite_eq' Finset.univ χ]
  simp

open Classical Filter Topology Set in

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem log_norm_artinDirichletSeries_le_pole_zero_ite
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) {χ : galoisCharacter K L} {Cχ : ℝ}
    (hCχ : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖ ≤ -Real.log (1 / (s - 1)) + Cχ)
    (χ' : galoisCharacter K L) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖ ≤
        (if χ' = 1 then Real.log (1 / (s - 1)) else
          if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C := by
  by_cases h1 : χ' = 1
  · subst h1
    obtain ⟨C1, hC1⟩ := log_norm_artinDirichletSeries_one_le K L
    exact ⟨C1, by filter_upwards [hC1] with s hs; rwa [if_pos rfl]⟩
  · by_cases hc : χ' = χ
    · subst hc
      exact ⟨Cχ, by filter_upwards [hCχ] with s hs; rwa [if_neg h1, if_pos rfl]⟩
    · obtain ⟨C, hC⟩ := artinDirichletSeries_norm_le_of_ne_one K L m hm χ' h1
      refine ⟨Real.log (max C 1), ?_⟩
      filter_upwards [hC] with s hs
      simp only [if_neg h1, if_neg hc, zero_add]
      have hmax1 : (1 : ℝ) ≤ max C 1 := le_max_right _ _
      rcases le_total ‖artinDirichletSeries K L χ' (s : ℂ)‖ 0 with h0 | h0
      · have hz : ‖artinDirichletSeries K L χ' (s : ℂ)‖ = 0 := le_antisymm h0 (norm_nonneg _)
        rw [hz, Real.log_zero]
        exact Real.log_nonneg hmax1
      · rcases eq_or_lt_of_le h0 with h0' | h0'
        · rw [← h0', Real.log_zero]; exact Real.log_nonneg hmax1
        · exact Real.log_le_log h0' (le_trans hs (le_max_left _ _))

private theorem artinDirichletSeries_ne_zero_of_one_lt
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (χ : galoisCharacter K L) {s : ℝ}
    (hs : 1 < s) : artinDirichletSeries K L χ (s : ℂ) ≠ 0 := fun hzero ↦ by
  have hpos : 0 < (NumberField.dedekindZeta L (s : ℂ)).re := dedekindZeta_re_pos_of_one_lt L s hs
  have hs' : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  rw [show NumberField.dedekindZeta L (s : ℂ) = 0 by
    rw [dedekindZeta_eq_prod_artinDirichletSeries K L hs', tprod_fintype,
      Finset.prod_eq_zero (Finset.mem_univ χ) hzero, zero_mul], Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

open Classical Filter Topology Set in

private theorem false_of_eventually_log_norm_le_pole_zero_ite
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] {χ : galoisCharacter K L} (hχ : χ ≠ 1)
    {C : galoisCharacter K L → ℝ} (hC : ∀ χ' : galoisCharacter K L, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖ ≤
        (if χ' = 1 then Real.log (1 / (s - 1)) else
          if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C χ') : False := by
  obtain ⟨CR, hCR⟩ := log_dedekindZeta_re_sub_sum_log_norm_artinDirichlet_bounded K L
  have hbound : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log (NumberField.dedekindZeta L (s : ℂ)).re ≤ (∑ χ', C χ') + CR := by
    filter_upwards [Filter.eventually_all.2 hC, hCR] with s hs_all hCRs
    have hsumle : ∑ χ' : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖
        ≤ ∑ χ', C χ' := by
      calc ∑ χ' : galoisCharacter K L, Real.log ‖artinDirichletSeries K L χ' (s : ℂ)‖
          ≤ ∑ χ' : galoisCharacter K L,
              ((if χ' = 1 then Real.log (1 / (s - 1)) else
                if χ' = χ then -Real.log (1 / (s - 1)) else 0) + C χ') :=
            Finset.sum_le_sum fun χ' _ ↦ hs_all χ'
        _ = ∑ χ' : galoisCharacter K L, C χ' := by
            rw [Finset.sum_add_distrib, sum_ite_pole_zero_cancel K L hχ (Real.log (1 / (s - 1))),
              zero_add]
    have := abs_le.mp hCRs
    linarith [this.1, this.2]
  obtain ⟨s, hge, hle⟩ :=
    (((logDedekindZeta_re_tendsto_atTop L).eventually_ge_atTop ((∑ χ', C χ') + CR + 1)).and
      hbound).exists
  linarith

open Filter Topology Set in

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem artinLSeries_one_ne_zero
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [FiniteDimensional K L] [hAb : IsMulCommutative Gal(L/K)] (m : ℕ) [NeZero m]
    [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (_hχ : χ ≠ 1) :
    ∀ Lf : ℂ → ℂ,
      AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} →
      (∀ s : ℂ, 1 < s.re →
        Lf s = ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
          galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s)) →
      Lf 1 ≠ 0 := by
  classical
  intro Lf hLf_an hLf_eq hLf0
  have hLf_eq' : ∀ s : ℂ, 1 < s.re → Lf s = artinDirichletSeries K L χ s :=
    fun s hs ↦ by rw [hLf_eq s hs, artinDirichletSeries]
  have hLf_at : AnalyticAt ℂ Lf 1 := analyticAt_one_of_analyticOn_finrankDomain K hLf_an
  have hmap : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
    (Complex.continuous_ofReal.tendsto 1).comp nhdsWithin_le_nhds
  have hLf_ne : ¬ ∀ᶠ z in 𝓝 (1 : ℂ), Lf z = 0 := by
    intro hloc
    obtain ⟨s, hs0, hs1⟩ : ∃ s : ℝ, Lf (s : ℂ) = 0 ∧ 1 < s :=
      ((hmap.eventually hloc).and self_mem_nhdsWithin).exists
    exact artinDirichletSeries_ne_zero_of_one_lt K L χ hs1
      (by rw [← hLf_eq' _ (by simpa using hs1), hs0])
  obtain ⟨Cχ, hCχ⟩ := analytic_log_norm_le_of_apply_eq_zero hLf_at hLf0 hLf_ne
  have hCχ' : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      Real.log ‖artinDirichletSeries K L χ (s : ℂ)‖ ≤ -Real.log (1 / (s - 1)) + Cχ := by
    filter_upwards [hCχ, self_mem_nhdsWithin] with s hs hs1
    simp only [mem_Ioi] at hs1
    rwa [← hLf_eq' (s : ℂ) (by simpa using hs1)]
  choose C hC using log_norm_artinDirichletSeries_le_pole_zero_ite K L m hm hCχ'
  exact false_of_eventually_log_norm_le_pole_zero_ite K L _hχ hC

end Chebotarev

end

-- Cyclotomic.lean
noncomputable section

open NumberField Filter Topology

namespace Chebotarev



variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

omit [NumberField K] [NumberField L] in
private theorem unramifiedPrime_toPrimeNeBot_injective :
    Function.Injective (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩ :
        {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})) :=
  fun _ _ hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)

omit [NumberField K] [NumberField L] in
private theorem unramifiedPrime_toPrimeNeBot_surjective :
    Function.Surjective (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩ :
        {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥})) :=
  fun 𝔮 ↦ ⟨⟨𝔮.1, 𝔮.2.1.1, 𝔮.2.1.2⟩, Subtype.ext rfl⟩

theorem log_artinLSeries_asymp_character_sum
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] (χ : galoisCharacter K L) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖(∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobeniusClass K L 𝔭.1).out : ℂ) *
            (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))‖
        ≤ C * Real.log (1 / (s - 1)) + C := by
  have hnorm1 : ∀ c : ConjClasses Gal(L/K), ‖(χ c.out : ℂ)‖ = 1 := fun c ↦ by
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite c.out)
    refine Complex.norm_eq_one_of_pow_eq_one (n := n) ?_ (by lia)
    simpa using congrArg (Units.val) (show (χ c.out) ^ n = 1 by rw [← map_pow, hpow, map_one])
  obtain ⟨C, hC⟩ := primeIdealZetaSum_le_log_plus_bounded K
  refine ⟨max C 1, ?_⟩
  have hlogpos : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), 0 ≤ Real.log (1 / (s - 1)) := by
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), s < 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h2] with s hs1 hs2
    simp only [Set.mem_Ioi] at hs1
    have hpos : (0 : ℝ) < s - 1 := sub_pos.mpr hs1
    exact Real.log_nonneg ((one_le_div₀ hpos).2 (by linarith))
  filter_upwards [hC, hlogpos, self_mem_nhdsWithin] with s hCs hlog hs1
  simp only [Set.mem_Ioi] at hs1
  have hnormterm : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      ‖(χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ =
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ by
    have hpos : 0 < Ideal.absNorm 𝔭.1 := by
      have hne : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦
        UnramifiedIn.ne_bot K L 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
      lia
    rw [norm_mul, hnorm1, one_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re,
      Complex.ofReal_re]
  set U : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  have hs0 : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    ((summable_prime_absNorm_rpow U hs1).comp_injective
      (unramifiedPrime_toPrimeNeBot_injective K L)).congr fun 𝔭 ↦ rfl
  have hUtsum : primeIdealZetaSum U s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := by
    rw [primeIdealZetaSum_def]
    refine ((unramifiedPrime_toPrimeNeBot_injective K L).tsum_eq
      (f := fun 𝔮 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ U ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (Ideal.absNorm 𝔮.1 : ℝ) ^ (-s)) ?_).symm
    rw [(unramifiedPrime_toPrimeNeBot_surjective K L).range_eq]
    exact Set.subset_univ _
  have hsumnorm : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ‖(χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖) :=
    hs0.congr fun 𝔭 ↦ (hnormterm 𝔭).symm
  have hle : (∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) ≤ primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s := by
    rw [← hUtsum]
    exact primeIdealZetaSum_le_of_subset (Set.subset_univ U) hs1
  calc ‖(∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))‖
      ≤ ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          ‖(χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ :=
        norm_tsum_le_tsum_norm hsumnorm
    _ = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := tsum_congr hnormterm
    _ ≤ primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s := hle
    _ ≤ Real.log (1 / (s - 1)) + C := hCs
    _ ≤ max C 1 * Real.log (1 / (s - 1)) + max C 1 := by
        nlinarith [hlog, le_max_left C 1, le_max_right C 1]

open scoped Classical in

private theorem sum_galoisCharacter_eq_card_or_zero
    (G : Type*) [Group G] [IsMulCommutative G] [Finite G] [Fintype (G →* ℂˣ)] (g : G) :
    (∑ χ : G →* ℂˣ, (χ g : ℂ)) = if g = 1 then (Nat.card G : ℂ) else 0 := by
  let : CommGroup G := { mul_comm := mul_comm' }
  have : NeZero (Monoid.exponent G) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  have : HasEnoughRootsOfUnity ℂ (Monoid.exponent G) := inferInstance
  split_ifs with hg
  · subst hg
    simpa only [map_one, Units.val_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Nat.card_eq_fintype_card]
      using congrArg Nat.cast (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ)
  · exact sum_char_apply_eq_zero_of_ne_one hg

open scoped Classical in
private theorem sum_galoisCharacter_mul_inv_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [IsMulCommutative Gal(L/K)] [Fintype (galoisCharacter K L)] (σ τ : Gal(L/K)) :
    (∑ χ : galoisCharacter K L, (χ σ : ℂ) * ((χ τ : ℂ))⁻¹)
      = if σ * τ⁻¹ = 1 then (Nat.card Gal(L/K) : ℂ) else 0 := by
  rw [← sum_galoisCharacter_eq_card_or_zero Gal(L/K) (σ * τ⁻¹)]
  exact Finset.sum_congr rfl fun χ _ ↦ by
    rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]

theorem character_orthogonality_cyclotomic_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr : UnramifiedIn K L 𝔭) (_h : frobeniusClass K L 𝔭 = ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹)
      = (Nat.card Gal(L/K) : ℂ) := by
  have : IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  set τ := (frobeniusClass K L 𝔭).out
  have hmk : ConjClasses.mk τ = frobeniusClass K L 𝔭 := Quotient.out_eq _
  have heq : σ * τ⁻¹ = 1 := by
    obtain ⟨c, hc⟩ : IsConj τ σ :=
      ConjClasses.mk_eq_mk_iff_isConj.mp (hmk.trans _h)
    rw [SemiconjBy, mul_comm' (c : Gal(L/K))] at hc
    rw [mul_right_cancel hc, mul_inv_cancel]
  rw [sum_galoisCharacter_mul_inv_eq K L σ τ, if_pos heq]

theorem character_orthogonality_cyclotomic_ne
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (_hunr : UnramifiedIn K L 𝔭) (_h : frobeniusClass K L 𝔭 ≠ ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹) = 0 := by
  have : IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  set τ := (frobeniusClass K L 𝔭).out
  have hmk : ConjClasses.mk τ = frobeniusClass K L 𝔭 := Quotient.out_eq _
  have hne : σ * τ⁻¹ ≠ 1 := fun hσ ↦
    _h <| hmk.symm.trans (congrArg ConjClasses.mk (mul_inv_eq_one.mp hσ)).symm
  rw [sum_galoisCharacter_mul_inv_eq K L σ τ, if_neg hne]

private theorem differentiableAt_logSum_of_two_le
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (s₀ : ℝ) (hs₀ : 1 < s₀)
    (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r : ℝ, 1 < r → Summable (fun i ↦ (N i : ℝ) ^ (-r))) :
    DifferentiableAt ℝ
      (fun s : ℝ ↦ ∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) s₀ := by
  set ε : ℝ := (s₀ - 1) / 2 with hε
  set t : Set ℝ := Set.Ioi (1 + ε) with ht
  have htopen : IsOpen t := isOpen_Ioi
  have htconn : IsPreconnected t := (convex_Ioi _).isPreconnected
  have hs₀t : s₀ ∈ t := by rw [ht]; simp only [Set.mem_Ioi]; rw [hε]; linarith
  set g : ι → ℝ → ℂ := fun i s ↦ -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) with hg
  set g' : ι → ℝ → ℂ := fun i s ↦
    -((-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)))) /
        (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) with hg'
  set u : ι → ℝ := fun i ↦ 2 * Real.log (N i) * (N i : ℝ) ^ (-(1 + ε)) with hu
  have hNRpos : ∀ i, (0 : ℝ) < N i := fun i ↦ by have := hN i; positivity
  have hN1 : ∀ i, (1 : ℝ) ≤ N i := fun i ↦ by have := hN i; exact_mod_cast Nat.one_le_of_lt this
  have hlog0 : ∀ i, 0 ≤ Real.log (N i) := fun i ↦ Real.log_nonneg (hN1 i)
  have hwn : ∀ i, ∀ s : ℝ, ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ = (N i : ℝ) ^ (-s) := fun i s ↦ by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hN2s : ∀ i, ∀ s : ℝ, 1 ≤ s → (2 : ℝ) ≤ (N i : ℝ) ^ s := fun i s hs ↦ by
    have h2N : (2 : ℝ) ≤ N i := by have := hN i; exact_mod_cast this
    exact h2N.trans (Real.self_le_rpow_of_one_le (by linarith) hs)
  have hwle : ∀ i, ∀ s ∈ t, ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ ≤ 1 / 2 := by
    intro i s hst
    simp only [ht, Set.mem_Ioi] at hst
    rw [hwn, Real.rpow_neg (hNRpos i).le,
      inv_le_comm₀ (Real.rpow_pos_of_pos (hNRpos i) _) (by norm_num)]
    linarith [hN2s i s (by linarith)]
  have hslit : ∀ i, ∀ s ∈ t, (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) ∈ Complex.slitPlane := by
    intro i s hst
    have hlt : ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ < 1 := lt_of_le_of_lt (hwle i s hst) (by norm_num)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c i * (N i : ℂ) ^ (-(s : ℂ)))) (by simpa using hlt)
  have husum : Summable u := by
    have hδpos : 0 < ε / 2 := by linarith
    have hr'1 : 1 < (1 + ε) - ε / 2 := by linarith
    refine Summable.of_nonneg_of_le ?_ ?_ ((hsummr ((1 + ε) - ε / 2) hr'1).mul_left (2 / (ε / 2)))
    · intro i; rw [hu]; have := hlog0 i; positivity
    · intro i
      rw [hu]
      set n : ℝ := (N i : ℝ)
      have hlog : Real.log n ≤ n ^ (ε / 2) / (ε / 2) := Real.log_le_rpow_div (hNRpos i).le hδpos
      calc 2 * Real.log n * n ^ (-(1 + ε)) ≤ 2 * (n ^ (ε / 2) / (ε / 2)) * n ^ (-(1 + ε)) := by
            gcongr
        _ = (2 / (ε / 2)) * n ^ (-((1 + ε) - ε / 2)) := by
              rw [show -((1 + ε) - ε / 2) = (ε / 2) + (-(1 + ε)) by ring, Real.rpow_add (hNRpos i)]
              field_simp
              ring
  have hderiv : ∀ i, ∀ s ∈ t, HasDerivAt (g i) (g' i s) s := by
    intro i s hst
    have hN0 : (N i : ℂ) ≠ 0 := by exact_mod_cast (by have := hN i; lia : N i ≠ 0)
    have hpow : HasDerivAt (fun z : ℂ ↦ (N i : ℂ) ^ (-z))
        ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)) (s : ℂ) := by
      have houter : HasDerivAt (fun z : ℂ ↦ (N i : ℂ) ^ z)
          ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ)) (-(s : ℂ)) :=
        (Complex.hasStrictDerivAt_const_cpow (Or.inl hN0)).hasDerivAt
      exact houter.comp (s : ℂ) (hasDerivAt_neg' (s : ℂ))
    have hin : HasDerivAt (fun z : ℂ ↦ 1 - c i * (N i : ℂ) ^ (-z))
        (-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)))) (s : ℂ) := by
      simpa using (hpow.const_mul (c i)).const_sub 1
    have hlog : HasDerivAt (fun z : ℂ ↦ Complex.log (1 - c i * (N i : ℂ) ^ (-z)))
        ((-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1)))) /
          (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) (s : ℂ) := hin.clog (by simpa using hslit i s hst)
    exact (hlog.neg).comp_ofReal
  have hbound : ∀ i, ∀ s ∈ t, ‖g' i s‖ ≤ u i := by
    intro i s hst
    simp only [ht, Set.mem_Ioi] at hst
    set w : ℂ := c i * (N i : ℂ) ^ (-(s : ℂ)) with hw
    have hwlei : ‖w‖ ≤ 1 / 2 := hwle i s (by simp [ht, hst])
    have hden : (1 : ℝ) / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w; rw [norm_one] at this; linarith
    have hdenpos : 0 < ‖1 - w‖ := by linarith
    have hnum : ‖(-(c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1))))‖
        = (N i : ℝ) ^ (-s) * Real.log (N i) := by
      rw [show c i * ((N i : ℂ) ^ (-(s : ℂ)) * Complex.log (N i : ℂ) * (-1))
          = -(c i * (N i : ℂ) ^ (-(s : ℂ))) * Complex.log (N i : ℂ) by ring]
      rw [norm_neg, norm_mul, norm_neg, ← hw, hwn,
        show Complex.log (N i : ℂ) = ((Real.log (N i) : ℝ) : ℂ) by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log (hNRpos i).le],
        Complex.norm_real, Real.norm_of_nonneg (hlog0 i)]
    rw [hg', norm_neg, norm_div, hnum, hu, div_le_iff₀ hdenpos]
    have hrns : 0 ≤ (N i : ℝ) ^ (-s) := Real.rpow_nonneg (hNRpos i).le _
    have hmono : (N i : ℝ) ^ (-s) ≤ (N i : ℝ) ^ (-(1 + ε)) := by
      apply Real.rpow_le_rpow_of_exponent_le (hN1 i); linarith
    have hrn1 : 0 ≤ (N i : ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (hNRpos i).le _
    nlinarith [hden, hlog0 i, hrns, hmono, mul_nonneg hrns (hlog0 i), mul_nonneg hrn1 (hlog0 i)]
  have hg0 : Summable fun i ↦ g i s₀ := by
    have hbase : Summable (fun i ↦ (N i : ℝ) ^ (-s₀)) := hsummr s₀ hs₀
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _) (fun i ↦ ?_) (hbase.mul_left 2)
    set w : ℂ := c i * (N i : ℂ) ^ (-(s₀ : ℂ)) with hw
    have hwlei : ‖w‖ ≤ 1 / 2 := hwle i s₀ hs₀t
    have hkey : ‖Complex.log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := by
      simpa [sub_eq_add_neg] using
        Complex.norm_log_one_add_half_le_self (z := -w) (by simpa using hwlei)
    rw [hg, norm_neg]
    calc ‖Complex.log (1 - w)‖ ≤ 3 / 2 * ‖w‖ := hkey
      _ ≤ 2 * ‖w‖ := by nlinarith [norm_nonneg w]
      _ = 2 * (N i : ℝ) ^ (-s₀) := by rw [hwn i s₀]
  exact (hasDerivAt_tsum_of_isPreconnected husum htopen htconn hderiv hbound hs₀t hg0
    hs₀t).differentiableAt

private theorem cexp_logSum_eq_tprod
    {ι : Type*} (w : ι → ℂ) (hsumw : Summable w) (hslit : ∀ i, (1 - w i) ∈ Complex.slitPlane) :
    Complex.exp (∑' i, -Complex.log (1 - w i)) = ∏' i, (1 - w i)⁻¹ := by
  set f : ι → ℂ := fun i ↦ (1 - w i)⁻¹ with hf
  have hfn : ∀ i, f i ≠ 0 := fun i ↦ inv_ne_zero (Complex.slitPlane_ne_zero (hslit i))
  have hlogf : ∀ i, Complex.log (f i) = -Complex.log (1 - w i) := fun i ↦ by
    rw [hf, Complex.log_inv _ (Complex.slitPlane_arg_ne_pi (hslit i))]
  have hsumlog : Summable (fun i ↦ Complex.log (f i)) :=
    (hsumw.clog_one_sub.neg).congr fun i ↦ (hlogf i).symm
  simp_rw [← hlogf]
  exact Complex.cexp_tsum_eq_tprod hfn hsumlog

private theorem hasDerivAt_logSum_eq_logDeriv
    (G : ℝ → ℂ) (G' : ℂ) (s₀ : ℝ) (hs₀ : 1 < s₀) (Lf : ℂ → ℂ) (hG : HasDerivAt G G' s₀)
    (hLfdiff : DifferentiableAt ℂ Lf (s₀ : ℂ))
    (heq : ∀ s : ℝ, 1 < s → Complex.exp (G s) = Lf (s : ℂ)) (hLf0 : Lf (s₀ : ℂ) ≠ 0) :
    G' = deriv Lf (s₀ : ℂ) / Lf (s₀ : ℂ) := by
  have hexpG : HasDerivAt (fun s : ℝ ↦ Complex.exp (G s)) (G' * Complex.exp (G s₀)) s₀ := by
    simpa [mul_comm] using hG.cexp
  have hLfreal : HasDerivAt (fun s : ℝ ↦ Lf (s : ℂ)) (deriv Lf (s₀ : ℂ)) s₀ :=
    (hLfdiff.hasDerivAt).comp_ofReal
  have hev : (fun s : ℝ ↦ Complex.exp (G s)) =ᶠ[𝓝 s₀] (fun s : ℝ ↦ Lf (s : ℂ)) := by
    filter_upwards [Ioi_mem_nhds hs₀] with s hs using heq s hs
  have hdereq : G' * Complex.exp (G s₀) = deriv Lf (s₀ : ℂ) :=
    hexpG.unique (hLfreal.congr_of_eventuallyEq hev)
  rw [heq s₀ hs₀] at hdereq
  field_simp at hdereq ⊢
  linear_combination hdereq

private theorem norm_bounded_nhdsGT_of_deriv_continuousOn
    (G : ℝ → ℂ) (F : ℝ → ℂ) (hGderiv : ∀ s : ℝ, 1 < s → HasDerivAt G (F s) s)
    (hFcont : ContinuousOn F (Set.Icc 1 2)) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ‖G s‖ ≤ C := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ s ∈ Set.Icc (1 : ℝ) 2, ‖F s‖ ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hFcont
  refine ⟨‖G 2‖ + M, ?_⟩
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), s < 2 := nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
  filter_upwards [self_mem_nhdsWithin, h2] with s hs1 hs2
  simp only [Set.mem_Ioi] at hs1
  have hsub : Set.Icc s 2 ⊆ Set.Icc (1 : ℝ) 2 := Set.Icc_subset_Icc hs1.le le_rfl
  have hdiff : ∀ x ∈ Set.Icc s 2, DifferentiableAt ℝ G x := fun x hx ↦
    (hGderiv x (lt_of_lt_of_le hs1 hx.1)).differentiableAt
  have hbnd : ∀ x ∈ Set.Icc s 2, ‖deriv G x‖ ≤ M := fun x hx ↦ by
    rw [(hGderiv x (lt_of_lt_of_le hs1 hx.1)).deriv]; exact hM x (hsub hx)
  have hmvt : ‖G s - G 2‖ ≤ M * ‖s - 2‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le hdiff hbnd (convex_Icc s 2)
      (Set.right_mem_Icc.mpr hs2.le) (Set.left_mem_Icc.mpr hs2.le)
  have hsm : ‖s - 2‖ ≤ 1 := by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith
  have hMnn : 0 ≤ M := le_trans (norm_nonneg _) (hM 1 (by norm_num))
  calc ‖G s‖ ≤ ‖G s - G 2‖ + ‖G 2‖ := norm_le_norm_sub_add _ _
    _ ≤ ‖G 2‖ + M := by nlinarith [hsm]

private noncomputable def twistedPrimeSum
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) (s : ℝ) : ℂ :=
  ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
    (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))

private theorem summable_twistedPrimeSum
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (χ : galoisCharacter K L) {s : ℝ} (hs : 1 < s) :
    Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))) := by
  have hs0 : Summable (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s)) :=
    ((summable_prime_absNorm_rpow _ hs).comp_injective
      (unramifiedPrime_toPrimeNeBot_injective K L)).congr fun 𝔭 ↦ rfl
  have hnorm1 : ∀ c : ConjClasses Gal(L/K), ‖(χ c.out : ℂ)‖ = 1 := fun c ↦
    (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite c.out)).norm_eq_one
  have hnormterm : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      ‖(χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ =
        (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) := fun 𝔭 ↦ by
    have hpos : 0 < Ideal.absNorm 𝔭.1 := by
      have hne : Ideal.absNorm 𝔭.1 ≠ 0 := fun h ↦
        UnramifiedIn.ne_bot K L 𝔭.2.2 (Ideal.absNorm_eq_zero_iff.mp h)
      lia
    rw [norm_mul, hnorm1, one_mul, Complex.norm_natCast_cpow_of_pos hpos, Complex.neg_re,
      Complex.ofReal_re]
  exact Summable.of_norm (hs0.congr fun 𝔭 ↦ (hnormterm 𝔭).symm)

private theorem two_le_absNorm_prime
    (K : Type) [Field K] [NumberField K] (𝔭 : Ideal (𝓞 K)) (hp : 𝔭.IsPrime) (hne : 𝔭 ≠ ⊥) :
    2 ≤ Ideal.absNorm 𝔭 := by
  have hne0 : Ideal.absNorm 𝔭 ≠ 0 := fun h ↦ hne (Ideal.absNorm_eq_zero_iff.mp h)
  have hne1 : Ideal.absNorm 𝔭 ≠ 1 := fun h ↦ hp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
  lia

private theorem norm_logSumTerm_sub_self_le_aux
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (s : ℝ) (hs : 1 < s)
    (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1) (i : ι) :
    ‖-Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) - c i * (N i : ℂ) ^ (-(s : ℂ))‖
      ≤ (N i : ℝ) ^ (-(2 : ℝ)) := by
  have hNRpos : (0 : ℝ) < N i := by have := hN i; positivity
  have hwn : ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ = (N i : ℝ) ^ (-s) := by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hslit : (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) ∈ Complex.slitPlane := by
    have h1N : (1 : ℝ) < N i := by have := hN i; exact_mod_cast (by lia : 1 < N i)
    have hlt : ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ < 1 := by
      rw [hwn]; exact Real.rpow_lt_one_of_one_lt_of_neg h1N (by linarith)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c i * (N i : ℂ) ^ (-(s : ℂ)))) (by simpa using hlt)
  set w : ℂ := c i * (N i : ℂ) ^ (-(s : ℂ)) with hw
  have h2N : (2 : ℝ) ≤ N i := by have := hN i; exact_mod_cast this
  have hwle : ‖w‖ ≤ 1 / 2 := by
    rw [hw, hwn]
    have hNs : (2 : ℝ) ≤ (N i : ℝ) ^ s :=
      le_trans h2N ((Real.rpow_one (N i : ℝ)).symm.trans_le
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hs.le))
    rw [Real.rpow_neg hNRpos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hNRpos _) (by norm_num)]
    linarith
  have hlt : ‖w‖ < 1 := by linarith
  have hkey := Complex.norm_log_one_sub_inv_sub_self_le hlt
  rw [Complex.log_inv _ (Complex.slitPlane_arg_ne_pi hslit)] at hkey
  have h1 : (1 - ‖w‖)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have hsq : ‖-Complex.log (1 - w) - w‖ ≤ ‖w‖ ^ 2 := by
    refine hkey.trans ?_; nlinarith [sq_nonneg ‖w‖, h1, norm_nonneg w]
  have hwsq : ‖w‖ ^ 2 = (N i : ℝ) ^ (-(2 * s)) := by
    rw [hw, hwn, ← Real.rpow_natCast ((N i : ℝ) ^ (-s)) 2, ← Real.rpow_mul hNRpos.le]
    ring_nf
  exact hsq.trans (hwsq.trans_le (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))

private theorem norm_logSum_bounded_nhdsGT_aux
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r : ℝ, 1 < r → Summable (fun i ↦ (N i : ℝ) ^ (-r)))
    (Lf : ℂ → ℂ) (D : Set ℂ) (hDopen : IsOpen D) (hmemD : ∀ s : ℝ, 1 ≤ s → (s : ℂ) ∈ D)
    (hLf_an : AnalyticOn ℂ Lf D) (hLf0 : Lf 1 ≠ 0)
    (hexpeq : ∀ s : ℝ, 1 < s →
      Complex.exp (∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) = Lf (s : ℂ)) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))‖ ≤ C := by
  set G : ℝ → ℂ := fun s ↦ ∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))) with hGdef
  have hLf_ne : ∀ s : ℝ, 1 ≤ s → Lf (s : ℂ) ≠ 0 := by
    intro s hs
    rcases eq_or_lt_of_le hs with hs1 | hs1
    · rw [← hs1]; simpa using hLf0
    · rw [← hexpeq s hs1]; exact Complex.exp_ne_zero _
  have hanNhd : AnalyticOnNhd ℂ Lf D := (hDopen.analyticOn_iff_analyticOnNhd).mp hLf_an
  have hLfdiff : ∀ s : ℝ, 1 ≤ s → DifferentiableAt ℂ Lf (s : ℂ) := fun s hs ↦
    (hanNhd (s : ℂ) (hmemD s hs)).differentiableAt
  set F : ℝ → ℂ := fun s ↦ deriv Lf (s : ℂ) / Lf (s : ℂ) with hF
  have hFcont : ContinuousOn F (Set.Icc 1 2) := by
    have hLfca : ∀ s : ℝ, 1 ≤ s → ContinuousAt (fun s : ℝ ↦ Lf (s : ℂ)) s := fun s hs ↦
      ((hanNhd (s : ℂ) (hmemD s hs)).continuousAt).comp Complex.continuous_ofReal.continuousAt
    have hdLfca : ∀ s : ℝ, 1 ≤ s → ContinuousAt (fun s : ℝ ↦ deriv Lf (s : ℂ)) s := fun s hs ↦
      (((hanNhd (s : ℂ) (hmemD s hs)).deriv).continuousAt).comp
        Complex.continuous_ofReal.continuousAt
    refine ContinuousOn.div ?_ ?_ (fun s hs ↦ hLf_ne s hs.1)
    · exact fun s hs ↦ (hdLfca s hs.1).continuousWithinAt
    · exact fun s hs ↦ (hLfca s hs.1).continuousWithinAt
  have hGderiv : ∀ s : ℝ, 1 < s → HasDerivAt G (F s) s := by
    intro s hs
    have hGdiff : DifferentiableAt ℝ G s :=
      differentiableAt_logSum_of_two_le N c s hs hN hc hsummr
    have hval : deriv G s = F s :=
      hasDerivAt_logSum_eq_logDeriv G (deriv G s) s hs Lf hGdiff.hasDerivAt
        (hLfdiff s hs.le) hexpeq (hLf_ne s hs.le)
    rw [hF] at hval ⊢
    rw [← hval]
    exact hGdiff.hasDerivAt
  exact norm_bounded_nhdsGT_of_deriv_continuousOn G F hGderiv hFcont

private theorem norm_tsumLinear_bounded_of_logSum_bounded_aux
    {ι : Type*} (N : ι → ℕ) (c : ι → ℂ) (hN : ∀ i, 2 ≤ N i) (hc : ∀ i, ‖c i‖ = 1)
    (hsummr : ∀ r : ℝ, 1 < r → Summable (fun i ↦ (N i : ℝ) ^ (-r)))
    (hGbdd : ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), ‖∑' i, c i * (N i : ℂ) ^ (-(s : ℂ))‖ ≤ C := by
  obtain ⟨Cg, hCg⟩ := hGbdd
  have hsumN2 : Summable (fun i ↦ (N i : ℝ) ^ (-(2 : ℝ))) := hsummr 2 one_lt_two
  have hwn : ∀ i, ∀ s : ℝ, ‖c i * (N i : ℂ) ^ (-(s : ℂ))‖ = (N i : ℝ) ^ (-s) := fun i s ↦ by
    rw [norm_mul, hc, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN i; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hsumlin : ∀ s : ℝ, 1 < s → Summable (fun i ↦ c i * (N i : ℂ) ^ (-(s : ℂ))) := fun s hs ↦
    Summable.of_norm ((hsummr s hs).congr fun i ↦ (hwn i s).symm)
  have hsumtail : ∀ s : ℝ, 1 < s →
      Summable (fun i ↦ -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))
        - c i * (N i : ℂ) ^ (-(s : ℂ))) := fun s hs ↦
    Summable.of_norm (Summable.of_nonneg_of_le (fun i ↦ norm_nonneg _)
      (fun i ↦ norm_logSumTerm_sub_self_le_aux N c s hs hN hc i) hsumN2)
  refine ⟨Cg + ∑' i, (N i : ℝ) ^ (-(2 : ℝ)), ?_⟩
  filter_upwards [hCg, self_mem_nhdsWithin] with s hCgs hs1
  simp only [Set.mem_Ioi] at hs1
  have hsumG : Summable (fun i ↦ -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))) := by
    simpa using (hsumtail s hs1).add (hsumlin s hs1)
  have hPsub : (∑' i, c i * (N i : ℂ) ^ (-(s : ℂ)))
      = (∑' i, -Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ))))
        - ∑' i, (-Complex.log (1 - c i * (N i : ℂ) ^ (-(s : ℂ)))
          - c i * (N i : ℂ) ^ (-(s : ℂ))) := by
    rw [← hsumG.tsum_sub ((hsumG.sub (hsumlin s hs1)).congr fun i ↦ rfl)]
    exact tsum_congr fun i ↦ by ring
  rw [hPsub]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  exact (norm_tsum_le_tsum_norm (hsumtail s hs1).norm).trans
    (((hsumtail s hs1).norm.tsum_le_tsum
      (fun i ↦ norm_logSumTerm_sub_self_le_aux N c s hs1 hN hc i) hsumN2))

private theorem artinLSeries_prime_sum_bounded_of_analytic_extension
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    [hAb : IsMulCommutative Gal(L/K)] (χ : galoisCharacter K L)
    (_hχ : χ ≠ 1) (Lf : ℂ → ℂ)
    (hLf_an : AnalyticOn ℂ Lf {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re})
    (hLf_eq : ∀ s : ℂ, 1 < s.re →
      Lf s = ∑' 𝔞 : {𝔞 : Ideal (𝓞 K) // 𝔞 ≠ ⊥},
        galoisCharacterOnIdeal K L χ 𝔞.1 * (Ideal.absNorm 𝔞.1 : ℂ) ^ (-s))
    (hLf0 : Lf 1 ≠ 0) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ ≤ C := by
  classical
  set ι := {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  set N : ι → ℕ := fun 𝔭 ↦ Ideal.absNorm 𝔭.1
  set c : ι → ℂ := fun 𝔭 ↦ (χ (frobeniusClass K L 𝔭.1).out : ℂ) with hc
  set G : ℝ → ℂ := fun s ↦ ∑' 𝔭 : ι, -Complex.log (1 - c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))) with hGdef
  have hc1 : ∀ 𝔭 : ι, ‖c 𝔭‖ = 1 := fun 𝔭 ↦
    (((Units.coeHom ℂ).comp χ).isOfFinOrder
      (isOfFinOrder_of_finite (frobeniusClass K L 𝔭.1).out)).norm_eq_one
  have hN2 : ∀ 𝔭 : ι, 2 ≤ N 𝔭 := fun 𝔭 ↦
    two_le_absNorm_prime K 𝔭.1 𝔭.2.1 (UnramifiedIn.ne_bot K L 𝔭.2.2)
  have hsummr : ∀ r : ℝ, 1 < r → Summable (fun 𝔭 : ι ↦ (N 𝔭 : ℝ) ^ (-r)) := fun r hr ↦
    ((summable_prime_absNorm_rpow _ hr).comp_injective
      (unramifiedPrime_toPrimeNeBot_injective K L)).congr fun 𝔭 ↦ rfl
  have hwn : ∀ 𝔭 : ι, ∀ s : ℝ, ‖c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))‖ = (N 𝔭 : ℝ) ^ (-s) := by
    intro 𝔭 s
    rw [norm_mul, hc1, one_mul, Complex.norm_natCast_cpow_of_pos (by have := hN2 𝔭; lia),
      Complex.neg_re, Complex.ofReal_re]
  have hslit : ∀ 𝔭 : ι, ∀ s : ℝ, 1 < s →
      (1 - c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))) ∈ Complex.slitPlane := by
    intro 𝔭 s hs
    have h1N : (1 : ℝ) < N 𝔭 := by have := hN2 𝔭; exact_mod_cast (by lia : 1 < N 𝔭)
    have hlt : ‖c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))‖ < 1 := by
      rw [hwn]; exact Real.rpow_lt_one_of_one_lt_of_neg h1N (by linarith)
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one
      (z := -(c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ)))) (by simpa using hlt)
  have hexpeq : ∀ s : ℝ, 1 < s → Complex.exp (G s) = Lf (s : ℂ) := by
    intro s hs
    have hsc : 1 < ((s : ℂ)).re := by simpa using hs
    have hsumw : Summable (fun 𝔭 : ι ↦ c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ))) :=
      summable_twistedPrimeSum K L χ hs
    rw [hGdef, cexp_logSum_eq_tprod _ hsumw (fun 𝔭 ↦ hslit 𝔭 s hs)]
    rw [show (fun 𝔭 : ι ↦ (1 - c 𝔭 * (N 𝔭 : ℂ) ^ (-(s : ℂ)))⁻¹)
        = (fun 𝔭 : ι ↦ (1 - (χ (frobeniusClass K L 𝔭.1).out : ℂ)
            * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))⁻¹) from rfl,
      exists_artinLSeries_eulerProduct_abelian K L χ (s : ℂ) hsc, ← hLf_eq (s : ℂ) hsc]
  set D : Set ℂ := {s : ℂ | 1 - (Module.finrank ℚ K : ℝ)⁻¹ < s.re} with hD
  have hDopen : IsOpen D := by rw [hD]; exact isOpen_lt continuous_const Complex.continuous_re
  have hmemD : ∀ s : ℝ, 1 ≤ s → (s : ℂ) ∈ D := fun s hs ↦ by
    rw [hD]; simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    have hfr : 0 < Module.finrank ℚ K := Module.finrank_pos
    have : (0 : ℝ) < (Module.finrank ℚ K : ℝ)⁻¹ := by positivity
    linarith
  exact norm_tsumLinear_bounded_of_logSum_bounded_aux N c hN2 hc1 hsummr
    (norm_logSum_bounded_nhdsGT_aux N c hN2 hc1 hsummr Lf D hDopen hmemD hLf_an hLf0 hexpeq)

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem artinLSeries_prime_sum_bounded_of_ne_one
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [hAb : IsMulCommutative Gal(L/K)] (hm : m % 4 ≠ 2) (χ : galoisCharacter K L) (hχ : χ ≠ 1) :
    ∃ C : ℝ, ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ),
      ‖∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (χ (frobeniusClass K L 𝔭.1).out : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))‖ ≤ C := by
  obtain ⟨Lf, hLf_an, hLf_eq⟩ := artinLSeries_analytic_extension K L m hm χ hχ
  exact artinLSeries_prime_sum_bounded_of_analytic_extension K L χ hχ Lf hLf_an hLf_eq
    (artinLSeries_one_ne_zero K L m hm χ hχ Lf hLf_an hLf_eq)

private theorem sum_charTwist_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr : UnramifiedIn K L 𝔭) (h : frobeniusClass K L 𝔭 = ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭).out : ℂ)) = (Nat.card Gal(L/K) : ℂ) := by
  rw [← character_orthogonality_cyclotomic_eq K L m σ 𝔭 hunr h,
    ← Equiv.sum_comp (Equiv.inv (galoisCharacter K L))
      fun χ : galoisCharacter K L ↦ (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Equiv.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, inv_inv, mul_comm]

private theorem sum_charTwist_ne
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) (𝔭 : Ideal (𝓞 K)) [𝔭.IsPrime]
    (hunr : UnramifiedIn K L 𝔭) (h : frobeniusClass K L 𝔭 ≠ ConjClasses.mk σ) :
    (∑ χ : galoisCharacter K L,
        ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭).out : ℂ)) = 0 := by
  rw [← character_orthogonality_cyclotomic_ne K L m σ 𝔭 hunr h,
    ← Equiv.sum_comp (Equiv.inv (galoisCharacter K L))
      fun χ : galoisCharacter K L ↦ (χ σ : ℂ) * ((χ (frobeniusClass K L 𝔭).out : ℂ))⁻¹]
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  rw [Equiv.inv_apply, MonoidHom.inv_apply, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    Units.val_inv_eq_inv_val, inv_inv, mul_comm]

private theorem primeIdealZetaSum_unramified_div_log_tendsto_one
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
          / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 1) := by
  set U : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  set R : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ 𝔭 ≠ ⊥ ∧ ¬ UnramifiedIn K L 𝔭}
  have hdisj : Disjoint U R :=
    Set.disjoint_left.mpr fun 𝔭 hu hr ↦ hr.2.2 hu.2
  have hcover : ∀ 𝔭 : Ideal (𝓞 K), 𝔭.IsPrime → 𝔭 ≠ ⊥ → 𝔭 ∈ U ∪ R := fun 𝔭 hp hne ↦ by
    by_cases hunr : UnramifiedIn K L 𝔭
    · exact Or.inl ⟨hp, hunr⟩
    · exact Or.inr ⟨hp, hne, hunr⟩
  have hRfin : R.Finite := finite_ramifiedIn K L
  obtain ⟨CR, hCR⟩ : ∃ CR : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), primeIdealZetaSum R s ≤ CR := by
    refine ⟨Nat.card {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ R ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥}, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Set.mem_Ioi] at hs
    exact primeIdealZetaSum_le_card_of_finite K hRfin (by linarith)
  have hRzero : Tendsto (fun s : ℝ ↦ primeIdealZetaSum R s / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 0) := by
    have hL := tendsto_log_one_div_sub_one_atTop
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CR))
    filter_upwards [hCR, hL.eventually_gt_atTop 0] with s hub hLpos
    have hRnn : 0 ≤ primeIdealZetaSum R s := by
      rw [primeIdealZetaSum_def]
      exact tsum_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _
    rw [Real.norm_of_nonneg (div_nonneg hRnn hLpos.le)]
    gcongr
  have hcomb : Tendsto (fun s : ℝ ↦
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s / Real.log (1 / (s - 1))
        - primeIdealZetaSum R s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1) := by
    simpa using (primeIdealZetaSum_univ_tendsto_log K).sub hRzero
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hadd : primeIdealZetaSum U s + primeIdealZetaSum R s =
      primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s := by
    rw [← primeIdealZetaSum_union_of_disjoint hdisj hs,
      primeIdealZetaSum_eq_univ_of_forall_prime_mem hcover s]
  rw [← sub_div, ← hadd, add_sub_cancel_right]

private theorem twistedPrimeSum_one_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (s : ℝ) :
    twistedPrimeSum K L 1 s
      = (primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s : ℂ) := by
  have hinj : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧
          𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2⟩ : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  have hsurj : Function.Surjective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ∧
          𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2⟩ : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun 𝔭 ↦ ⟨⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩, rfl⟩
  rw [twistedPrimeSum, primeIdealZetaSum_def, Complex.ofReal_tsum,
    ← hinj.tsum_eq (f := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
      ((1 : galoisCharacter K L) (frobeniusClass K L 𝔭.1).out : ℂ)
        * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)))
      (by rw [hsurj.range_eq]; exact Set.subset_univ _)]
  refine tsum_congr fun 𝔭 ↦ ?_
  rw [show ((1 : galoisCharacter K L) (frobeniusClass K L 𝔭.1).out : ℂ) = 1 by simp, one_mul,
    show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; ring,
    Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]

private theorem sum_charTwist_mul_twistedPrimeSum_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] (σ : Gal(L/K)) {s : ℝ} (hs : 1 < s) :
    (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = (Nat.card Gal(L/K) : ℂ) *
        (primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ} s : ℂ) := by
  classical
  have hfreal : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) = ((Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) : ℝ) := fun 𝔭 ↦ by
    rw [show (-(s : ℂ)) = ((-s : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_cpow (by positivity), Complex.ofReal_natCast]
  have hinterchange : (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
          (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭.1).out : ℂ))
            * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) := by
    have hstep : ∀ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s
        = ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
            ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭.1).out : ℂ)
              * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) := fun χ ↦ by
      rw [twistedPrimeSum, ← tsum_mul_left]
      exact tsum_congr fun 𝔭 ↦ by ring
    rw [Finset.sum_congr rfl fun χ _ ↦ hstep χ,
      ← Summable.tsum_finsetSum (fun χ _ ↦
        ((summable_twistedPrimeSum K L χ hs).mul_left ((χ σ : ℂ))⁻¹).congr fun 𝔭 ↦ by ring)]
    exact tsum_congr fun 𝔭 ↦ (Finset.sum_mul _ _ _).symm
  have hcollapse : ∀ 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
      (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * (χ (frobeniusClass K L 𝔭.1).out : ℂ))
          * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ))
        = if frobeniusClass K L 𝔭.1 = ConjClasses.mk σ then
            (Nat.card Gal(L/K) : ℂ) * (Ideal.absNorm 𝔭.1 : ℂ) ^ (-(s : ℂ)) else 0 := fun 𝔭 ↦ by
    have := 𝔭.2.1
    by_cases h : frobeniusClass K L 𝔭.1 = ConjClasses.mk σ
    · rw [sum_charTwist_eq K L m σ 𝔭.1 𝔭.2.2 h, if_pos h]
    · rw [sum_charTwist_ne K L m σ 𝔭.1 𝔭.2.2 h, if_neg h, zero_mul]
  have hfinj : Function.Injective
      (fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭 ∈ {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ} ∧ 𝔭.IsPrime ∧ 𝔭 ≠ ⊥} ↦
        (⟨𝔭.1, 𝔭.2.1.1, 𝔭.2.1.2.1⟩ : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭})) :=
    fun a b hab ↦ Subtype.ext (Subtype.mk_eq_mk.mp hab)
  have hfibre : primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ} s =
      ∑' 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭},
        (if frobeniusClass K L 𝔭.1 = ConjClasses.mk σ then (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) else 0) :=
    by
    rw [primeIdealZetaSum_def, ← hfinj.tsum_eq
      (f := fun 𝔭 : {𝔭 : Ideal (𝓞 K) // 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} ↦
        if frobeniusClass K L 𝔭.1 = ConjClasses.mk σ then (Ideal.absNorm 𝔭.1 : ℝ) ^ (-s) else 0)
      ?_]
    · exact tsum_congr fun 𝔭 ↦ (if_pos 𝔭.2.1.2.2).symm
    · rintro 𝔭 h𝔭
      have h : frobeniusClass K L 𝔭.1 = ConjClasses.mk σ := by
        by_contra hne
        exact h𝔭 (if_neg hne)
      exact ⟨⟨𝔭.1, ⟨𝔭.2.1, 𝔭.2.2, h⟩, 𝔭.2.1, UnramifiedIn.ne_bot K L 𝔭.2.2⟩, rfl⟩
  rw [hinterchange, tsum_congr hcollapse, hfibre, Complex.ofReal_tsum, ← tsum_mul_left]
  refine tsum_congr fun 𝔭 ↦ ?_
  rw [apply_ite (Complex.ofReal), mul_ite, Complex.ofReal_zero, mul_zero, hfreal 𝔭]

private theorem card_mul_frobeniusFibre_eq
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L]
    [Fintype (galoisCharacter K L)] [DecidableEq (galoisCharacter K L)] (σ : Gal(L/K))
    {s : ℝ} (hs : 1 < s) :
    (Nat.card Gal(L/K) : ℝ) *
        primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
          frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
      = primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
        + (∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
            ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s).re := by
  classical
  set U : Set (Ideal (𝓞 K)) := {𝔭 | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭}
  have hMb : (∑ χ : galoisCharacter K L, ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s)
      = (primeIdealZetaSum U s : ℂ)
        + ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
            ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : galoisCharacter K L)),
      show ((1 : galoisCharacter K L) σ : ℂ) = 1 by simp, inv_one, one_mul, twistedPrimeSum_one_eq]
  have heq := (sum_charTwist_mul_twistedPrimeSum_eq K L m σ hs).symm.trans hMb
  have := congrArg Complex.re heq
  simpa [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re,
    Complex.natCast_im] using this

variable [hCount : Fact IdealCountHyp] in
include hCount in
private theorem exists_sum_charTwist_erase_norm_bounded
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    [Fintype (galoisCharacter K L)] [DecidableEq (galoisCharacter K L)] (σ : Gal(L/K)) :
    ∃ CB : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ‖∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
          ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ CB := by
  have : IsMulCommutative Gal(L/K) := IsCyclotomicExtension.isMulCommutative (S := {m}) K L
  have hterm : ∀ χ : galoisCharacter K L, χ ≠ 1 → ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C := fun χ hχ ↦ by
    obtain ⟨C, hC⟩ := artinLSeries_prime_sum_bounded_of_ne_one K L m hm χ hχ
    refine ⟨C, ?_⟩
    filter_upwards [hC] with s hs
    have hnorm1 : ‖((χ σ : ℂ))⁻¹‖ = 1 := by
      rw [norm_inv, inv_eq_one]
      exact (((Units.coeHom ℂ).comp χ).isOfFinOrder (isOfFinOrder_of_finite σ)).norm_eq_one
    rw [norm_mul, hnorm1, one_mul]
    exact hs
  have hCfun : ∀ χ : galoisCharacter K L, ∃ C : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ),
      χ ∈ Finset.univ.erase (1 : galoisCharacter K L) →
        ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C := fun χ ↦ by
    by_cases hχ : χ = 1
    · refine ⟨0, ?_⟩
      filter_upwards with s hmem
      exact absurd (Finset.mem_erase.mp hmem).1 (not_not.mpr hχ)
    · obtain ⟨C, hC⟩ := hterm χ hχ
      refine ⟨C, ?_⟩
      filter_upwards [hC] with s hs _
      exact hs
  choose C hC using hCfun
  refine ⟨∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L), C χ, ?_⟩
  have hall : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
      ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ ≤ C χ :=
    (eventually_all_finset _).mpr fun χ hmem ↦ (hC χ).mono fun s hs ↦ hs hmem
  filter_upwards [hall] with s hs
  calc ‖∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L), ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖
      ≤ ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
          ‖((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s‖ := norm_sum_le _ _
    _ ≤ ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L), C χ :=
      Finset.sum_le_sum fun χ hχ ↦ hs χ hχ

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem primeIdealZetaSum_frobeniusFibre_asymp
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    (σ : Gal(L/K)) :
    Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
          / Real.log (1 / (s - 1)))
      (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K) : ℝ)⁻¹)) := by
  classical
  have : Fintype (galoisCharacter K L) := Fintype.ofFinite _
  set N : ℕ := Nat.card Gal(L/K) with hN
  have hNpos : 0 < N := Nat.card_pos
  set B : ℝ → ℂ := fun s ↦ ∑ χ ∈ Finset.univ.erase (1 : galoisCharacter K L),
    ((χ σ : ℂ))⁻¹ * twistedPrimeSum K L χ s
  obtain ⟨CB, hCB⟩ : ∃ CB : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), ‖B s‖ ≤ CB :=
    exists_sum_charTwist_erase_norm_bounded K L m hm σ
  have hBlog : Tendsto (fun s : ℝ ↦ (B s).re / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 0) := by
    have hL := tendsto_log_one_div_sub_one_atTop
    refine squeeze_zero_norm' ?_ (Filter.Tendsto.div_atTop tendsto_const_nhds hL (a := CB))
    filter_upwards [hCB, hL.eventually_gt_atTop 0] with s hub hLpos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hLpos]
    gcongr
    exact (RCLike.abs_re_le_norm (B s)).trans hub
  have hlim : Tendsto (fun s : ℝ ↦ (N : ℝ)⁻¹ *
      (primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s
          / Real.log (1 / (s - 1))
        + (B s).re / Real.log (1 / (s - 1)))) (𝓝[>] 1) (𝓝 ((N : ℝ)⁻¹)) := by
    have := ((primeIdealZetaSum_unramified_div_log_tendsto_one K L).add hBlog).const_mul (N : ℝ)⁻¹
    simpa using this
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Set.mem_Ioi] at hs
  have hmaster : (N : ℝ) *
      primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
      = primeIdealZetaSum {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭} s + (B s).re := by
    rw [hN]
    exact card_mul_frobeniusFibre_eq K L m σ hs
  rw [← add_div, ← hmaster, mul_div_assoc, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast hNpos.ne'), one_mul]

theorem tendsto_ratio_of_log_asymp_numerator
    (num den : ℝ → ℝ) (c : ℝ)
    (hnum : Tendsto (fun s : ℝ ↦ num s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 c))
    (hden : Tendsto (fun s : ℝ ↦ den s / Real.log (1 / (s - 1))) (𝓝[>] 1) (𝓝 1)) :
    Tendsto (fun s : ℝ ↦ num s / den s) (𝓝[>] 1) (𝓝 c) := by
  have hL : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), Real.log (1 / (s - 1)) ≠ 0 := by
    have h2 : ∀ᶠ s : ℝ in 𝓝[>] (1 : ℝ), s < 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num))
    filter_upwards [self_mem_nhdsWithin, h2] with s hs1 hs2
    have hpos : (0 : ℝ) < s - 1 := sub_pos.mpr hs1
    exact (Real.log_pos ((one_lt_div₀ hpos).2 (by linarith))).ne'
  exact (div_one c ▸ hnum.div hden one_ne_zero).congr'
    (hL.mono fun s hs ↦ div_div_div_cancel_right₀ hs (num s) (den s))

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem cyclotomic_density_from_two_sided_asymp
    (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    (σ : Gal(L/K)) :
    Tendsto
      (fun s : ℝ ↦
        primeIdealZetaSum
            {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
              frobeniusClass K L 𝔭 = ConjClasses.mk σ} s
          / primeIdealZetaSum (Set.univ : Set (Ideal (𝓞 K))) s)
      (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K) : ℝ)⁻¹)) :=
  tendsto_ratio_of_log_asymp_numerator _ _ _
    (primeIdealZetaSum_frobeniusFibre_asymp K L m hm σ)
    (primeIdealZetaSum_univ_tendsto_log K)

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem chebotarev_cyclotomic
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    (σ : Gal(L/K)) :
    HasDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ}
      ((Nat.card Gal(L/K) : ℝ)⁻¹) :=
  cyclotomic_density_from_two_sided_asymp K L m hm σ

variable [hCount : Fact IdealCountHyp] in
include hCount in
theorem chebotarev_cyclotomic_lowerDensity_ge
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} K L] (hm : m % 4 ≠ 2)
    (σ : Gal(L/K)) :
    HasLowerDirichletDensity
      {𝔭 : Ideal (𝓞 K) | 𝔭.IsPrime ∧ UnramifiedIn K L 𝔭 ∧
        frobeniusClass K L 𝔭 = ConjClasses.mk σ}
      ((Nat.card Gal(L/K) : ℝ)⁻¹) :=
  (chebotarev_cyclotomic K L m hm σ).hasLower

end Chebotarev

end



open NumberField Filter Topology
open scoped Pointwise
namespace Chebotarev

lemma frobeniusDensity_iff (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [IsGalois K L] (σ : Gal(L/K)) :
    HasDirichletDensity
      {p : Ideal (𝓞 K) | p.IsPrime ∧ UnramifiedIn K L p ∧ frobeniusClass K L p = ConjClasses.mk σ}
      ((Nat.card Gal(L/K) : ℝ)⁻¹) ↔
    let Z := fun (S : Set (Ideal (𝓞 K))) (s : ℝ) =>
      ∑' p : {p : Ideal (𝓞 K) // p ∈ S ∧ p.IsPrime ∧ p ≠ ⊥}, (Ideal.absNorm p.1 : ℝ) ^ (-s)
    let T := {p : Ideal (𝓞 K) | p.IsPrime ∧ p ≠ ⊥ ∧
      (∀ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), P.LiesOver p → Algebra.IsUnramifiedAt (𝓞 K) P) ∧
      ∃ (P : Ideal (𝓞 L)) (_ : P.IsPrime), P.LiesOver p ∧ IsArithFrobAt (𝓞 K) σ P}
    Tendsto (fun s => Z T s / Z Set.univ s) (𝓝[>] 1) (𝓝 ((Nat.card Gal(L/K) : ℝ)⁻¹)) := by
  let T := {p : Ideal (𝓞 K) | p.IsPrime ∧ p ≠ ⊥ ∧
      (∀ (P : Ideal (𝓞 L)) (_ : P.IsMaximal), P.LiesOver p → Algebra.IsUnramifiedAt (𝓞 K) P) ∧
      ∃ (P : Ideal (𝓞 L)) (_ : P.IsPrime), P.LiesOver p ∧ IsArithFrobAt (𝓞 K) σ P}
  change _ ↔ HasDirichletDensity T ((Nat.card Gal(L/K) : ℝ)⁻¹)
  suffices h : {p : Ideal (𝓞 K) | p.IsPrime ∧ UnramifiedIn K L p ∧
      frobeniusClass K L p = ConjClasses.mk σ} = T by rw [h]
  ext p
  constructor
  · rintro ⟨hp, hu, hc⟩
    obtain ⟨P, hP, hOver, _⟩ := exists_prime_liesOver K L p hu.1
    have : Finite (𝓞 L ⧸ P) := hu.finite_quotient K L P hOver
    let g := arithFrobAt (𝓞 K) Gal(L/K) P
    have hg : IsArithFrobAt (𝓞 K) g P := IsArithFrobAt.arithFrobAt _ _ _
    have hc' := frobeniusClass_eq_mk_of_isArithFrobAt K L p hu g P hg hOver
    obtain ⟨a, ha⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp (hc'.symm.trans hc))
    refine ⟨hp, hu.1, hu.2, a • P, inferInstance, inferInstance, ?_⟩
    rw [← ha]
    exact hg.conj a
  · rintro ⟨hp, hn, hu, P, hP, hOver, hg⟩
    have hu' : UnramifiedIn K L p := ⟨hn, hu⟩
    exact ⟨hp, hu', frobeniusClass_eq_mk_of_isArithFrobAt K L p hu' σ P hg hOver⟩

end Chebotarev

open Chebotarev in
theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H2_R2_H1_R1.H2 := by
  intro counts K L _ _ _ _ _ _ m _ _ hm σ
  let : Fact IdealCountHyp := ⟨counts⟩
  exact (frobeniusDensity_iff K L σ).mp (chebotarev_cyclotomic K L m hm σ)
