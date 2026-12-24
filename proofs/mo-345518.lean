/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @Trlstanc (upstream commit 7727c54e25eadfa6f33133947c0420b5c059af61).
Proof from @xor2k (PR #187088, commit ffc250fe64212d3c602494ad5d8e6a213bffff7d).
Source: https://github.com/xor2k/open-math-agents/blob/ffc250fe64212d3c602494ad5d8e6a213bffff7d/proofs/mo-345518.lean
Changes: added source attribution and normalized line endings.
-/

import OMAStatements.S_mo_345518
import Mathlib.Analysis.Normed.Algebra.Ultra
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.RingTheory.Norm.Transitivity

open Polynomial IntermediateField

namespace OMA.PadicSubfield

variable {p : ℕ} [Fact p.Prime]

-- Hensel's lemma at 1 supplies an n-th root of 1 + p * x^n on the unit ball for n coprime to p.
private lemma exists_pow_eq (n : ℕ) (hn : p.Coprime n) (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) :
    ∃ y : ℚ_[p], y ^ n = 1 + (p : ℚ_[p]) * x ^ n := by
  let t : ℤ_[p] := ⟨x, hx⟩
  let P : Polynomial ℤ_[p] := X ^ n - C (1 + (p : ℤ_[p]) * t ^ n)
  have he : P.eval 1 = -((p : ℤ_[p]) * t ^ n) := by simp [P]
  have hd : P.derivative.eval 1 = (n : ℤ_[p]) := by
    rw [show P.derivative = C (n : ℤ_[p]) * X ^ (n - 1) by
      simp only [P, derivative_sub, derivative_C, sub_zero, derivative_X_pow]]
    simp
  have h : ‖P.aeval (1 : ℤ_[p])‖ < ‖P.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    change ‖P.eval 1‖ < ‖P.derivative.eval 1‖ ^ 2
    rw [he, hd,
      PadicInt.norm_natCast_eq_one_iff.mpr hn, one_pow, norm_neg, norm_mul, norm_pow]
    calc
      _ ≤ ‖(p : ℤ_[p])‖ * 1 := by
        gcongr
        exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)
      _ < 1 := by simpa [PadicInt.norm_def] using (Padic.norm_p_lt_one (p := p))
  obtain ⟨z, hz, -⟩ := hensels_lemma h
  have hz' : z ^ n = 1 + (p : ℤ_[p]) * t ^ n := by
    simpa [P, aeval_def, sub_eq_zero] using hz
  refine ⟨z, ?_⟩
  change (z : ℚ_[p]) ^ n = 1 + (p : ℚ_[p]) * (t : ℚ_[p]) ^ n
  simpa only [PadicInt.coe_pow, PadicInt.coe_add, PadicInt.coe_one, PadicInt.coe_mul,
    PadicInt.coe_natCast] using congrArg (fun z : ℤ_[p] => (z : ℚ_[p])) hz'

-- A ring embedding into a finite Galois extension is determined by its values on ℚ.
private lemma eq_algebraMap (L : Type*) [Field L] [Algebra ℚ_[p] L]
    [Module.Finite ℚ_[p] L] [IsGalois ℚ_[p] L] (f : ℚ_[p] →+* L) :
    f = algebraMap ℚ_[p] L := by
  classical
  let : NormedField L := spectralNorm.normedField ℚ_[p] L
  let : NormedAlgebra ℚ_[p] L := spectralNorm.normedAlgebra ℚ_[p] L
  let : IsUltrametricDist L := IsUltrametricDist.of_normedAlgebra ℚ_[p]
  let d := Module.finrank ℚ_[p] L
  let n := p * d + 1
  let q := ‖(p : ℚ_[p])‖
  let N := Algebra.norm (R := ℚ_[p]) (S := L)
  have hd : 0 < d := Module.finrank_pos
  have hnd : d < n := by
    have := (Fact.out : p.Prime).one_lt
    dsimp [n]
    nlinarith
  have hn : n ≠ 0 := by omega
  have hcop : p.Coprime n := by simp [n]
  have hp : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hq : 0 < q := norm_pos_iff.mpr hp
  have hq' : q < 1 := Padic.norm_p_lt_one
  have hpL : ‖(p : L)‖ = q := by
    simpa only [map_natCast] using (norm_algebraMap' L (p : ℚ_[p]))
  have norm_fieldNorm (a : L) : ‖N a‖ = ‖a‖ ^ d := by
    rw [← norm_algebraMap' L (N a), Algebra.norm_eq_prod_automorphisms, norm_prod]
    have hσ (σ : L ≃ₐ[ℚ_[p]] L) : ‖σ a‖ = ‖a‖ :=
      (spectralNorm_eq_of_equiv σ a).symm
    simp only [hσ, Finset.prod_const, Finset.card_univ, Fintype.card_eq_nat_card,
      IsGalois.card_aut_eq_finrank, d]
  have hunit (x : ℚ_[p]) (hx : ‖x‖ ≤ 1) : ‖f x‖ ≤ q⁻¹ := by
    by_contra! hbig
    obtain ⟨y, hy⟩ := exists_pow_eq n hcop x hx
    have hf : (f y) ^ n = 1 + (p : L) * (f x) ^ n := by
      simpa only [map_pow, map_add, map_one, map_mul, map_natCast] using congrArg f hy
    have hlarge : 1 < ‖(p : L) * (f x) ^ n‖ := by
      rw [norm_mul, hpL, norm_pow]
      have h₁ : 1 < ‖f x‖ := (one_lt_inv₀ hq).mpr hq' |>.trans hbig
      calc
        1 = q * q⁻¹ := (mul_inv_cancel₀ hq.ne').symm
        _ < q * ‖f x‖ := mul_lt_mul_of_pos_left hbig hq
        _ ≤ q * ‖f x‖ ^ n := mul_le_mul_of_nonneg_left (le_self_pow₀ h₁.le hn) hq.le
    have heq : ‖(f y) ^ n‖ = ‖(p : L) * (f x) ^ n‖ := by
      rw [hf, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, norm_one, max_eq_right hlarge.le]
      simpa only [norm_one] using hlarge.ne
    -- Taking field norms transfers the equality to ℚ_[p], where valuations are integers.
    have heqN : ‖(N (f y)) ^ n‖ = ‖(p : ℚ_[p]) ^ d * (N (f x)) ^ n‖ := by
      have h := congrArg (fun r : ℝ => r ^ d) heq
      rw [← norm_fieldNorm, ← norm_fieldNorm] at h
      simpa only [map_pow, map_mul, show N (p : L) = (p : ℚ_[p]) ^ d by
        simpa only [map_natCast] using (Algebra.norm_algebraMap (S := L) (p : ℚ_[p]))] using h
    have hxL : f x ≠ 0 := by
      intro hxL
      simp [hxL, hn] at hlarge
      linarith
    have hyL : f y ≠ 0 := by
      intro hyL
      rw [hyL, zero_pow hn, norm_zero] at heq
      linarith
    have hxN : N (f x) ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℚ_[p])).mpr hxL
    have hyN : N (f y) ≠ 0 := (Algebra.norm_ne_zero_iff (R := ℚ_[p])).mpr hyL
    have hp' : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    have hval := zpow_right_injective₀ (zero_lt_one.trans hp') hp'.ne'
      ((Padic.norm_eq_zpow_neg_valuation (pow_ne_zero n hyN)).symm.trans
        (heqN.trans (Padic.norm_eq_zpow_neg_valuation
          (mul_ne_zero (pow_ne_zero d hp) (pow_ne_zero n hxN)))))
    simp only [neg_inj, Padic.valuation_mul (pow_ne_zero d hp) (pow_ne_zero n hxN),
      Padic.valuation_pow, Padic.valuation_p, mul_one] at hval
    have hdiv : (n : ℤ) ∣ (d : ℤ) := ⟨(N (f y)).valuation - (N (f x)).valuation, by
      rw [mul_sub]
      linarith⟩
    exact (not_le_of_gt hnd) (Nat.le_of_dvd hd (Int.natCast_dvd_natCast.mp hdiv))
  -- Scaling by a power of p turns the unit ball bound into a global Lipschitz bound.
  have hbound (x : ℚ_[p]) : ‖f x‖ ≤ q⁻¹ * ‖x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    let a : ℚ_[p] := (p : ℚ_[p]) ^ x.valuation
    have ha : ‖a‖ = ‖x‖ := (Padic.norm_p_zpow _).trans (Padic.norm_eq_zpow_neg_valuation hx).symm
    have ha' : ‖f a‖ = ‖x‖ := by
      simp only [a, map_zpow₀, map_natCast, norm_zpow, hpL]
      simpa [a, norm_zpow, q] using ha
    have h : ‖x / a‖ ≤ 1 := by rw [norm_div, ha, div_self (norm_ne_zero_iff.mpr hx)]
    have hb := hunit (x / a) h
    rwa [map_div₀, norm_div, ha', div_le_iff₀ (norm_pos_iff.mpr hx)] at hb
  have hcont : Continuous f := AddMonoidHomClass.continuous_of_bound f q⁻¹ hbound
  have heq : Set.EqOn f (algebraMap ℚ_[p] L) (Set.range ((↑) : ℚ → ℚ_[p])) := by
    rintro _ ⟨r, rfl⟩
    simp
  ext x
  exact heq.closure hcont (continuous_algebraMap _ _) (Padic.denseRange_ratCast p x)

private lemma finrank_eq_one (K : Type*) [Field K] [CharZero K] [Algebra K ℚ_[p]]
    [Module.Finite K ℚ_[p]] : Module.finrank K ℚ_[p] = 1 := by
  let i : ℚ_[p] →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let : Algebra ℚ_[p] (AlgebraicClosure K) := i.toRingHom.toAlgebra
  let := IsScalarTower.of_algHom i
  let L := normalClosure K ℚ_[p] (AlgebraicClosure K)
  let : Module.Finite K L := by
    dsimp [L]
    infer_instance
  let : Module.Finite ℚ_[p] L := FiniteDimensional.right K ℚ_[p] L
  let : IsGalois ℚ_[p] L := IsGalois.tower_top_of_isGalois K ℚ_[p] L
  let : Subsingleton (ℚ_[p] →ₐ[K] L) := ⟨fun f g ↦ by
    apply AlgHom.ext
    intro x
    exact RingHom.congr_fun
      ((OMA.PadicSubfield.eq_algebraMap L f.toRingHom).trans
        (OMA.PadicSubfield.eq_algebraMap L g.toRingHom).symm) x⟩
  let : Nonempty (ℚ_[p] →ₐ[K] L) := ⟨IsScalarTower.toAlgHom K ℚ_[p] L⟩
  rw [← AlgHom.natCard_of_splits K ℚ_[p] (AlgebraicClosure K) (fun _ ↦ IsAlgClosed.splits _),
    ← Nat.card_congr (normalClosure.algHomEquiv K ℚ_[p] (AlgebraicClosure K))]
  exact Nat.card_unique

end OMA.PadicSubfield

theorem OMA.solution : type_of% @OMA.S_mo_345518.main := by
  intro p hp K hK
  have hd := OMA.PadicSubfield.finrank_eq_one (p := p) K
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hd).surjective x
  exact y.property
