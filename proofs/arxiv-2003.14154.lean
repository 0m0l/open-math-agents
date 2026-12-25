import OMAStatements.S_arxiv_2003_14154
import Mathlib

namespace OMA_Helpers
open Polynomial

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma power (e : V ≃ₗ[K] V) (n : ℕ) :
    (e ^ n).toLinearMap = e.toLinearMap ^ n := by
  ext x
  exact (LinearEquiv.pow_apply e n x).trans (Module.End.pow_apply _ _ _).symm

variable [FiniteDimensional K V]

lemma cop (e : V ≃ₗ[K] V) : IsCoprime (minpoly K e.toLinearMap) X := by
  apply IsCoprime.symm
  rw [irreducible_X.coprime_iff_not_dvd, X_dvd_iff]
  exact LinearMap.minpoly_coeff_zero_of_injective e.injective

lemma inv_ss (e : V ≃ₗ[K] V) (h : Module.End.IsSemisimple e.toLinearMap) :
    Module.End.IsSemisimple (e⁻¹).toLinearMap := by
  obtain ⟨a, b, hab⟩ := cop e
  have hb := congrArg (aeval e.toLinearMap) hab
  rw [map_add, map_mul, minpoly.aeval, mul_zero, zero_add, map_mul, aeval_X, map_one] at hb
  have he : aeval e.toLinearMap b = (e⁻¹).toLinearMap := by
    ext x
    simpa using DFunLike.congr_fun hb (e.symm x)
  rw [← he]
  exact h.aeval b

lemma root_ss [CharZero K] (e : V ≃ₗ[K] V) {n : ℕ} (hn : 0 < n)
    (h : Module.End.IsSemisimple (e ^ n).toLinearMap) :
    Module.End.IsSemisimple e.toLinearMap := by
  let p := minpoly K (e ^ n).toLinearMap
  let q : K[X] := X ^ n
  have hs : IsCoprime p p.derivative :=
    PerfectField.separable_iff_squarefree.mpr h.minpoly_squarefree
  have hx : IsCoprime (p.comp q) (X ^ n) := by
    rw [comp_eq_aeval]
    simpa only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, aeval_X] using
      (cop (e ^ n)).map (aeval q).toRingHom
  have sep : (p.comp q).Separable := by
    change IsCoprime (p.comp q) (derivative (p.comp q))
    rw [derivative_comp]
    refine IsCoprime.mul_right ?_ (hs.map (aeval q).toRingHom)
    dsimp [q]
    rw [derivative_X_pow]
    have hu : IsUnit (C (n : K)) :=
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hn.ne')).map C
    rw [isCoprime_mul_unit_left_right hu]
    exact ((IsCoprime.pow_right_iff hn).mp hx).pow_right
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero sep.squarefree
  rw [aeval_comp, show aeval e.toLinearMap q = (e ^ n).toLinearMap by
    simp [q, power]]
  exact minpoly.aeval _ _

lemma common_power {W G : Type*} [Group W] [Group G] (I : Subgroup W) [I.Normal]
    (φ : W →* G) (hf : (φ '' (I : Set W)).Finite) (a s : W) (hs : s ∈ I) :
    ∃ d : ℕ, 0 < d ∧ φ (a * s) ^ d = φ a ^ d := by
  let f := fun n : ℕ => (φ a ^ n)⁻¹ * φ (a * s) ^ n
  have hm (n : ℕ) : f n ∈ φ '' (I : Set W) := by
    refine ⟨(a ^ n)⁻¹ * (a * s) ^ n, ?_, by simp only [map_mul, map_inv, map_pow, f]⟩
    apply (QuotientGroup.eq_one_iff _).mp
    have hs' : QuotientGroup.mk s = (1 : W ⧸ I) := (QuotientGroup.eq_one_iff _).mpr hs
    simp [hs']
  obtain ⟨i, j, hij, he⟩ := hf.exists_lt_map_eq_of_forall_mem hm
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hij.le
  refine ⟨d, by omega, ?_⟩
  unfold f at he
  rw [hd, add_comm i d, pow_add, pow_add, mul_inv_rev, mul_assoc, ← mul_assoc (φ a ^ d)⁻¹] at he
  have hh := mul_left_cancel he
  symm
  exact eq_of_inv_mul_eq_one (mul_right_cancel (show (φ a ^ d)⁻¹ * φ (a * s) ^ d *
    φ (a * s) ^ i = 1 * φ (a * s) ^ i by rw [← hh, one_mul]))

end OMA_Helpers

open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_arxiv_2003_14154.main := by
  intro K _ _ V _ _ _ W _ I _ σ h φ hf hσ w
  obtain ⟨m, s, hs, rfl⟩ := h w
  obtain ⟨d, hd, he⟩ := common_power I φ hf (σ ^ m) s hs
  apply root_ss _ hd
  rw [he, map_zpow, power]
  apply Module.End.IsSemisimple.pow
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, power]
    exact hσ.pow n
  | negSucc n =>
    rw [zpow_negSucc]
    apply inv_ss
    rw [power]
    exact hσ.pow _
