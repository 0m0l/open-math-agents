/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @MattGaiser (upstream commit b5504f22a240d142715e14ed8a498a0cb2f86808).
Proof from @MattGaiser (PR #111881, commit 98a4b190b7b15938e341fd9f87f7d872d9b9136e).
Source: https://github.com/MattGaiser/open-math-agents/blob/98a4b190b7b15938e341fd9f87f7d872d9b9136e/proofs/mo-10125.lean
Changes: added attribution, normalized line endings, and addressed Lean linter diagnostics.
-/

import OMAStatements.S_mo_10125

universe u
open scoped Padic
noncomputable section

namespace OMA.S_mo_10125

abbrev B := ℤ_[2]
abbrev K := ℚ_[2]
instance : Module Bᵐᵒᵖ K := Module.compHom K ((RingHom.id B).fromOpposite mul_comm)
instance : SMulCommClass B Bᵐᵒᵖ K where
  smul_comm r s x := by change r • (s.unop • x) = s.unop • (r • x); exact smul_comm r s.unop x
instance : IsCentralScalar B K where
  op_smul_eq_smul _r _x := rfl
abbrev A := TrivSqZeroExt B K
instance : IsLocalRing A := by
  apply IsLocalRing.of_nonunits_add
  intro a b ha hb
  rw [mem_nonunits_iff, TrivSqZeroExt.isUnit_iff_isUnit_fst] at ha hb ⊢
  exact IsLocalRing.nonunits_add ha hb

def proj : A →+* A := (TrivSqZeroExt.inlHom B K).comp (TrivSqZeroExt.fstHom B B K).toRingHom

instance : IsLocalHom proj where
  map_nonunit a ha := by
    have hh : IsUnit (proj a).fst := TrivSqZeroExt.isUnit_iff_isUnit_fst.mp ha
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    simpa [proj] using hh

theorem proj_ne : proj ≠ RingHom.id A := by
  intro h
  have h' := DFunLike.congr_fun h (TrivSqZeroExt.inr (1 : K) : A)
  have h'' := congrArg TrivSqZeroExt.snd h'
  simp [proj] at h''

theorem twononunit : (TrivSqZeroExt.inl (2 : B) : A) ∈ IsLocalRing.maximalIdeal A := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, TrivSqZeroExt.isUnit_inl_iff]
  exact PadicInt.p_nonunit

theorem div_inr (m : K) (n : ℕ) :
    (TrivSqZeroExt.inr m : A) = (TrivSqZeroExt.inl (2 : B) : A)^n *
      TrivSqZeroExt.inr (((2 : K)^n)⁻¹ * m) := by
  have h2 : (2 : K) ≠ 0 := by norm_num
  ext
  · simp [TrivSqZeroExt.inl_pow]
  · simp only [TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_pow,
      TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_pow, TrivSqZeroExt.snd_inl, TrivSqZeroExt.fst_inr, mul_zero, smul_zero,
      add_zero, Algebra.smul_def, map_pow, map_ofNat]
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n h2), one_mul]

theorem kill_inr {S : Type u} [CommRing S] (φ : A →+* S)
    (h : ∀ a ∈ IsLocalRing.maximalIdeal A, IsNilpotent (φ a)) (m : K) :
    φ (TrivSqZeroExt.inr m) = 0 := by
  obtain ⟨n, hn⟩ := h _ twononunit
  rw [div_inr m n, map_mul, map_pow, hn, zero_mul]

theorem same_tests {S : Type u} [CommRing S] (φ : A →+* S)
    (h : ∀ a ∈ IsLocalRing.maximalIdeal A, IsNilpotent (φ a)) :
    φ.comp proj = φ.comp (RingHom.id A) := by
  ext x
  have hx : x = TrivSqZeroExt.inl x.fst + TrivSqZeroExt.inr x.snd := by ext <;> simp
  nth_rw 2 [hx]
  simp [proj, kill_inr φ h]


theorem proof_main : ∃ (A B : CommRingCat.{0}) (_hA : IsLocalRing A) (hB : IsLocalRing B),
    letI : IsLocalRing B := hB
    ∃ (f g : A →+* B), f ≠ g ∧ IsLocalHom f ∧ IsLocalHom g ∧
      ∀ (R : CommRingCat.{u}) (φ : B →+* R),
        (∀ a ∈ IsLocalRing.maximalIdeal B, IsNilpotent (φ a)) → φ.comp f = φ.comp g := by
  refine ⟨CommRingCat.of A, CommRingCat.of A, inferInstance, inferInstance,
    proj, RingHom.id A, proj_ne, inferInstance, inferInstance, ?_⟩
  intro R φ hφ
  exact same_tests φ hφ


end OMA.S_mo_10125

theorem OMA.solution : type_of% @OMA.S_mo_10125.main := by
  exact @OMA.S_mo_10125.proof_main
