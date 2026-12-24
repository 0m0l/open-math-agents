import OMAStatements.S_mo_321695
import Mathlib

namespace OMA.W3017
open Matrix OMA.S_mo_321695

noncomputable def red : SpecialLinearGroup (Fin 2) ℤ_[2] →* SpecialLinearGroup (Fin 2) (ZMod 2) :=
  SpecialLinearGroup.map PadicInt.toZMod

def borelMod : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 2)) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) (ZMod 2)) 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    simp [Matrix.mul_apply, Fin.sum_univ_two, ha, hb]
  one_mem' := by simp
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    simp [adjugate_fin_two, ha]

noncomputable def K0 : Subgroup (SL2Zp 2) := borelMod.comap red

lemma mem_K0 (k : SL2Zp 2) : k ∈ K0 ↔ PadicInt.toZMod ((k : Matrix (Fin 2) (Fin 2) ℤ_[2]) 1 0) = 0 := by
  simp [K0, borelMod, red]

instance K0fin : K0.FiniteIndex := by
  constructor
  rw [K0, Subgroup.index_comap, Subgroup.relIndex]
  exact Subgroup.FiniteIndex.index_ne_zero

noncomputable def wZ : SL2Zp 2 := ⟨!![0, -1; 1, 0], by simp [det_fin_two_of]⟩
noncomputable def uZ : SL2Zp 2 := ⟨!![1, 0; 1, 1], by simp [det_fin_two_of]⟩

lemma inv_mul_10 (g h : SL2Zp 2) :
    ((g⁻¹ * h : SL2Zp 2) : Matrix (Fin 2) (Fin 2) ℤ_[2]) 1 0 =
      -((g : Matrix (Fin 2) (Fin 2) ℤ_[2]) 1 0) * (h : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0 +
        (g : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0 * (h : Matrix (Fin 2) (Fin 2) ℤ_[2]) 1 0 := by
  simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]

lemma qeq (g h : SL2Zp 2) : ((g : SL2Zp 2 ⧸ K0) = (h : SL2Zp 2 ⧸ K0)) ↔
    PadicInt.toZMod (-((g : Matrix (Fin 2) (Fin 2) ℤ_[2]) 1 0) * (h : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0 +
        (g : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0 * (h : Matrix (Fin 2) (Fin 2) ℤ_[2]) 1 0) = 0 := by
  rw [QuotientGroup.eq, mem_K0, inv_mul_10]

lemma K0_index : 3 ≤ K0.index := by
  have hinj : Function.Injective
      (![((1 : SL2Zp 2) : SL2Zp 2 ⧸ K0), (wZ : SL2Zp 2 ⧸ K0), (uZ : SL2Zp 2 ⧸ K0)]) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | (exfalso
         have h := (qeq _ _).1 hij
         simp [wZ, uZ] at h)
  have := Nat.card_le_card_of_injective _ hinj
  simpa [Subgroup.index] using this


lemma incl_apply (g : SL2Zp 2) (i j : Fin 2) :
    ((incl 2 g : G 2) : Matrix (Fin 2) (Fin 2) ℚ_[2]) i j =
      (((g : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j : ℤ_[2]) : ℚ_[2]) := rfl

lemma borel_iff (b : G 2) : b ∈ OMA.S_mo_321695.Borel 2 ↔
    ((b : SpecialLinearGroup (Fin 2) ℚ_[2]) : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 = 0 := Iff.rfl

lemma mul_inv_10 (g M : G 2) :
    ((g * M⁻¹ : G 2) : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 =
      (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 * (M : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 1 -
        (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 1 * (M : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 := by
  simp [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

lemma mulZ_apply (A B : SL2Zp 2) (i j : Fin 2) :
    ((A * B : SL2Zp 2) : Matrix (Fin 2) (Fin 2) ℤ_[2]) i j =
      ∑ k, (A : Matrix (Fin 2) (Fin 2) ℤ_[2]) i k * (B : Matrix (Fin 2) (Fin 2) ℤ_[2]) k j := rfl

def mkZ (x : ℚ_[2]) (h : ‖x‖ ≤ 1) : ℤ_[2] := ⟨x, h⟩

@[simp] lemma coe_mkZ (x : ℚ_[2]) (h : ‖x‖ ≤ 1) : ((mkZ x h : ℤ_[2]) : ℚ_[2]) = x := rfl

lemma norm_mkZ (x : ℚ_[2]) (h : ‖x‖ ≤ 1) : ‖mkZ x h‖ = ‖x‖ := rfl

noncomputable abbrev InvS (z : ℂ) := Representation.invariants ((pi 2 z).comp ((incl 2).comp K0.subtype))

lemma inv_apply (z : ℂ) (f : InvS z) (x : G 2) (h : SL2Zp 2) (hh : h ∈ K0) :
    (f : V 2 z).1 (x * incl 2 h) = (f : V 2 z).1 x := by
  have h1 := f.2 ⟨h, hh⟩
  have h2 := congrArg (fun F : V 2 z => F.1 x) h1
  simpa [pi] using h2

lemma borel_apply (z : ℂ) (F : V 2 z) (b g : G 2) (hb : b ∈ OMA.S_mo_321695.Borel 2) :
    F.1 (b * g) = chi 2 z b * F.1 g := F.2.2 b hb g

lemma toZMod_eq_zero (x : ℤ_[2]) (hx : ‖x‖ < 1) : PadicInt.toZMod x = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal]
  exact PadicInt.mem_nonunits.2 hx

lemma vanish (z : ℂ) (f : InvS z) (h1 : (f : V 2 z).1 1 = 0)
    (hw : (f : V 2 z).1 (incl 2 wZ) = 0) (g : G 2) : (f : V 2 z).1 g = 0 := by
  set c := (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 0 with hc
  set d := (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 1 1 with hd
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0 0 * d - (g : Matrix (Fin 2) (Fin 2) ℚ_[2]) 0 1 * c = 1 := by
    have := g.2
    rw [det_fin_two] at this
    simpa [hc, hd] using this
  by_cases hcd : ‖c‖ < ‖d‖
  · have hd0 : d ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hcd; exact absurd hcd (not_lt.2 (norm_nonneg _))
    have ht : ‖c / d‖ < 1 := by
      rw [norm_div, div_lt_one (norm_pos_iff.2 hd0)]; exact hcd
    let tZ : ℤ_[2] := mkZ (c / d) (le_of_lt ht)
    let γ : SL2Zp 2 := ⟨!![1, 0; tZ, 1], by simp [det_fin_two_of]⟩
    have hγ : γ ∈ K0 := by
      rw [mem_K0]
      exact toZMod_eq_zero tZ (by rw [norm_mkZ]; exact ht)
    have hb : g * (incl 2 γ)⁻¹ ∈ OMA.S_mo_321695.Borel 2 := by
      rw [borel_iff, mul_inv_10, incl_apply, incl_apply, ← hc, ← hd]
      simp [γ, tZ]
      field_simp
      ring
    have hg : g = (g * (incl 2 γ)⁻¹) * incl 2 γ := by group
    rw [hg, borel_apply z _ _ _ hb, show incl 2 γ = 1 * incl 2 γ by group, inv_apply z f 1 γ hγ, h1,
      mul_zero]
  · push Not at hcd
    have hc0 : c ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hcd
      have : d = 0 := norm_le_zero_iff.1 hcd
      rw [this, h0] at hdet
      simp at hdet
    have hs : ‖d / c‖ ≤ 1 := by
      rw [norm_div, div_le_one (norm_pos_iff.2 hc0)]; exact hcd
    let sZ : ℤ_[2] := mkZ (d / c) hs
    let γ : SL2Zp 2 := ⟨!![1, sZ; 0, 1], by simp [det_fin_two_of]⟩
    have hγ : γ ∈ K0 := by
      rw [mem_K0]
      simp [γ]
    have hb : g * (incl 2 wZ * incl 2 γ)⁻¹ ∈ OMA.S_mo_321695.Borel 2 := by
      rw [borel_iff, mul_inv_10, ← map_mul, incl_apply, incl_apply, ← hc, ← hd, mulZ_apply,
        mulZ_apply]
      simp [γ, sZ, wZ, Fin.sum_univ_two]
      field_simp
      ring
    have hg : g = (g * (incl 2 wZ * incl 2 γ)⁻¹) * (incl 2 wZ * incl 2 γ) := by group
    rw [hg, borel_apply z _ _ _ hb, inv_apply z f _ γ hγ, hw, mul_zero]


noncomputable def evalMap (z : ℂ) : InvS z →ₗ[ℂ] (Fin 2 → ℂ) where
  toFun f := ![(f : V 2 z).1 1, (f : V 2 z).1 (incl 2 wZ)]
  map_add' f g := by
    ext i; fin_cases i <;> rfl
  map_smul' c f := by
    ext i; fin_cases i <;> rfl

lemma evalMap_inj (z : ℂ) : Function.Injective (evalMap z) := by
  intro f₁ f₂ h
  have e0 : (f₁ : V 2 z).1 1 = (f₂ : V 2 z).1 1 := congrFun h 0
  have e1 : (f₁ : V 2 z).1 (incl 2 wZ) = (f₂ : V 2 z).1 (incl 2 wZ) := congrFun h 1
  have h1 : ((f₁ - f₂ : InvS z) : V 2 z).1 1 = 0 := by
    show (f₁ : V 2 z).1 1 - (f₂ : V 2 z).1 1 = 0
    rw [e0, sub_self]
  have hw : ((f₁ - f₂ : InvS z) : V 2 z).1 (incl 2 wZ) = 0 := by
    show (f₁ : V 2 z).1 (incl 2 wZ) - (f₂ : V 2 z).1 (incl 2 wZ) = 0
    rw [e1, sub_self]
  apply Subtype.ext
  apply Subtype.ext
  funext g
  have := vanish z (f₁ - f₂) h1 hw g
  exact sub_eq_zero.1 this

lemma rank_le_two (z : ℂ) : Module.rank ℂ (InvS z) ≤ 2 := by
  have := LinearMap.rank_le_of_injective (evalMap z) (evalMap_inj z)
  rw [rank_fin_fun] at this
  exact_mod_cast this

end OMA.W3017

open OMA.W3017 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321695.main) := by
  intro h
  have hI : Complex.I ≠ -1 := by
    intro hc
    have := congrArg Complex.im hc
    simp at this
  have e := h 2 Complex.I (Or.inl ⟨by simp, hI⟩) K0 K0fin
  have h1 := rank_le_two Complex.I
  have h2 := K0_index
  rw [e] at h1
  have h3 : ((3 : ℕ) : Cardinal.{0}) ≤ ((2 : ℕ) : Cardinal.{0}) :=
    le_trans (Nat.cast_le.2 h2) (by exact_mod_cast h1)
  rw [Nat.cast_le] at h3
  omega

