import OMAStatements.S_mo_194573
import Mathlib

namespace OMA.S_mo_194573_Proof

open OMA.S_mo_194573
open Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

abbrev F8 : Type := GaloisField 2 3
abbrev SL2F8 : Type := Matrix.SpecialLinearGroup (Fin 2) F8
abbrev PSL2F8 : Type := Matrix.ProjectiveSpecialLinearGroup (Fin 2) F8

noncomputable instance instFintypeF8 : Fintype F8 := Fintype.ofFinite _

private lemma card_F8 : Nat.card F8 = 8 := by
  rw [GaloisField.card 2 3 (by norm_num)]
  norm_num

private lemma two_eq_zero_F8 : (2 : F8) = 0 := by
  have hchar : CharP F8 2 := inferInstance
  simpa using CharP.cast_eq_zero F8 2

private lemma neg_eq_self_F8 (a : F8) : -a = a := by
  have h : (2 : F8) * a = 0 := by rw [two_eq_zero_F8, zero_mul]
  have h2 : a + a = 0 := by simpa [two_mul] using h
  exact eq_neg_of_add_eq_zero_left h2 |>.symm

private def mkSL2 (a b c d : F8) (h : a * d - b * c = 1) : SL2F8 :=
  ⟨!![a, b; c, d], by rw [Matrix.det_fin_two]; exact h⟩

private lemma sl2_det_eq (A : SL2F8) : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by
  have h := A.2
  rw [Matrix.det_fin_two] at h
  exact h

private lemma center_SL2F8_eq_bot : Subgroup.center SL2F8 = ⊥ := by
  rw [eq_bot_iff]
  intro A hA
  rw [Subgroup.mem_center_iff] at hA
  let E12 : SL2F8 := mkSL2 1 1 0 1 (by ring)
  let E21 : SL2F8 := mkSL2 1 0 1 1 (by ring)
  have h12 := congr_arg (fun X : SL2F8 => X.1) (hA E12)
  have h21 := congr_arg (fun X : SL2F8 => X.1) (hA E21)
  have c1 : A.1 1 0 = 0 := by
    have := congr_fun (congr_fun h12 0) 0
    change (E12.1 * A.1) 0 0 = (A.1 * E12.1) 0 0 at this
    simp [E12, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have c2 : A.1 0 0 = A.1 1 1 := by
    have := congr_fun (congr_fun h12 0) 1
    change (E12.1 * A.1) 0 1 = (A.1 * E12.1) 0 1 at this
    simp [E12, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at this
    linear_combination -this
  have c3 : A.1 0 1 = 0 := by
    have := congr_fun (congr_fun h21 0) 0
    change (E21.1 * A.1) 0 0 = (A.1 * E21.1) 0 0 at this
    simp [E21, mkSL2, Matrix.mul_apply, Fin.sum_univ_two] at this
    exact this
  have hdet := sl2_det_eq A
  rw [c1, c3, ← c2] at hdet
  have hsq : (A.1 0 0 - 1) ^ 2 = 0 := by
    calc (A.1 0 0 - 1) ^ 2 = A.1 0 0 * A.1 0 0 - (2 : F8) * A.1 0 0 + 1 := by ring
      _ = 1 - 0 * A.1 0 0 + 1 := by rw [two_eq_zero_F8]; linear_combination hdet
      _ = (2 : F8) := by ring
      _ = 0 := two_eq_zero_F8
  have ha00 : A.1 0 0 = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  rw [Subgroup.mem_bot]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha00, ← c2, c1, c3]

private lemma simple_PSL2F8 : IsSimpleGroup PSL2F8 := by
  apply Matrix.ProjectiveSpecialLinearGroup.rank_two_simple
  rw [card_F8]
  norm_num

private lemma simple_SL2F8 : IsSimpleGroup SL2F8 := by
  have := simple_PSL2F8
  have hc := center_SL2F8_eq_bot
  let φ : SL2F8 →* PSL2F8 := QuotientGroup.mk' (Subgroup.center SL2F8)
  have hbij : Function.Bijective φ := by
    refine ⟨(MonoidHom.ker_eq_bot_iff φ).mp (by simp [φ, hc]), QuotientGroup.mk'_surjective _⟩
  exact (MulEquiv.ofBijective φ hbij).isSimpleGroup

private lemma almostSimple_SL2F8 : IsAlmostSimple SL2F8 := by
  have := simple_SL2F8
  refine ⟨⊤, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro hbot
    let E12 : SL2F8 := mkSL2 1 1 0 1 (by ring)
    have hmem : E12 ∈ (⊥ : Subgroup SL2F8) := by rw [← hbot]; trivial
    rw [Subgroup.mem_bot] at hmem
    have h01 := congr_fun (congr_fun (congr_arg Subtype.val hmem) 0) 1
    simp [E12, mkSL2] at h01
  · intro N hN hNne
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal N hN with rfl | rfl
    · exact absurd rfl hNne
    · exact le_rfl
  · exact Subgroup.topEquiv.isSimpleGroup
  · intro hcomm
    let E12 : SL2F8 := mkSL2 1 1 0 1 (by ring)
    let E21 : SL2F8 := mkSL2 1 0 1 1 (by ring)
    have h := congr_arg Subtype.val (hcomm ⟨E12, trivial⟩ ⟨E21, trivial⟩)
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
    change (E12.1 * E21.1) 0 0 = (E21.1 * E12.1) 0 0 at h00
    simp only [E12, E21, mkSL2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h00
    have h21 : (2 : F8) = 1 := by linear_combination h00
    rw [two_eq_zero_F8] at h21
    exact zero_ne_one h21

private noncomputable def xMat : SL2F8 :=
  mkSL2 0 1 1 1 (by
    calc (0 : F8) * 1 - 1 * 1 = -(1 : F8) := by ring
      _ = 1 := neg_eq_self_F8 1)

private lemma orderOf_xMat : orderOf xMat = 3 := by
  have hx3 : xMat ^ 3 = 1 := by
    have h11 : (1 : F8) + 1 = 0 := by linear_combination two_eq_zero_F8
    rw [pow_three]
    ext i j
    change (xMat.1 * (xMat.1 * xMat.1)) i j = (1 : Matrix (Fin 2) (Fin 2) F8) i j
    fin_cases i <;> fin_cases j <;>
      simp [xMat, mkSL2, Matrix.mul_apply, Fin.sum_univ_two, h11]
  have hx1 : xMat ≠ 1 := by
    intro h
    have h00 := congr_fun (congr_fun (congr_arg Subtype.val h) 0) 0
    simp [xMat, mkSL2] at h00
  have hdvd : orderOf xMat ∣ 3 := orderOf_dvd_of_pow_eq_one hx3
  have hne1 : orderOf xMat ≠ 1 := by
    intro h1
    exact hx1 (orderOf_eq_one_iff.mp h1)
  rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
  · exact absurd h1 hne1
  · exact h3

private noncomputable instance instMulActionSL2 : MulAction SL2F8 (Fin 2 → F8) where
  smul A v := A.1 *ᵥ v
  one_smul v := by change (1 : Matrix (Fin 2) (Fin 2) F8) *ᵥ v = v; simp
  mul_smul A B v := by
    change (A.1 * B.1) *ᵥ v = A.1 *ᵥ (B.1 *ᵥ v)
    rw [Matrix.mulVec_mulVec]

private lemma smul_ne_zero (A : SL2F8) {v : Fin 2 → F8} (hv : v ≠ 0) : A • v ≠ 0 := by
  intro h
  have h2 : A⁻¹ • (A • v) = 0 := by rw [h]; change (A⁻¹).1 *ᵥ 0 = 0; simp
  rw [← mul_smul, inv_mul_cancel, one_smul] at h2
  exact hv h2

private lemma no_normal_two_group (P : Subgroup SL2F8) (hP2 : IsPGroup 2 P) (hPne : P ≠ ⊥) :
    xMat ∉ Subgroup.normalizer (P : Set SL2F8) := by
  classical
  intro hx
  let V := {v : Fin 2 → F8 // v ≠ 0}
  let _ : MulAction P V :=
    { smul := fun p v => ⟨p.1 • v.1, smul_ne_zero p.1 v.2⟩
      one_smul := fun v => Subtype.ext (one_smul SL2F8 v.1)
      mul_smul := fun p q v => Subtype.ext (mul_smul p.1 q.1 v.1) }
  have hcardV : Nat.card V = 63 := by
    rw [Nat.card_eq_fintype_card]
    have hcomp := Fintype.card_subtype_compl (fun v : Fin 2 → F8 => v = 0)
    have h0 : Fintype.card {v : Fin 2 → F8 // v = 0} = 1 := Fintype.card_subtype_eq 0
    have hall : Fintype.card (Fin 2 → F8) = 64 := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_eq_nat_card, card_F8]
      norm_num
    have hV : Fintype.card V = 63 := by
      have : Fintype.card {v : Fin 2 → F8 // ¬ v = 0} = 63 := by omega
      exact this
    exact hV
  have hmod := hP2.card_modEq_card_fixedPoints V
  rw [hcardV] at hmod
  have hne_fix : Nonempty (MulAction.fixedPoints P V) := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have h0 : Nat.card (MulAction.fixedPoints P V) = 0 := Nat.card_of_isEmpty
    rw [h0] at hmod
    exact absurd hmod (by decide)
  obtain ⟨⟨⟨v, hv_ne⟩, hv_fix⟩⟩ := hne_fix
  have hv_all : ∀ q ∈ P, q.1 *ᵥ v = v := by
    intro q hq
    have := congr_arg Subtype.val (hv_fix ⟨q, hq⟩)
    exact this
  let w : Fin 2 → F8 := xMat.1 *ᵥ v
  have hw_all : ∀ q ∈ P, q.1 *ᵥ w = w := by
    intro q hq
    have hconj : xMat⁻¹ * q * xMat ∈ P := by
      have hm := (Subgroup.mem_normalizer_iff.mp hx) (xMat⁻¹ * q * xMat)
      have hgroup : xMat * (xMat⁻¹ * q * xMat) * xMat⁻¹ = q := by group
      rw [hgroup] at hm
      exact hm.mpr hq
    have hqv : (xMat⁻¹ * q * xMat) • v = v := hv_all (xMat⁻¹ * q * xMat) hconj
    have hleft : xMat • ((xMat⁻¹ * q * xMat) • v) = xMat • v := congr_arg (xMat • ·) hqv
    have hgx : xMat * (xMat⁻¹ * q * xMat) = q * xMat := by group
    rw [← mul_smul, hgx, mul_smul] at hleft
    exact hleft
  by_cases hdep : ∃ c : F8, w = c • v
  · obtain ⟨c, hc⟩ := hdep
    have h0 : v 1 = c * v 0 := by
      have := congr_fun hc 0
      simpa [w, xMat, mkSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have h1 : v 0 + v 1 = c * v 1 := by
      have := congr_fun hc 1
      simpa [w, xMat, mkSL2, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    have hv0 : v 0 ≠ 0 := by
      intro hv0z
      have hv1z : v 1 = 0 := by rw [h0, hv0z, mul_zero]
      apply hv_ne
      ext i
      fin_cases i <;> assumption
    have hquad : (c ^ 2 + c + 1) * v 0 = 0 := by
      have hsub : c * (c * v 0) = v 0 + c * v 0 := by rw [← h0, h1]
      calc (c ^ 2 + c + 1) * v 0 = c * (c * v 0) + c * v 0 + v 0 := by ring
        _ = (v 0 + c * v 0) + c * v 0 + v 0 := by rw [hsub]
        _ = (2 : F8) * (v 0 + c * v 0) := by ring
        _ = 0 := by rw [two_eq_zero_F8, zero_mul]
    have hc2 : c ^ 2 + c + 1 = 0 := (mul_eq_zero.mp hquad).resolve_right hv0
    have hc3 : c ^ 3 = 1 := by
      have : c ^ 3 - 1 = 0 := by
        calc c ^ 3 - 1 = (c - 1) * (c ^ 2 + c + 1) := by ring
          _ = 0 := by rw [hc2, mul_zero]
      exact sub_eq_zero.mp this
    have hc_ne : c ≠ 0 := by
      intro hcz
      rw [hcz] at hc3
      norm_num at hc3
    let u : F8ˣ := Units.mk0 c hc_ne
    have hu7 : u ^ 7 = 1 := by
      have hcardU : Fintype.card F8ˣ = 7 := by
        rw [Fintype.card_units, Fintype.card_eq_nat_card, card_F8]
      rw [← hcardU]
      exact pow_card_eq_one
    have hc7 : c ^ 7 = 1 := congr_arg Units.val hu7
    have hc1 : c = 1 := by
      calc c = c * (c ^ 3) ^ 2 := by rw [hc3]; ring
        _ = c ^ 7 := by ring
        _ = 1 := hc7
    rw [hc1] at hc2
    have h3 : (1 : F8) = 0 := by
      calc (1 : F8) = (2 : F8) + 1 := by rw [two_eq_zero_F8, zero_add]
        _ = 1 ^ 2 + 1 + 1 := by ring
        _ = 0 := hc2
    exact one_ne_zero h3
  · have hdet : v 0 * w 1 - v 1 * w 0 ≠ 0 := by
      intro hd
      apply hdep
      by_cases hv0 : v 0 = 0
      · have hv1 : v 1 ≠ 0 := by
          intro hv1z
          apply hv_ne
          ext i
          fin_cases i <;> assumption
        have hw0 : w 0 = 0 := by
          rw [hv0, zero_mul, zero_sub] at hd
          have : v 1 * w 0 = 0 := neg_eq_zero.mp hd
          exact (mul_eq_zero.mp this).resolve_left hv1
        refine ⟨w 1 * (v 1)⁻¹, ?_⟩
        ext i
        fin_cases i
        · simp [hv0, hw0]
        · simp [mul_assoc, inv_mul_cancel₀ hv1]
      · refine ⟨w 0 * (v 0)⁻¹, ?_⟩
        ext i
        fin_cases i
        · simp [mul_assoc, inv_mul_cancel₀ hv0]
        · have hmul : v 0 * w 1 = v 1 * w 0 := sub_eq_zero.mp hd
          calc w 1 = (v 0)⁻¹ * (v 0 * w 1) := by rw [← mul_assoc, inv_mul_cancel₀ hv0, one_mul]
            _ = (v 0)⁻¹ * (v 1 * w 0) := by rw [hmul]
            _ = (w 0 * (v 0)⁻¹) * v 1 := by ring
    have hne_bot : ∃ q : SL2F8, q ∈ P ∧ q ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hPne
      rw [eq_bot_iff]
      intro q hq
      exact hall q hq
    obtain ⟨q, hqP, hq1⟩ := hne_bot
    have hq_fix : ∀ u : Fin 2 → F8, q.1 *ᵥ u = u := by
      intro u
      let d := v 0 * w 1 - v 1 * w 0
      let a := (u 0 * w 1 - u 1 * w 0) * d⁻¹
      let b := (v 0 * u 1 - v 1 * u 0) * d⁻¹
      have hu : u = a • v + b • w := by
        ext i
        fin_cases i
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
          have hd : d ≠ 0 := hdet
          calc u 0 = ((u 0 * w 1 - u 1 * w 0) * v 0 + (v 0 * u 1 - v 1 * u 0) * w 0) * d⁻¹ := by
                have hnum : (u 0 * w 1 - u 1 * w 0) * v 0 + (v 0 * u 1 - v 1 * u 0) * w 0 =
                    u 0 * d := by dsimp [d]; ring
                rw [hnum, mul_assoc, mul_inv_cancel₀ hd, mul_one]
            _ = (u 0 * w 1 - u 1 * w 0) * d⁻¹ * v 0 + (v 0 * u 1 - v 1 * u 0) * d⁻¹ * w 0 := by ring
        · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, a, b]
          have hd : d ≠ 0 := hdet
          calc u 1 = ((u 0 * w 1 - u 1 * w 0) * v 1 + (v 0 * u 1 - v 1 * u 0) * w 1) * d⁻¹ := by
                have hnum : (u 0 * w 1 - u 1 * w 0) * v 1 + (v 0 * u 1 - v 1 * u 0) * w 1 =
                    u 1 * d := by dsimp [d]; ring
                rw [hnum, mul_assoc, mul_inv_cancel₀ hd, mul_one]
            _ = (u 0 * w 1 - u 1 * w 0) * d⁻¹ * v 1 + (v 0 * u 1 - v 1 * u 0) * d⁻¹ * w 1 := by ring
      rw [hu, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        hv_all q hqP, hw_all q hqP]
    apply hq1
    ext i j
    fin_cases i <;> fin_cases j
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hq_fix (Pi.single 0 1)) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hq_fix (Pi.single 1 1)) 0
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hq_fix (Pi.single 0 1)) 1
    · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congr_fun (hq_fix (Pi.single 1 1)) 1

end OMA.S_mo_194573_Proof

theorem OMA.solution : type_of% @OMA.S_mo_194573.main := by
  refine ⟨OMA.S_mo_194573_Proof.SL2F8, inferInstance, inferInstance,
    OMA.S_mo_194573_Proof.almostSimple_SL2F8, OMA.S_mo_194573_Proof.xMat,
    OMA.S_mo_194573_Proof.orderOf_xMat, OMA.S_mo_194573_Proof.no_normal_two_group⟩
