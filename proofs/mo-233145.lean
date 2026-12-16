import OMAStatements.S_mo_233145
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Defs

-- Problem: Chevalley property for Tannakian categories (MathOverflow 233145)
-- Disproof over ZMod 2 using the 2-dimensional defining representation of GL(2, ZMod 2) ≅ S₃.

namespace OMA.P_mo_233145

open OMA.S_mo_233145

private abbrev F2 := ZMod 2
private abbrev V2 := Fin 2 → F2
private abbrev G2 := Matrix.GeneralLinearGroup (Fin 2) F2

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def e0 : V2 := ![1, 0]
private def e1 : V2 := ![0, 1]

private def ρ2 : G2 →* (V2 →ₗ[F2] V2) where
  toFun g := Matrix.mulVecLin g.val
  map_one' := by
    ext v i
    simp
  map_mul' g h := by
    ext v i
    simp

private def cMat : Matrix (Fin 2) (Fin 2) F2 := !![0, 1; 1, 1]
private def cInvMat : Matrix (Fin 2) (Fin 2) F2 := !![1, 1; 1, 0]

private def cElem : G2 :=
  ⟨cMat, cInvMat, by decide, by decide⟩

private def tMat : Matrix (Fin 2) (Fin 2) F2 := !![0, 1; 1, 0]

private def tElem : G2 :=
  ⟨tMat, tMat, by decide, by decide⟩

private lemma c_e0 : ρ2 cElem e0 = e1 := by decide
private lemma c_e1 : ρ2 cElem e1 = ![1, 1] := by decide
private lemma c_e01 : ρ2 cElem ![1, 1] = e0 := by decide

private lemma t_e0 : ρ2 tElem e0 = e1 := by decide
private lemma t_e1 : ρ2 tElem e1 = e0 := by decide

private lemma f2_cases : ∀ x : F2, x = 0 ∨ x = 1 := by decide

private lemma v2_cases (v : V2) :
    v = 0 ∨ v = e0 ∨ v = e1 ∨ v = ![1, 1] := by
  have h0 : v 0 = 0 ∨ v 0 = 1 := f2_cases (v 0)
  have h1 : v 1 = 0 ∨ v 1 = 1 := f2_cases (v 1)
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [e1, h0, h1]
  · right; left; ext i; fin_cases i <;> simp [e0, h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]

private lemma isSimple_ρ2 : IsSimpleRep F2 G2 V2 ρ2 := by
  refine ⟨⟨e0, 0, by decide⟩, ?_⟩
  intro W hW
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  · right
    rw [Submodule.eq_top_iff']
    have hne : ∃ v ∈ W, v ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext v
      simp only [Submodule.mem_bot]
      exact ⟨fun hv => h v hv, fun hv => hv ▸ W.zero_mem⟩
    rcases hne with ⟨v, hvW, hv0⟩
    have he0 : e0 ∈ W := by
      rcases v2_cases v with rfl | rfl | rfl | rfl
      · exact absurd rfl hv0
      · exact hvW
      · have h1 : ![1, 1] ∈ W := c_e1 ▸ hW cElem e1 hvW
        exact c_e01 ▸ hW cElem ![1, 1] h1
      · exact c_e01 ▸ hW cElem ![1, 1] hvW
    have he1 : e1 ∈ W := c_e0 ▸ hW cElem e0 he0
    have he01 : ![1, 1] ∈ W := c_e1 ▸ hW cElem e1 he1
    intro x
    rcases v2_cases x with rfl | rfl | rfl | rfl
    · exact W.zero_mem
    · exact he0
    · exact he1
    · exact he01

private noncomputable def wVec : TensorProduct F2 V2 V2 :=
  TensorProduct.tmul F2 e0 e1 + TensorProduct.tmul F2 e1 e0

private lemma tmul_self_add_self (x : TensorProduct F2 V2 V2) : x + x = 0 := by
  have h : (2 : F2) • x = 0 := by
    have h2 : (2 : F2) = 0 := by decide
    rw [h2, zero_smul]
  rwa [two_smul] at h

private lemma det_eq_one_of_gl (g : G2) : Matrix.det g.val = 1 := by
  have h : Matrix.det g.val * Matrix.det g.inv = 1 := by
    rw [← Matrix.det_mul, g.val_inv, Matrix.det_one]
  have hd : Matrix.det g.val = 0 ∨ Matrix.det g.val = 1 := f2_cases (Matrix.det g.val)
  rcases hd with hd | hd
  · rw [hd, zero_mul] at h
    exact absurd h (by decide)
  · exact hd

private lemma ρ2_e0 (g : G2) : ρ2 g e0 = g.val 0 0 • e0 + g.val 1 0 • e1 := by
  ext i
  fin_cases i <;> simp [ρ2, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma ρ2_e1 (g : G2) : ρ2 g e1 = g.val 0 1 • e0 + g.val 1 1 • e1 := by
  ext i
  fin_cases i <;> simp [ρ2, e0, e1, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private lemma tensorRep_wVec (g : G2) :
    tensorRep F2 G2 V2 V2 ρ2 ρ2 g wVec = wVec := by
  set a := g.val 0 0
  set b := g.val 0 1
  set c := g.val 1 0
  set d := g.val 1 1
  have hdet : a * d + b * c = 1 := by
    have hd := det_eq_one_of_gl g
    rw [Matrix.det_fin_two] at hd
    have hsub : ∀ x y : F2, x - y = x + y := by decide
    rwa [hsub] at hd
  have hchar : ∀ (x : F2) (t : TensorProduct F2 V2 V2), x • t + x • t = 0 := fun x t =>
    tmul_self_add_self (x • t)
  simp only [tensorRep, MonoidHom.coe_mk, OneHom.coe_mk, wVec, map_add, TensorProduct.map_tmul,
    ρ2_e0, ρ2_e1, TensorProduct.add_tmul, TensorProduct.tmul_add,
    TensorProduct.tmul_smul, smul_add, TensorProduct.smul_tmul', smul_smul]
  have h1 : (b * a) • TensorProduct.tmul F2 e0 e0 + (a * b) • TensorProduct.tmul F2 e0 e0 = 0 := by
    rw [mul_comm b a]
    exact hchar (a * b) _
  have h4 : (d * c) • TensorProduct.tmul F2 e1 e1 + (c * d) • TensorProduct.tmul F2 e1 e1 = 0 := by
    rw [mul_comm d c]
    exact hchar (c * d) _
  have h2 : (d * a) • TensorProduct.tmul F2 e0 e1 + (c * b) • TensorProduct.tmul F2 e0 e1 =
      TensorProduct.tmul F2 e0 e1 := by
    rw [← add_smul, mul_comm d a, mul_comm c b, hdet, one_smul]
  have h3 : (b * c) • TensorProduct.tmul F2 e1 e0 + (a * d) • TensorProduct.tmul F2 e1 e0 =
      TensorProduct.tmul F2 e1 e0 := by
    rw [← add_smul, add_comm (b * c) (a * d), hdet, one_smul]
  calc
    (b * a) • TensorProduct.tmul F2 e0 e0 + (b * c) • TensorProduct.tmul F2 e1 e0 +
      ((d * a) • TensorProduct.tmul F2 e0 e1 + (d * c) • TensorProduct.tmul F2 e1 e1) +
      ((a * b) • TensorProduct.tmul F2 e0 e0 + (a * d) • TensorProduct.tmul F2 e1 e0 +
        ((c * b) • TensorProduct.tmul F2 e0 e1 + (c * d) • TensorProduct.tmul F2 e1 e1))
      = ((b * a) • TensorProduct.tmul F2 e0 e0 + (a * b) • TensorProduct.tmul F2 e0 e0) +
        ((d * a) • TensorProduct.tmul F2 e0 e1 + (c * b) • TensorProduct.tmul F2 e0 e1) +
        ((b * c) • TensorProduct.tmul F2 e1 e0 + (a * d) • TensorProduct.tmul F2 e1 e0) +
        ((d * c) • TensorProduct.tmul F2 e1 e1 + (c * d) • TensorProduct.tmul F2 e1 e1) := by
        abel
    _ = 0 + TensorProduct.tmul F2 e0 e1 + TensorProduct.tmul F2 e1 e0 + 0 := by
        rw [h1, h2, h3, h4]
    _ = TensorProduct.tmul F2 e0 e1 + TensorProduct.tmul F2 e1 e0 := by
        abel

private lemma wVec_ne_zero : wVec ≠ 0 := by
  let B : V2 →ₗ[F2] V2 →ₗ[F2] F2 :=
    LinearMap.mk₂ F2 (fun x y => x 0 * y 1)
      (fun x₁ x₂ y => by simp [add_mul])
      (fun c x y => by simp [mul_assoc])
      (fun x y₁ y₂ => by simp [mul_add])
      (fun c x y => by simp [mul_left_comm])
  intro h
  have h1 : TensorProduct.lift B wVec = 0 := by rw [h, map_zero]
  have h2 : TensorProduct.lift B wVec = 1 := by
    simp [wVec, B, e0, e1]
  rw [h2] at h1
  exact absurd h1 (by decide)

end OMA.P_mo_233145

open OMA.S_mo_233145 OMA.P_mo_233145 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_233145.main) := by
  intro hmain
  have hss := hmain F2 G2 V2 ρ2 isSimple_ρ2
  let W : Submodule F2 (TensorProduct F2 V2 V2) := Submodule.span F2 {wVec}
  have hW_inv : IsInvariant F2 G2 (TensorProduct F2 V2 V2) (tensorRep F2 G2 V2 V2 ρ2 ρ2) W := by
    intro g v hv
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨α, rfl⟩
    exact ⟨α, by rw [map_smul, tensorRep_wVec]⟩
  rcases hss W hW_inv with ⟨U, hU_inv, hcompl⟩
  have hmem : TensorProduct.tmul F2 e0 e1 ∈ W ⊔ U := by
    rw [hcompl.sup_eq_top]
    trivial
  rw [Submodule.mem_sup] at hmem
  rcases hmem with ⟨w', hw', u, hu, hwu⟩
  rw [Submodule.mem_span_singleton] at hw'
  rcases hw' with ⟨α, rfl⟩
  have hu_eq : u = TensorProduct.tmul F2 e0 e1 + α • wVec := by
    have h1 : α • wVec + (α • wVec + u) = α • wVec + TensorProduct.tmul F2 e0 e1 := by
      rw [hwu]
    rw [← add_assoc, tmul_self_add_self, zero_add, add_comm] at h1
    exact h1
  have htu : tensorRep F2 G2 V2 V2 ρ2 ρ2 tElem u ∈ U := hU_inv tElem u hu
  have htu_eq : tensorRep F2 G2 V2 V2 ρ2 ρ2 tElem u =
      TensorProduct.tmul F2 e1 e0 + α • wVec := by
    rw [hu_eq, map_add, map_smul, tensorRep_wVec]
    simp [tensorRep, t_e0, t_e1]
  have hw_in_U : wVec ∈ U := by
    have hsum : u + tensorRep F2 G2 V2 V2 ρ2 ρ2 tElem u ∈ U := U.add_mem hu htu
    rw [htu_eq, hu_eq] at hsum
    have hsimp : (TensorProduct.tmul F2 e0 e1 + α • wVec) +
        (TensorProduct.tmul F2 e1 e0 + α • wVec) = wVec := by
      calc
        (TensorProduct.tmul F2 e0 e1 + α • wVec) + (TensorProduct.tmul F2 e1 e0 + α • wVec)
          = (TensorProduct.tmul F2 e0 e1 + TensorProduct.tmul F2 e1 e0) +
              (α • wVec + α • wVec) := by abel
        _ = wVec + 0 := by rw [tmul_self_add_self]; rfl
        _ = wVec := add_zero _
    rwa [hsimp] at hsum
  have hw_in_W : wVec ∈ W := Submodule.subset_span (Set.mem_singleton wVec)
  have hw_bot : wVec ∈ W ⊓ U := ⟨hw_in_W, hw_in_U⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hw_bot
  exact wVec_ne_zero hw_bot
