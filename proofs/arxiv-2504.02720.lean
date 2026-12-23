import OMAStatements.S_arxiv_2504_02720
import Mathlib

open groupCohomology

open OMA.S_arxiv_2504_02720 in
def OMA_2504_02720_homEquiv : (Additive G →+ ZMod 2) ≃ ZMod 2 where
  toFun f := f (Additive.ofMul (Multiplicative.ofAdd 1))
  invFun a := (AddMonoidHom.mulRight a).comp
    (AddEquiv.additiveMultiplicative (ZMod 2)).toAddMonoidHom
  left_inv f := by
    refine AddMonoidHom.ext fun x => ?_
    obtain ⟨y, rfl⟩ : ∃ y : ZMod 2, Additive.ofMul (Multiplicative.ofAdd y) = x := ⟨_, rfl⟩
    rcases (by decide : ∀ y : ZMod 2, y = 0 ∨ y = 1) y with h | h <;> subst h
    · have : (Additive.ofMul (Multiplicative.ofAdd (0 : ZMod 2)) : Additive G) = 0 := rfl
      rw [this, map_zero, map_zero]
    · show (1 : ZMod 2) * _ = _
      simp
  right_inv a := by
    show (1 : ZMod 2) * a = a
    simp

open OMA.S_arxiv_2504_02720 in
theorem OMA_2504_02720_part1 : Nat.card (H1 (Rep.trivial (ZMod 2) G (ZMod 2))) = 2 := by
  rw [Nat.card_congr (H1IsoOfIsTrivial (Rep.trivial (ZMod 2) G (ZMod 2))).toLinearEquiv.toEquiv]
  rw [Nat.card_congr OMA_2504_02720_homEquiv]
  simp

open OMA.S_arxiv_2504_02720 in
theorem OMA_2504_02720_part2 : Subsingleton (H1 (Rep.leftRegular (ZMod 2) G)) := by
  refine subsingleton_of_forall_eq 0 fun x => ?_
  induction x using H1_induction_on with
  | h c =>
  rw [H1π_eq_zero_iff]
  obtain ⟨f, hf⟩ := c
  rw [cocycles₁.coe_mk]
  rw [mem_cocycles₁_iff] at hf
  set σ : G := Multiplicative.ofAdd 1
  have hG : ∀ g : G, g = 1 ∨ g = σ := by decide
  have hσσ : σ * σ = 1 := by decide
  have hσi : σ⁻¹ = σ := by decide
  have h1 : f 1 = 0 := by
    have := hf 1 1
    rw [one_mul, map_one, Module.End.one_apply] at this
    simpa using this
  have hc := hf σ σ
  rw [hσσ, h1] at hc
  have hσ1 : σ ≠ 1 := by decide
  have key : ∀ a b : ZMod 2, 0 = a + b → a = b := by decide
  have key2 : ∀ a : ZMod 2, 0 - a = a := by decide
  set v : MonoidAlgebra (ZMod 2) G := f σ with hv
  have hab : v.coeff σ = v.coeff 1 := by
    have := congrArg (fun w : MonoidAlgebra (ZMod 2) G => w.coeff 1) hc
    simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at this
    rw [Representation.coeff_ofMulAction, hσi, smul_eq_mul, mul_one,
      MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
    exact key _ _ this
  refine ⟨MonoidAlgebra.single 1 (v.coeff 1), ?_⟩
  funext g
  rw [d₀₁_hom_apply]
  rcases hG g with rfl | rfl
  · rw [map_one, Module.End.one_apply, sub_self, h1]
  · rw [← hv]
    apply MonoidAlgebra.coeff_injective
    ext p
    rw [MonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply]
    change (Representation.ofMulAction (ZMod 2) G G σ _).coeff p - _ = _
    rw [Representation.coeff_ofMulAction, hσi, smul_eq_mul, MonoidAlgebra.coeff_single]
    rcases hG p with rfl | rfl
    · simp only [mul_one, Finsupp.single_apply, if_neg hσ1.symm, if_true, key2]
    · simp only [hσσ, Finsupp.single_apply, if_neg hσ1.symm, if_true, sub_zero, hab]

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_02720.main :=
  ⟨OMA_2504_02720_part1, OMA_2504_02720_part2⟩
