import OMAStatements.S_mo_281435

open scoped TensorProduct
open Polynomial
open OMA.S_mo_281435

namespace OMA.P_mo_281435

abbrev K := RatFunc (ZMod 2)

lemma no_square (a : K) : a ^ 2 ≠ RatFunc.X := by
  intro ha
  have hn : a ≠ 0 := by
    intro hz
    subst a
    exact RatFunc.X_ne_zero (by simpa using ha.symm)
  have hd := congrArg RatFunc.intDegree ha
  rw [pow_two, RatFunc.intDegree_mul hn hn, RatFunc.intDegree_X] at hd
  omega

noncomputable abbrev f : K[X] := X ^ 2 - C RatFunc.X

lemma f_monic : f.Monic :=
  monic_X_pow_sub_C _ (by decide)

local instance : Fact (Irreducible f) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two no_square⟩

noncomputable abbrev L := AdjoinRoot f

local instance : FiniteDimensional K L := f_monic.finite_adjoinRoot

noncomputable abbrev root : L := AdjoinRoot.root f

lemma root_sq : root ^ 2 = algebraMap K L RatFunc.X :=
  root_X_pow_sub_C_pow 2 RatFunc.X

lemma field_hasForm (k F : Type) [Field k] [Field F] [Algebra k F] :
    HasFrobeniusForm k F := by
  obtain ⟨ε, hε⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : F) ≠ 0)
  refine ⟨ε, fun a ha => ?_⟩
  by_contra hn
  have h := ha a⁻¹
  rw [mul_inv_cancel₀ hn, hε] at h
  exact one_ne_zero h

lemma difference_ne_zero :
    Algebra.TensorProduct.includeLeftSubRight K L root ≠ 0 := by
  intro hz
  obtain ⟨a, ha⟩ := (Algebra.IsEffective.of_faithfullyFlat K L root).mp hz
  change algebraMap K L a = root at ha
  apply no_square a
  apply (algebraMap K L).injective
  rw [map_pow, ha, root_sq]

lemma difference_sq :
    (Algebra.TensorProduct.includeLeftSubRight K L root) ^ 2 = 0 := by
  letI : CharP K 2 := charP_of_injective_ringHom RatFunc.C_injective 2
  letI : CharP (L ⊗[K] L) 2 :=
    charP_of_injective_algebraMap (algebraMap K (L ⊗[K] L)).injective 2
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let l : L →ₐ[K] L ⊗[K] L := Algebra.TensorProduct.includeLeft
  let r : L →ₐ[K] L ⊗[K] L := Algebra.TensorProduct.includeRight
  change (l root - r root) ^ 2 = 0
  rw [sub_pow_char (p := 2), ← map_pow, ← map_pow, root_sq, l.commutes, r.commutes, sub_self]

lemma radical_ne_bot : (⊥ : Ideal (L ⊗[K] L)).jacobson ≠ ⊥ := by
  intro h
  have hm : Algebra.TensorProduct.includeLeftSubRight K L root ∈
      (⊥ : Ideal (L ⊗[K] L)).jacobson :=
    Ideal.radical_le_jacobson (Ideal.mem_radical_iff.mpr ⟨2, Ideal.mem_bot.mpr difference_sq⟩)
  rw [h, Ideal.mem_bot] at hm
  exact difference_ne_zero hm

lemma counterexample :
    ¬ (type_of% @OMA.S_mo_281435.main) := by
  intro h
  have hJ : (⊥ : Ideal L).jacobson = ⊥ := by
    letI : (⊥ : Ideal L).IsMaximal := Ideal.bot_isMaximal
    exact Ideal.jacobson_eq_self_of_isMaximal
  have he := h K L L (field_hasForm K L) (field_hasForm K L)
  rw [hJ, Ideal.map_bot, Ideal.map_bot, sup_bot_eq] at he
  exact radical_ne_bot he

end OMA.P_mo_281435

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281435.main) :=
  OMA.P_mo_281435.counterexample
