import OMAStatements.S_mo_281435

open scoped TensorProduct
open Polynomial OMA.S_mo_281435

namespace Counterexample

private theorem obstruction (k A : Type) [Field k] [Field A] [Algebra k A]
    [FiniteDimensional k A] [CharP k 2] (t : k) (ht : ∀ b : k, b ^ 2 ≠ t)
    (x : A) (hx : x ^ 2 = algebraMap k A t)
    (h : type_of% @OMA.S_mo_281435.main) : False := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one k (one_ne_zero : (1 : A) ≠ 0)
  have form : HasFrobeniusForm k A := by
    refine ⟨f, fun a ha => ?_⟩
    by_contra hn
    have e := ha a⁻¹
    rw [mul_inv_cancel₀ hn, hf] at e
    exact one_ne_zero e
  have hj := h k A A form form
  have hb : (⊥ : Ideal A).jacobson = ⊥ := Ideal.jacobson_eq_self_of_isMaximal
  rw [hb, Ideal.map_bot, Ideal.map_bot, sup_bot_eq] at hj
  letI : CharP (A ⊗[k] A) 2 :=
    charP_of_injective_ringHom (algebraMap k (A ⊗[k] A)).injective 2
  have hz : (x ⊗ₜ[k] (1 : A) - (1 : A) ⊗ₜ[k] x) ∈ (⊥ : Ideal (A ⊗[k] A)).jacobson := by
    apply Ideal.radical_le_jacobson
    refine ⟨2, ?_⟩
    rw [Ideal.mem_bot, sub_pow_char, Algebra.TensorProduct.tmul_pow,
      Algebra.TensorProduct.tmul_pow, one_pow, hx,
      Algebra.TensorProduct.tmul_one_eq_one_tmul, sub_self]
  rw [hj, Ideal.mem_bot, sub_eq_zero] at hz
  have he := congrArg (fun z => TensorProduct.lid k A (f.rTensor A z)) hz
  have he' : algebraMap k A (f x) = x := by
    simpa [hf, Algebra.smul_def] using he
  apply ht (f x)
  apply (algebraMap k A).injective
  rw [map_pow, he', hx]

end Counterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_281435.main) := by
  intro h
  let k := RatFunc (ZMod 2)
  let t : k := RatFunc.X
  have ht : ∀ b : k, b ^ 2 ≠ t := by
    intro b hb
    have hn : b ≠ 0 := by
      intro e
      exact RatFunc.X_ne_zero (show t = 0 by rw [← hb, e, zero_pow (by decide : 2 ≠ 0)])
    have hd := congrArg RatFunc.intDegree hb
    rw [pow_two, RatFunc.intDegree_mul hn hn, show RatFunc.intDegree t = 1 from
      RatFunc.intDegree_X] at hd
    omega
  let p : k[X] := X ^ 2 - C t
  letI : Fact (Irreducible p) := ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two ht⟩
  letI : FiniteDimensional k (AdjoinRoot p) :=
    Module.Finite.of_basis (AdjoinRoot.powerBasis (Fact.out : Irreducible p).ne_zero).basis
  exact Counterexample.obstruction k (AdjoinRoot p) t ht (AdjoinRoot.root p)
    (root_X_pow_sub_C_pow 2 t) h
