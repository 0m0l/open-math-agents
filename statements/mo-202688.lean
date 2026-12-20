import Mathlib.Algebra.DualNumber
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Global dimension of graded Lie algebra

Source: https://mathoverflow.net/questions/202688

As shown in the answer (score 2), for a one-dimensional abelian graded Lie algebra `L = k·x`
with `deg(x) = 1` (in `char k ≠ 2`), its universal enveloping algebra is the exterior algebra
`Λ(x) = k[x]/(x²) ≅ DualNumber k`. The trivial `DualNumber k`-module `k` (on which `ε` acts
by `0`) admits the periodic free resolution
  `⋯ --(·ε)--> DualNumber k --(·ε)--> DualNumber k --(fst)--> k → 0`
which is exact at every term; applying `Hom_{DualNumber k}(-, k)` produces a cochain complex
with identically zero differentials and every term linearly equivalent to `k` (hence nonzero
in every degree `n : ℕ`, giving `Ext^n(k, k) ≅ k ≠ 0` and infinite global dimension), and the
augmentation `DualNumber k →ₗ[DualNumber k] k` has no `DualNumber k`-linear section.
-/

namespace OMA.S_mo_202688

/-- The trivial `DualNumber k`-module structure on `k`, where `(a + b ε) • c = a * c`. -/
structure TrivialMod (k : Type) where
  val : k

instance instAddCommGroupTrivialMod (k : Type) [Field k] : AddCommGroup (TrivialMod k) where
  add x y := ⟨x.val + y.val⟩
  zero := ⟨0⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  add_assoc x y z := congrArg TrivialMod.mk (add_assoc x.val y.val z.val)
  zero_add x := congrArg TrivialMod.mk (zero_add x.val)
  add_zero x := congrArg TrivialMod.mk (add_zero x.val)
  add_comm x y := congrArg TrivialMod.mk (add_comm x.val y.val)
  neg_add_cancel x := congrArg TrivialMod.mk (neg_add_cancel x.val)
  sub_eq_add_neg x y := congrArg TrivialMod.mk (sub_eq_add_neg x.val y.val)
  nsmul n x := ⟨n • x.val⟩
  nsmul_zero x := congrArg TrivialMod.mk (zero_nsmul x.val)
  nsmul_succ n x := congrArg TrivialMod.mk (succ_nsmul x.val n)
  zsmul z x := ⟨z • x.val⟩
  zsmul_zero' x := congrArg TrivialMod.mk (zero_zsmul x.val)
  zsmul_succ' n x := congrArg TrivialMod.mk (add_one_zsmul x.val n)
  zsmul_neg' n x := congrArg TrivialMod.mk (by
    change Int.negSucc n • x.val = -((n.succ : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])

instance instModuleTrivialMod (k : Type) [Field k] : Module (DualNumber k) (TrivialMod k) where
  smul r x := ⟨r.fst * x.val⟩
  one_smul x := congrArg TrivialMod.mk (one_mul x.val)
  mul_smul r s x := congrArg TrivialMod.mk (mul_assoc r.fst s.fst x.val)
  smul_zero r := congrArg TrivialMod.mk (mul_zero r.fst)
  smul_add r x y := congrArg TrivialMod.mk (mul_add r.fst x.val y.val)
  add_smul r s x := congrArg TrivialMod.mk (add_mul r.fst s.fst x.val)
  zero_smul x := congrArg TrivialMod.mk (zero_mul x.val)

/-- Multiplication by `ε` as a `DualNumber k`-linear endomorphism of `DualNumber k`. -/
def mulEps (k : Type) [Field k] : DualNumber k →ₗ[DualNumber k] DualNumber k where
  toFun z := DualNumber.eps * z
  map_add' x y := mul_add DualNumber.eps x y
  map_smul' r x := by
    change DualNumber.eps * (r * x) = r * (DualNumber.eps * x)
    rw [mul_left_comm]

/-- The augmentation `fst : DualNumber k → TrivialMod k` as a `DualNumber k`-linear map. -/
def augMap (k : Type) [Field k] : DualNumber k →ₗ[DualNumber k] TrivialMod k where
  toFun z := ⟨z.fst⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The periodic resolution `⋯ →[·ε] DualNumber k →[·ε] DualNumber k →[aug] k → 0` is exact,
the induced differential on `Hom_{DualNumber k}(DualNumber k, k)` is identically zero,
`Hom_{DualNumber k}(DualNumber k, k)` is in bijection with `k` (hence nontrivial), and
`augMap k` admits no `DualNumber k`-linear section. -/
theorem main :
    ∀ (k : Type) [Field k],
      LinearMap.range (mulEps k) = LinearMap.ker (mulEps k) ∧
      LinearMap.range (mulEps k) = LinearMap.ker (augMap k) ∧
      Function.Surjective (augMap k) ∧
      (∀ f : DualNumber k →ₗ[DualNumber k] TrivialMod k, f.comp (mulEps k) = 0) ∧
      Nonempty ((DualNumber k →ₗ[DualNumber k] TrivialMod k) ≃ k) ∧
      (¬ ∃ s : TrivialMod k →ₗ[DualNumber k] DualNumber k,
        ∀ x : TrivialMod k, augMap k (s x) = x) := by
  sorry

end OMA.S_mo_202688
