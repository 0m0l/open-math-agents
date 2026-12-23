import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic

open scoped TensorProduct

universe u

namespace OMA.S_mo_424869

/-- A `k`-algebra `A` admits a Hopf algebra structure over `k` extending its given ring and
`k`-algebra structures. -/
def AdmitsHopfAlgebra (k : Type u) (A : Type u) [CommSemiring k] [Semiring A] [Algebra k A] :
    Prop :=
  ∃ H : HopfAlgebra k A, H.toAlgebra = ‹Algebra k A›

/-- Okada's fifth algebra, realized over `k` as the `120`-dimensional mixed `GL(V)`-intertwiner
subalgebra `End_{GL(V)}(V^{⊗ 4} ⊗ V*)` for `dim_k V ≥ 5`. -/
noncomputable def OkadaFifthAlgebra (k : Type u) (V : Type u) [CommRing k]
    [AddCommGroup V] [Module k V] :
    Subalgebra k (Module.End k
      (PiTensorProduct k (fun _ : Fin 4 => V) ⊗[k] Module.Dual k V)) where
  carrier := {f | ∀ g : V ≃ₗ[k] V,
    f ∘ₗ TensorProduct.map (PiTensorProduct.map (fun _ : Fin 4 => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) =
      TensorProduct.map (PiTensorProduct.map (fun _ : Fin 4 => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap) ∘ₗ f}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb g := LinearMap.ext fun x =>
    (congrArg a (LinearMap.congr_fun (hb g) x)).trans (LinearMap.congr_fun (ha g) (b x))
  zero_mem' g := LinearMap.ext fun _ =>
    (map_zero (TensorProduct.map (PiTensorProduct.map (fun _ => g.toLinearMap))
      (Module.Dual.transpose (R := k) g.symm.toLinearMap))).symm
  add_mem' {a b} ha hb g := LinearMap.ext fun x =>
    (congrArg₂ (· + ·) (LinearMap.congr_fun (ha g) x) (LinearMap.congr_fun (hb g) x)).trans
      (map_add (TensorProduct.map (PiTensorProduct.map (fun _ : Fin 4 => g.toLinearMap))
        (Module.Dual.transpose (R := k) g.symm.toLinearMap)) (a x) (b x)).symm
  algebraMap_mem' c g := LinearMap.ext fun x =>
    (map_smul (TensorProduct.map (PiTensorProduct.map (fun _ => g.toLinearMap))
      (Module.Dual.transpose (R := k) g.symm.toLinearMap)) c x).symm

/-- Over any field `k` of characteristic zero and any finite-dimensional `k`-vector space `V` with
`5 ≤ dim_k V`, Okada's fifth algebra `End_{GL(V)}(V^{⊗ 4} ⊗ V*)` admits a Hopf algebra structure
over `k`. -/
theorem main :
    ∀ (k : Type u) (V : Type u) [Field k] [CharZero k] [AddCommGroup V] [Module k V]
      [Module.Finite k V],
      5 ≤ Module.finrank k V → AdmitsHopfAlgebra k (OkadaFifthAlgebra k V) := by
  sorry

end OMA.S_mo_424869
