import OMAStatements.S_mo_295856
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Maps

open scoped TensorProduct
open Polynomial

namespace OMA.Mo295856

private theorem idempotent_trivial {A : Type} [CommRing A]
    [ConnectedSpace (PrimeSpectrum A)] {e : A} (he : IsIdempotentElem e) :
    e = 0 ∨ e = 1 := by
  have hc : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  rcases isClopen_iff.mp hc with h | h
  · left
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he (show IsIdempotentElem (0 : A) by simp [IsIdempotentElem])
    apply SetLike.coe_injective
    simpa only [PrimeSpectrum.basicOpen_zero, TopologicalSpace.Opens.coe_bot] using h
  · right
    apply PrimeSpectrum.basicOpen_injOn_isIdempotentElem he (show IsIdempotentElem (1 : A) by simp [IsIdempotentElem])
    apply SetLike.coe_injective
    simpa only [PrimeSpectrum.basicOpen_one, TopologicalSpace.Opens.coe_top] using h

end OMA.Mo295856

theorem OMA.solution : type_of% @OMA.S_mo_295856.main := by
  classical
  intro K K' L R _ _ _ _ _ _ _ _ _ _ _ _ _ hdim hconn
  let : ConnectedSpace (PrimeSpectrum (L ⊗[K] R)) := hconn
  let : Nontrivial (K' →ₐ[K] L) := Fintype.one_lt_card_iff_nontrivial.mp
    (by rw [AlgHom.card K K' L]; exact hdim)
  obtain ⟨f, g, hfg⟩ := exists_pair_ne (K' →ₐ[K] L)
  obtain ⟨x, hx⟩ : ∃ x, f x ≠ g x := by
    by_contra! h
    exact hfg (AlgHom.ext h)
  let p := (minpoly K x).map (algebraMap K L)
  have hroot (j : K' →ₐ[K] L) : p.IsRoot (j x) := by
    rw [IsRoot.def, show p = _ from rfl, eval_map_algebraMap, aeval_algHom]
    simp
  have hsep : p.Separable := Polynomial.Separable.map (Algebra.IsSeparable.isSeparable K x)
  let d : L[X] := X - C (f x)
  let q := p /ₘ d
  have hfactor : d * q = p := mul_divByMonic_eq_iff_isRoot.mpr (hroot f)
  have hderiv : p.derivative.eval (f x) ≠ 0 := by
    have hz : aeval (f x) p = 0 := by
      simpa [aeval_def] using hroot f
    simpa [aeval_def] using hsep.aeval_derivative_ne_zero hz
  obtain ⟨u, v, huv⟩ : IsCoprime d q :=
    isCoprime_of_is_root_of_eval_derivative_ne_zero p (f x) hderiv
  let i : K' →ₐ[K] L ⊗[K] K' := Algebra.TensorProduct.includeRight
  let t := i x
  have ht : aeval t p = 0 := by
    change aeval t ((minpoly K x).map (algebraMap K L)) = 0
    rw [aeval_map_algebraMap, aeval_algHom]
    simp
  let e := aeval t (v * q)
  have he : IsIdempotentElem e := by
    have hsum : aeval t (u * d) + e = 1 := by
      rw [← map_add, huv, map_one]
    have hzero : e * aeval t (u * d) = 0 := by
      dsimp only [e]
      rw [← map_mul, show v * q * (u * d) = v * u * (d * q) by ring,
        hfactor, map_mul, ht, mul_zero]
    show e * e = e
    calc
      e * e = e * (aeval t (u * d) + e) := by rw [mul_add, hzero, zero_add]
      _ = e := by rw [hsum, mul_one]
  let ev (j : K' →ₐ[K] L) : L ⊗[K] K' →ₐ[L] L :=
    Algebra.TensorProduct.lift (AlgHom.id L L) j (fun _ _ => Commute.all _ _)
  have hev (j : K' →ₐ[K] L) : ev j t = j x := by
    simp [ev, t, i, Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.lift_tmul]
  have hev_poly (j : K' →ₐ[K] L) (s : L[X]) : ev j (aeval t s) = s.eval (j x) := by
    rw [← AlgHom.comp_apply, ← aeval_algHom, hev]
    simp [aeval_def]
  have hef : ev f e = 1 := by
    change ev f (aeval t (v * q)) = 1
    rw [hev_poly]
    simpa [d] using congrArg (fun s : L[X] => s.eval (f x)) huv
  have heg : ev g e = 0 := by
    have hq : q.eval (g x) = 0 := by
      have hh := congrArg (fun s : L[X] => s.eval (g x)) hfactor
      rw [eval_mul, hroot g] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by simpa [d, sub_ne_zero] using hx.symm)
    change ev g (aeval t (v * q)) = 0
    rw [hev_poly, eval_mul, hq, mul_zero]
  let j := IsScalarTower.toAlgHom K K' R
  let F : L ⊗[K] K' →ₐ[K] L ⊗[K] R :=
    Algebra.TensorProduct.map (AlgHom.id K L) j
  have hF : Function.Injective F :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := L) j.toLinearMap j.injective
  have hFe : IsIdempotentElem (F e) := by
    change F e * F e = F e
    rw [← map_mul, he.eq]
  rcases OMA.Mo295856.idempotent_trivial hFe with h | h
  · have h' : e = 0 := hF (h.trans F.map_zero.symm)
    simp [h'] at hef
  · have h' : e = 1 := hF (h.trans F.map_one.symm)
    simp [h'] at heg
