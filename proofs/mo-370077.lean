import OMAStatements.S_mo_370077

namespace OMA.S_mo_370077.Aux

open CategoryTheory

noncomputable def derPs (k : Type) [CommRing k] (C : Type) [CommRing C] [Algebra k C] :
    LiePseudoalgebra k where
  A := C
  g := Derivation k C C
  commRingA := inferInstance
  algebraA := inferInstance
  lieRingG := inferInstance
  lieAlgebraG := inferInstance
  moduleAG := inferInstance
  isScalarTower := inferInstance
  anchor := LinearMap.id
  anchor_lie := fun _ _ => rfl
  leibniz := fun D1 D2 a => by
    ext x
    simp only [LinearMap.id_apply, Derivation.commutator_apply, Derivation.add_apply,
      Derivation.smul_apply, smul_eq_mul, Derivation.leibniz, Derivation.map_sub]
    ring

theorem der_zero {k : Type} [CommRing k] {C : Type} [CommRing C] [Algebra k C]
    (f : C →ₐ[k] k) (g : k →ₐ[k] C) (h : ∀ a, g (f a) = a) (D : Derivation k C C) (a : C) :
    D a = 0 := by
  have : a = algebraMap k C (f a) := by
    rw [← h a, ← g.commutes]; simp [h]
  rw [this, Derivation.map_algebraMap]

end OMA.S_mo_370077.Aux


namespace OMA.S_mo_370077.Aux
open CategoryTheory

theorem iso_der_zero {k : Type} [CommRing k] {C : CommAlgCat.{0} k}
    (e : CommAlgCat.of k k ≅ C) (D : Derivation k C C) (a : C) : D a = 0 := by
  refine der_zero e.inv.hom e.hom.hom (fun a => ?_) D a
  have := congrArg (fun f => CommAlgCat.Hom.hom f a) e.inv_hom_id
  simpa using this

theorem not_opfib (k : Type) [CommRing k] [Nontrivial k] : ¬ IsOpfibration (forget k) := by
  intro hop
  obtain ⟨Y, e, u, -, -⟩ := @hop (derPs k (Polynomial k)) (CommAlgCat.of k k)
    (CommAlgCat.ofHom (Polynomial.aeval (0:k)))
  have h1 := u.anchor_compat (Polynomial.derivative' : Derivation k (Polynomial k) (Polynomial k))
    Polynomial.X
  have h2 : Y.anchor (u.map Polynomial.derivative') (u.base Polynomial.X) = 0 :=
    iso_der_zero (C := (forget k).obj Y) e _ _
  have h3 : (derPs k (Polynomial k)).anchor Polynomial.derivative' Polynomial.X = 1 := by
    show Polynomial.derivative' Polynomial.X = 1
    simp
  rw [h3, h2, map_one] at h1
  have h1' : (1 : (forget k).obj Y) = 0 := h1
  have := congrArg e.inv.hom h1'
  rw [map_one, map_zero] at this; exact one_ne_zero this

theorem not_fib (k : Type) [CommRing k] [Nontrivial k] : ¬ IsFibration (forget k) := by
  intro hf
  obtain ⟨X, e, u, -, hc⟩ := @hf (CommAlgCat.of k k) (derPs k PUnit)
    (CommAlgCat.ofHom (Algebra.ofId k PUnit))
  let v : derPs k (Polynomial k) ⟶ derPs k PUnit :=
    { base := Polynomial.aeval (0 : PUnit)
      map := 0
      map_lie := fun _ _ => Derivation.ext (fun _ => rfl)
      anchor_compat := fun _ _ => rfl }
  let g : (forget k).obj (derPs k (Polynomial k)) ⟶ (forget k).obj X :=
    CommAlgCat.ofHom (e.inv.hom.comp (Polynomial.aeval (0:k)))
  obtain ⟨w, ⟨hw, -⟩, -⟩ := hc v g (by
    apply CommAlgCat.hom_ext; apply AlgHom.ext; intro; rfl)
  have hb : w.base = e.inv.hom.comp (Polynomial.aeval (0:k)) := congrArg CommAlgCat.Hom.hom hw
  have h1 := w.anchor_compat (Polynomial.derivative' : Derivation k (Polynomial k) (Polynomial k))
    Polynomial.X
  have h2 : X.anchor (w.map Polynomial.derivative') (w.base Polynomial.X) = 0 :=
    iso_der_zero (C := (forget k).obj X) e.symm _ _
  have h3 : (derPs k (Polynomial k)).anchor Polynomial.derivative' Polynomial.X = 1 := by
    show Polynomial.derivative' Polynomial.X = 1
    simp
  rw [h3, h2, map_one] at h1
  have h1' : (1 : (forget k).obj X) = 0 := h1
  have := congrArg e.hom.hom h1'
  rw [map_one, map_zero] at this; exact one_ne_zero this

end OMA.S_mo_370077.Aux

open OMA.S_mo_370077 OMA.S_mo_370077.Aux CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_370077.main := by
  intro k _ _
  exact ⟨not_fib k, not_opfib k⟩
