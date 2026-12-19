import OMAStatements.S_mo_370077

open OMA.S_mo_370077
open CategoryTheory Polynomial

namespace OMA.P_mo_370077

variable (k : Type) [CommRing k]

abbrev full (B : Type) [CommRing B] [Algebra k B] : LiePseudoalgebra k where
  A := B
  g := Derivation k B B
  commRingA := inferInstance
  algebraA := inferInstance
  lieRingG := inferInstance
  lieAlgebraG := inferInstance
  moduleAG := inferInstance
  isScalarTower := inferInstance
  anchor := LinearMap.id
  anchor_lie _ _ := rfl
  leibniz d e a := by
    ext b
    simp only [Derivation.commutator_apply, Derivation.smul_apply, Derivation.add_apply,
      LinearMap.id_apply, smul_eq_mul, Derivation.leibniz]
    ring

abbrev constObj (Y : LiePseudoalgebra k) : LiePseudoalgebra k where
  A := k
  g := Y.g
  commRingA := inferInstance
  algebraA := inferInstance
  lieRingG := inferInstance
  lieAlgebraG := inferInstance
  moduleAG := inferInstance
  isScalarTower := inferInstance
  anchor := 0
  anchor_lie _ _ := by simp
  leibniz _ _ _ := by simp [lie_smul]

def constMor (Y : LiePseudoalgebra k) : constObj k Y ⟶ Y where
  base := Algebra.ofId k Y.A
  map :=
    { toFun := fun x => x
      map_add' := fun _ _ => rfl
      map_smul' := fun r x => by
        change (r : k) • (x : Y.g) = algebraMap k Y.A (r : k) • (x : Y.g)
        rw [IsScalarTower.algebraMap_smul] }
  map_lie _ _ := rfl
  anchor_compat x a := by
    change algebraMap k Y.A (0 : k) = Y.anchor (x : Y.g) (algebraMap k Y.A (a : k))
    rw [map_zero, Derivation.map_algebraMap]

noncomputable def diag : Polynomial k →ₐ[k] Polynomial k × Polynomial k :=
  (AlgHom.id k _).prod (AlgHom.id k _)

noncomputable def deriv : Derivation k (Polynomial k × Polynomial k) (Polynomial k × Polynomial k) where
  toFun p := (derivative p.1, 0)
  map_add' p q := by ext <;> simp
  map_smul' a p := by ext <;> simp
  map_one_eq_zero' := by ext <;> simp
  leibniz' p q := by
    apply Prod.ext
    · change derivative (p.1 * q.1) = p.1 * derivative q.1 + q.1 * derivative p.1
      rw [derivative_mul]
      ring
    · simp

theorem notFib [Nontrivial k] : ¬ IsFibration (forget k) := by
  intro hf
  let Y := full k (Polynomial k × Polynomial k)
  let A := CommAlgCat.of k (Polynomial k)
  let f : A ⟶ (forget k).obj Y := CommAlgCat.ofHom (diag k)
  obtain ⟨X, e, u, hu, hc⟩ := hf f
  let Z := constObj k Y
  let v : Z ⟶ Y := constMor k Y
  let g : (forget k).obj Z ⟶ (forget k).obj X :=
    CommAlgCat.ofHom (Algebra.ofId k (Polynomial k)) ≫ e.inv
  have he : (forget k).map v = g ≫ (forget k).map u := by
    rw [hu]
    simp only [g, Category.assoc, Iso.inv_hom_id_assoc]
    apply CommAlgCat.hom_ext
    ext a
  obtain ⟨w, ⟨hw, hwu⟩, _⟩ := hc v g he
  let d : Y.g := deriv k
  have hd : u.map (w.map d) = d := by
    have hh := congrArg (fun q : Z ⟶ Y => q.map d) hwu
    exact hh
  let a : X.A := e.inv (Polynomial.X : Polynomial k)
  have hbase (b : X.A) : u.base b = diag k (e.hom b) := by
    exact congrArg (fun q : (forget k).obj X ⟶ (forget k).obj Y => q b) hu
  have ha : e.hom a = (Polynomial.X : Polynomial k) := CommAlgCat.hom_inv_apply e _
  have h := u.anchor_compat (w.map d) a
  rw [hd, hbase, hbase, ha] at h
  change (e.hom (X.anchor (w.map d) a), e.hom (X.anchor (w.map d) a)) =
    (derivative (Polynomial.X : Polynomial k), 0) at h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  rw [derivative_X] at h1
  exact one_ne_zero (h1.symm.trans h2)

theorem notOpfib [Nontrivial k] : ¬ IsOpfibration (forget k) := by
  intro hf
  let P := full k (Polynomial k)
  let B := CommAlgCat.of k k
  let f : (forget k).obj P ⟶ B := CommAlgCat.ofHom (Polynomial.aeval (0 : k))
  obtain ⟨Y, e, u, hu, _⟩ := hf f
  have hbase (b : Polynomial k) : u.base b = e.hom (Polynomial.aeval (0 : k) b) := by
    exact congrArg (fun q : (forget k).obj P ⟶ (forget k).obj Y => q b) hu
  let d : P.g := Polynomial.derivative'
  have h := u.anchor_compat d (Polynomial.X : Polynomial k)
  change u.base (derivative (Polynomial.X : Polynomial k)) =
    Y.anchor (u.map d) (u.base Polynomial.X) at h
  let eh : k →ₐ[k] Y.A := e.hom.hom
  have hx : u.base (Polynomial.X : Polynomial k) = 0 := by
    rw [hbase]
    change eh (Polynomial.aeval (0 : k) Polynomial.X) = 0
    rw [Polynomial.aeval_X, map_zero]
  rw [derivative_X, map_one, hx, map_zero] at h
  let ei : Y.A →ₐ[k] k := e.inv.hom
  have hz' := congrArg ei h
  rw [map_one, map_zero] at hz'
  exact one_ne_zero hz' 

end OMA.P_mo_370077

theorem OMA.solution : type_of% @OMA.S_mo_370077.main := by
  intro k _ _
  exact ⟨OMA.P_mo_370077.notFib k, OMA.P_mo_370077.notOpfib k⟩
