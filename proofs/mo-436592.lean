import OMAStatements.S_mo_436592

open OMA.S_mo_436592

namespace OMA.P_mo_436592

section Functoriality

noncomputable def grothendieckRingEquiv {M N : Type} [CommSemiring M] [CommSemiring N]
    (e : M ≃+* N) : GrothendieckRing M ≃+* GrothendieckRing N where
  toFun := Quotient.map (fun x => (e x.1, e x.2)) (by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨c, hc⟩
    dsimp only at hc
    refine ⟨e c, ?_⟩
    have h := congrArg e hc
    simpa [map_add] using h)
  invFun := Quotient.map (fun x => (e.symm x.1, e.symm x.2)) (by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ ⟨c, hc⟩
    dsimp only at hc
    refine ⟨e.symm c, ?_⟩
    have h := congrArg e.symm hc
    simpa [map_add] using h)
  left_inv := by
    rintro ⟨⟨a, b⟩⟩
    exact Quotient.sound ⟨0, by simp⟩
  right_inv := by
    rintro ⟨⟨a, b⟩⟩
    exact Quotient.sound ⟨0, by simp⟩
  map_mul' := by
    rintro ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩
    exact Quotient.sound ⟨0, by simp [map_add, map_mul]⟩
  map_add' := by
    rintro ⟨⟨a₁, b₁⟩⟩ ⟨⟨a₂, b₂⟩⟩
    exact Quotient.sound ⟨0, by simp [map_add]⟩

instance ringHomInvPair_toRingHom {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    RingHomInvPair e.toRingHom e.symm.toRingHom where
  comp_eq := by ext x; exact e.symm_apply_apply x
  comp_eq₂ := by ext x; exact e.apply_symm_apply x

instance ringHomInvPair_symm_toRingHom {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    RingHomInvPair e.symm.toRingHom e.toRingHom where
  comp_eq := by ext x; exact e.apply_symm_apply x
  comp_eq₂ := by ext x; exact e.symm_apply_apply x

structure CompMod {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (P : Type) where
  val : P

namespace CompMod

variable {R S : Type} [CommRing R] [CommRing S] {f : R →+* S} {P : Type}
  [AddCommGroup P] [Module S P]

instance : Zero (CompMod f P) := ⟨⟨0⟩⟩
instance : Add (CompMod f P) := ⟨fun x y => ⟨x.val + y.val⟩⟩
instance : Neg (CompMod f P) := ⟨fun x => ⟨-x.val⟩⟩
instance : Sub (CompMod f P) := ⟨fun x y => ⟨x.val - y.val⟩⟩

instance : AddCommGroup (CompMod f P) where
  add_assoc a b c := congrArg CompMod.mk (add_assoc a.val b.val c.val)
  zero_add a := congrArg CompMod.mk (zero_add a.val)
  add_zero a := congrArg CompMod.mk (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := congrArg CompMod.mk (neg_add_cancel a.val)
  add_comm a b := congrArg CompMod.mk (add_comm a.val b.val)
  sub_eq_add_neg a b := congrArg CompMod.mk (sub_eq_add_neg a.val b.val)

instance : SMul R (CompMod f P) := ⟨fun r x => ⟨f r • x.val⟩⟩

instance : Module R (CompMod f P) where
  one_smul x := congrArg CompMod.mk (by simp [map_one])
  mul_smul r s x := congrArg CompMod.mk (by rw [map_mul, mul_smul]; rfl)
  smul_zero r := congrArg CompMod.mk (smul_zero (f r))
  smul_add r x y := congrArg CompMod.mk (smul_add (f r) x.val y.val)
  add_smul r s x := congrArg CompMod.mk (by rw [map_add, add_smul]; rfl)
  zero_smul x := congrArg CompMod.mk (by simp [map_zero])

end CompMod

noncomputable def tensorSemilinearMap {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {M N M' N' : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module S M'] [Module S N']
    (fM : M →ₛₗ[e.toRingHom] M') (fN : N →ₛₗ[e.toRingHom] N') :
    TensorProduct R M N →ₛₗ[e.toRingHom] TensorProduct S M' N' :=
  let bil : M →ₗ[R] N →ₗ[R] CompMod e.toRingHom (TensorProduct S M' N') :=
    { toFun := fun m =>
        { toFun := fun n => ⟨fM m ⊗ₜ[S] fN n⟩
          map_add' := fun n₁ n₂ => congrArg CompMod.mk (by rw [map_add, TensorProduct.tmul_add])
          map_smul' := fun r n => congrArg CompMod.mk (by
            simp only [RingHom.id_apply, fN.map_smulₛₗ, TensorProduct.tmul_smul]) }
      map_add' := fun m₁ m₂ => by
        ext n
        exact congrArg CompMod.mk (by rw [map_add, TensorProduct.add_tmul]; rfl)
      map_smul' := fun r m => by
        ext n
        exact congrArg CompMod.mk (by
          simp only [RingHom.id_apply, fM.map_smulₛₗ, TensorProduct.smul_tmul']; rfl) }
  let lifted := TensorProduct.lift bil
  { toFun := fun t => (lifted t).val
    map_add' := fun t₁ t₂ => congrArg CompMod.val (map_add lifted t₁ t₂)
    map_smul' := fun r t => congrArg CompMod.val (map_smul lifted r t) }

lemma tensorSemilinearMap_tmul {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {M N M' N' : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module S M'] [Module S N']
    (fM : M →ₛₗ[e.toRingHom] M') (fN : N →ₛₗ[e.toRingHom] N') (m : M) (n : N) :
    tensorSemilinearMap e fM fN (m ⊗ₜ[R] n) = fM m ⊗ₜ[S] fN n := rfl

noncomputable def tensorSemilinearEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {M N M' N' : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module S M'] [Module S N']
    (eM : M ≃ₛₗ[e.toRingHom] M') (eN : N ≃ₛₗ[e.toRingHom] N') :
    TensorProduct R M N ≃ₛₗ[e.toRingHom] TensorProduct S M' N' where
  toLinearMap := tensorSemilinearMap e eM.toLinearMap eN.toLinearMap
  invFun := tensorSemilinearMap e.symm eM.symm.toLinearMap eN.symm.toLinearMap
  left_inv := by
    intro t
    change tensorSemilinearMap e.symm eM.symm.toLinearMap eN.symm.toLinearMap
      (tensorSemilinearMap e eM.toLinearMap eN.toLinearMap t) = t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul m n =>
      rw [tensorSemilinearMap_tmul, tensorSemilinearMap_tmul]
      exact congrArg₂ (· ⊗ₜ[R] ·) (eM.symm_apply_apply m) (eN.symm_apply_apply n)
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  right_inv := by
    intro t
    change tensorSemilinearMap e eM.toLinearMap eN.toLinearMap
      (tensorSemilinearMap e.symm eM.symm.toLinearMap eN.symm.toLinearMap t) = t
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero, map_zero]
    | tmul m n =>
      rw [tensorSemilinearMap_tmul, tensorSemilinearMap_tmul]
      exact congrArg₂ (· ⊗ₜ[S] ·) (eM.apply_symm_apply m) (eN.apply_symm_apply n)
    | add x y hx hy => rw [map_add, map_add, hx, hy]

def piSemilinearEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) (n : ℕ) :
    (Fin n → R) ≃ₛₗ[e.toRingHom] (Fin n → S) where
  toFun v i := e (v i)
  invFun w i := e.symm (w i)
  left_inv v := funext fun i => e.symm_apply_apply (v i)
  right_inv w := funext fun i => e.apply_symm_apply (w i)
  map_add' u v := funext fun i => map_add e (u i) (v i)
  map_smul' r v := funext fun i => map_mul e r (v i)

def mapRel {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) {n : ℕ}
    (rel : Submodule R (Fin n → R)) : Submodule S (Fin n → S) where
  carrier := { w | (fun i => e.symm (w i)) ∈ rel }
  zero_mem' := by
    change (fun i => e.symm (0 : S)) ∈ rel
    simp only [map_zero]
    exact rel.zero_mem
  add_mem' := fun {u v} hu hv => by
    change (fun i => e.symm (u i + v i)) ∈ rel
    have h : (fun i => e.symm (u i + v i)) = (fun i => e.symm (u i)) + (fun i => e.symm (v i)) :=
      funext fun i => map_add e.symm (u i) (v i)
    rw [h]
    exact rel.add_mem hu hv
  smul_mem' := fun s {w} hw => by
    change (fun i => e.symm (s * w i)) ∈ rel
    have h : (fun i => e.symm (s * w i)) = e.symm s • (fun i => e.symm (w i)) :=
      funext fun i => map_mul e.symm s (w i)
    rw [h]
    exact rel.smul_mem (e.symm s) hw

noncomputable def mapQuotEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) {n : ℕ}
    (rel : Submodule R (Fin n → R)) :
    ((Fin n → R) ⧸ rel) ≃ₛₗ[e.toRingHom] ((Fin n → S) ⧸ mapRel e rel) where
  toLinearMap :=
    Submodule.liftQ rel ((mapRel e rel).mkQ.comp (piSemilinearEquiv e n).toLinearMap) (by
      intro v hv
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      change (fun i => e.symm (e (v i))) ∈ rel
      simpa using hv)
  invFun :=
    Submodule.liftQ (mapRel e rel) (rel.mkQ.comp (piSemilinearEquiv e.symm n).toLinearMap) (by
      intro w hw
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact hw)
  left_inv := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk (fun i => e.symm (e (v i))) = Submodule.Quotient.mk v
    simp
  right_inv := by
    intro y
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    change Submodule.Quotient.mk (fun i => e (e.symm (w i))) = Submodule.Quotient.mk w
    simp

noncomputable def mapFGProj {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P : FGProj R) : FGProj S where
  n := P.n
  rel := mapRel e P.rel
  proj := by
    have : Module.Projective R P.mod := P.proj
    exact Module.Projective.of_equiv (mapQuotEquiv e P.rel)

noncomputable def mapFGProjEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    (P : FGProj R) : P.mod ≃ₛₗ[e.toRingHom] (mapFGProj e P).mod :=
  mapQuotEquiv e P.rel

noncomputable def prodSemilinearEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S)
    {M N M' N' : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M'] [AddCommGroup N']
    [Module R M] [Module R N] [Module S M'] [Module S N']
    (eM : M ≃ₛₗ[e.toRingHom] M') (eN : N ≃ₛₗ[e.toRingHom] N') :
    (M × N) ≃ₛₗ[e.toRingHom] (M' × N') where
  toFun x := (eM x.1, eN x.2)
  invFun y := (eM.symm y.1, eN.symm y.2)
  left_inv x := Prod.ext (eM.symm_apply_apply x.1) (eN.symm_apply_apply x.2)
  right_inv y := Prod.ext (eM.apply_symm_apply y.1) (eN.apply_symm_apply y.2)
  map_add' x y := Prod.ext (map_add eM x.1 y.1) (map_add eN x.2 y.2)
  map_smul' r x := Prod.ext (eM.map_smulₛₗ r x.1) (eN.map_smulₛₗ r x.2)

noncomputable def isoClassEquiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    IsoClass R ≃+* IsoClass S where
  toFun := Quotient.map (mapFGProj e) (by
    rintro P Q ⟨f⟩
    exact ⟨((mapFGProjEquiv e P).symm.trans f).trans (mapFGProjEquiv e Q)⟩)
  invFun := Quotient.map (mapFGProj e.symm) (by
    rintro P Q ⟨f⟩
    exact ⟨((mapFGProjEquiv e.symm P).symm.trans f).trans (mapFGProjEquiv e.symm Q)⟩)
  left_inv := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    exact ((mapFGProjEquiv e.symm (mapFGProj e P)).symm.trans (mapFGProjEquiv e P).symm)
  right_inv := by
    rintro ⟨P⟩
    refine Quotient.sound ⟨?_⟩
    exact ((mapFGProjEquiv e (mapFGProj e.symm P)).symm.trans (mapFGProjEquiv e.symm P).symm)
  map_add' := by
    rintro ⟨P⟩ ⟨Q⟩
    refine Quotient.sound ⟨?_⟩
    let e₁ : (mapFGProj e (FGProj.add P Q)).mod ≃ₛₗ[e.symm.toRingHom] (P.mod × Q.mod) :=
      (mapFGProjEquiv e (FGProj.add P Q)).symm.trans (IsoClass.addEquiv P Q)
    let e₂ : (P.mod × Q.mod) ≃ₛₗ[e.toRingHom] ((mapFGProj e P).mod × (mapFGProj e Q).mod) :=
      prodSemilinearEquiv e (mapFGProjEquiv e P) (mapFGProjEquiv e Q)
    let e₃ : ((mapFGProj e P).mod × (mapFGProj e Q).mod) ≃ₗ[S]
        (FGProj.add (mapFGProj e P) (mapFGProj e Q)).mod :=
      (IsoClass.addEquiv (mapFGProj e P) (mapFGProj e Q)).symm
    exact (e₁.trans e₂).trans e₃
  map_mul' := by
    rintro ⟨P⟩ ⟨Q⟩
    refine Quotient.sound ⟨?_⟩
    let e₁ : (mapFGProj e (FGProj.mul P Q)).mod ≃ₛₗ[e.symm.toRingHom]
        TensorProduct R P.mod Q.mod :=
      (mapFGProjEquiv e (FGProj.mul P Q)).symm.trans (IsoClass.mulEquiv P Q)
    let e₂ : TensorProduct R P.mod Q.mod ≃ₛₗ[e.toRingHom]
        TensorProduct S (mapFGProj e P).mod (mapFGProj e Q).mod :=
      tensorSemilinearEquiv e (mapFGProjEquiv e P) (mapFGProjEquiv e Q)
    let e₃ : TensorProduct S (mapFGProj e P).mod (mapFGProj e Q).mod ≃ₗ[S]
        (FGProj.mul (mapFGProj e P) (mapFGProj e Q)).mod :=
      (IsoClass.mulEquiv (mapFGProj e P) (mapFGProj e Q)).symm
    exact (e₁.trans e₂).trans e₃

noncomputable def k0Equiv {R S : Type} [CommRing R] [CommRing S] (e : R ≃+* S) :
    K0 R ≃+* K0 S :=
  grothendieckRingEquiv (isoClassEquiv e)

end Functoriality

section ZZComputation

structure ProdZZ (A B : Type) where
  fst : A
  snd : B

namespace ProdZZ

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]

instance : Zero (ProdZZ A B) := ⟨⟨0, 0⟩⟩
instance : Add (ProdZZ A B) := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance : Neg (ProdZZ A B) := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
instance : Sub (ProdZZ A B) := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

lemma ext {x y : ProdZZ A B} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

instance : AddCommGroup (ProdZZ A B) where
  add_assoc _ _ _ := ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := ext (zero_add _) (zero_add _)
  add_zero _ := ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : SMul (ℤ × ℤ) (ProdZZ A B) := ⟨fun r x => ⟨r.1 • x.fst, r.2 • x.snd⟩⟩

instance : Module (ℤ × ℤ) (ProdZZ A B) where
  one_smul _ := ext (one_smul ℤ _) (one_smul ℤ _)
  mul_smul r s _ := ext (mul_smul r.1 s.1 _) (mul_smul r.2 s.2 _)
  smul_zero r := ext (smul_zero r.1) (smul_zero r.2)
  smul_add r _ _ := ext (smul_add r.1 _ _) (smul_add r.2 _ _)
  add_smul r s _ := ext (add_smul r.1 s.1 _) (add_smul r.2 s.2 _)
  zero_smul _ := ext (zero_smul ℤ _) (zero_smul ℤ _)

def congr {A₁ B₁ A₂ B₂ : Type} [AddCommGroup A₁] [AddCommGroup B₁]
    [AddCommGroup A₂] [AddCommGroup B₂]
    (eA : A₁ ≃ₗ[ℤ] A₂) (eB : B₁ ≃ₗ[ℤ] B₂) :
    ProdZZ A₁ B₁ ≃ₗ[ℤ × ℤ] ProdZZ A₂ B₂ where
  toFun x := ⟨eA x.fst, eB x.snd⟩
  invFun y := ⟨eA.symm y.fst, eB.symm y.snd⟩
  left_inv _ := ext (eA.symm_apply_apply _) (eB.symm_apply_apply _)
  right_inv _ := ext (eA.apply_symm_apply _) (eB.apply_symm_apply _)
  map_add' _ _ := ext (map_add eA _ _) (map_add eB _ _)
  map_smul' r _ := ext (map_smul eA r.1 _) (map_smul eB r.2 _)

def prodEquiv {A₁ B₁ A₂ B₂ : Type} [AddCommGroup A₁] [AddCommGroup B₁]
    [AddCommGroup A₂] [AddCommGroup B₂] :
    (ProdZZ A₁ B₁ × ProdZZ A₂ B₂) ≃ₗ[ℤ × ℤ] ProdZZ (A₁ × A₂) (B₁ × B₂) where
  toFun x := ⟨(x.1.fst, x.2.fst), (x.1.snd, x.2.snd)⟩
  invFun y := (⟨y.fst.1, y.snd.1⟩, ⟨y.fst.2, y.snd.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end ProdZZ

def finAddEquiv (a b : ℕ) : ((Fin a → ℤ) × (Fin b → ℤ)) ≃ₗ[ℤ] (Fin (a + b) → ℤ) where
  toFun x := Fin.append x.1 x.2
  invFun v := (fun i => v (Fin.castAdd b i), fun j => v (Fin.natAdd a j))
  left_inv x := Prod.ext
    (funext fun i => Fin.append_left x.1 x.2 i)
    (funext fun j => Fin.append_right x.1 x.2 j)
  right_inv v := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · exact Fin.append_left _ _ i
    · exact Fin.append_right _ _ j
  map_add' x y := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]
  map_smul' r x := by
    ext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · simp [Fin.append_left]
    · simp [Fin.append_right]

def e1Rel : Submodule (ℤ × ℤ) (Fin 1 → ℤ × ℤ) where
  carrier := { v | (v 0).1 = 0 }
  zero_mem' := rfl
  add_mem' {u v} hu hv := by change (u 0).1 + (v 0).1 = 0; rw [hu, hv, add_zero]
  smul_mem' r {v} hv := by change r.1 * (v 0).1 = 0; rw [hv, mul_zero]

def e2Rel : Submodule (ℤ × ℤ) (Fin 1 → ℤ × ℤ) where
  carrier := { v | (v 0).2 = 0 }
  zero_mem' := rfl
  add_mem' {u v} hu hv := by change (u 0).2 + (v 0).2 = 0; rw [hu, hv, add_zero]
  smul_mem' r {v} hv := by change r.2 * (v 0).2 = 0; rw [hv, mul_zero]

noncomputable def e1Proj : FGProj (ℤ × ℤ) where
  n := 1
  rel := e1Rel
  proj := by
    let sec : ((Fin 1 → ℤ × ℤ) ⧸ e1Rel) →ₗ[ℤ × ℤ] (Fin 1 → ℤ × ℤ) :=
      Submodule.liftQ e1Rel
        { toFun := fun v _ => ((v 0).1, 0)
          map_add' := fun u v => funext fun _ => Prod.ext rfl (add_zero 0).symm
          map_smul' := fun r v => funext fun _ => Prod.ext rfl (mul_zero r.2).symm }
        (by
          intro v hv
          simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
          funext _
          exact Prod.ext hv rfl)
    refine Module.Projective.of_split sec e1Rel.mkQ ?_
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective e1Rel x
    change Submodule.Quotient.mk (fun _ => ((v 0).1, 0)) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq]
    change (v 0).1 - (v 0).1 = 0
    exact sub_self _

noncomputable def e2Proj : FGProj (ℤ × ℤ) where
  n := 1
  rel := e2Rel
  proj := by
    let sec : ((Fin 1 → ℤ × ℤ) ⧸ e2Rel) →ₗ[ℤ × ℤ] (Fin 1 → ℤ × ℤ) :=
      Submodule.liftQ e2Rel
        { toFun := fun v _ => (0, (v 0).2)
          map_add' := fun u v => funext fun _ => Prod.ext (add_zero 0).symm rfl
          map_smul' := fun r v => funext fun _ => Prod.ext (mul_zero r.1).symm rfl }
        (by
          intro v hv
          simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
          funext _
          exact Prod.ext rfl hv)
    refine Module.Projective.of_split sec e2Rel.mkQ ?_
    apply LinearMap.ext
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective e2Rel x
    change Submodule.Quotient.mk (fun _ => (0, (v 0).2)) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq]
    change (v 0).2 - (v 0).2 = 0
    exact sub_self _

noncomputable def e1ModEquiv : e1Proj.mod ≃ₗ[ℤ × ℤ] ProdZZ (Fin 1 → ℤ) (Fin 0 → ℤ) where
  toLinearMap :=
    Submodule.liftQ e1Rel
      { toFun := fun v => ⟨fun _ => (v 0).1, Fin.elim0⟩
        map_add' := fun u v => ProdZZ.ext (funext fun _ => rfl) (funext fun i => Fin.elim0 i)
        map_smul' := fun r v => ProdZZ.ext (funext fun _ => rfl) (funext fun i => Fin.elim0 i) }
      (by
        intro v hv
        simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
        exact ProdZZ.ext (funext fun _ => hv) (funext fun i => Fin.elim0 i))
  invFun x := e1Rel.mkQ (fun _ => (x.fst 0, 0))
  left_inv := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective e1Rel x
    change Submodule.Quotient.mk (fun _ => ((v 0).1, 0)) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq]
    change (v 0).1 - (v 0).1 = 0
    exact sub_self _
  right_inv := by
    intro x
    exact ProdZZ.ext (funext fun i => by fin_cases i; rfl) (funext fun i => Fin.elim0 i)

noncomputable def e2ModEquiv : e2Proj.mod ≃ₗ[ℤ × ℤ] ProdZZ (Fin 0 → ℤ) (Fin 1 → ℤ) where
  toLinearMap :=
    Submodule.liftQ e2Rel
      { toFun := fun v => ⟨Fin.elim0, fun _ => (v 0).2⟩
        map_add' := fun u v => ProdZZ.ext (funext fun i => Fin.elim0 i) (funext fun _ => rfl)
        map_smul' := fun r v => ProdZZ.ext (funext fun i => Fin.elim0 i) (funext fun _ => rfl) }
      (by
        intro v hv
        simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
        exact ProdZZ.ext (funext fun i => Fin.elim0 i) (funext fun _ => hv))
  invFun x := e2Rel.mkQ (fun _ => (0, x.snd 0))
  left_inv := by
    intro x
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective e2Rel x
    change Submodule.Quotient.mk (fun _ => (0, (v 0).2)) = Submodule.Quotient.mk v
    rw [Submodule.Quotient.eq]
    change (v 0).2 - (v 0).2 = 0
    exact sub_self _
  right_inv := by
    intro x
    exact ProdZZ.ext (funext fun i => Fin.elim0 i) (funext fun i => by fin_cases i; rfl)

noncomputable def e1Class : IsoClass (ℤ × ℤ) := Quotient.mk _ e1Proj
noncomputable def e2Class : IsoClass (ℤ × ℤ) := Quotient.mk _ e2Proj

lemma e1_add_e2 : e1Class + e2Class = 1 := by
  refine Quotient.sound ⟨?_⟩
  let e12 : (e1Proj.mod × e2Proj.mod) ≃ₗ[ℤ × ℤ] (Fin 1 → ℤ × ℤ) :=
    { toFun := fun x _ => ((e1ModEquiv x.1).fst 0, (e2ModEquiv x.2).snd 0)
      invFun := fun v => (e1ModEquiv.symm ⟨fun _ => (v 0).1, Fin.elim0⟩,
        e2ModEquiv.symm ⟨Fin.elim0, fun _ => (v 0).2⟩)
      left_inv := fun x => Prod.ext
        (by
          apply e1ModEquiv.injective
          simp only [LinearEquiv.apply_symm_apply]
          exact ProdZZ.ext (funext fun i => by fin_cases i; rfl) (funext fun i => Fin.elim0 i))
        (by
          apply e2ModEquiv.injective
          simp only [LinearEquiv.apply_symm_apply]
          exact ProdZZ.ext (funext fun i => Fin.elim0 i) (funext fun i => by fin_cases i; rfl))
      right_inv := fun v => funext fun i => by
        fin_cases i
        simp only [LinearEquiv.apply_symm_apply]
        rfl
      map_add' := fun x y => funext fun _ => by
        simp [map_add]; exact ⟨rfl, rfl⟩
      map_smul' := fun r x => funext fun _ => by
        simp [map_smul]; rfl }
  exact (IsoClass.addEquiv e1Proj e2Proj).trans
    (e12.trans (Submodule.quotEquivOfEqBot ⊥ rfl).symm)

lemma e1_mul_e2 : e1Class * e2Class = 0 := by
  refine Quotient.sound ⟨?_⟩
  have h1 : ∀ x : e1Proj.mod, ((1 : ℤ), (0 : ℤ)) • x = x := by
    intro x
    apply e1ModEquiv.injective
    rw [map_smul]
    exact ProdZZ.ext (funext fun _ => one_smul ℤ _) (funext fun i => Fin.elim0 i)
  have h2 : ∀ y : e2Proj.mod, ((1 : ℤ), (0 : ℤ)) • y = 0 := by
    intro y
    apply e2ModEquiv.injective
    rw [map_smul, map_zero]
    exact ProdZZ.ext (funext fun i => Fin.elim0 i) (funext fun _ => zero_smul ℤ _)
  have ht : Subsingleton (TensorProduct (ℤ × ℤ) e1Proj.mod e2Proj.mod) := by
    refine ⟨fun x y => ?_⟩
    have hz : ∀ t : TensorProduct (ℤ × ℤ) e1Proj.mod e2Proj.mod, t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul a b =>
        calc a ⊗ₜ[ℤ × ℤ] b
            = (((1 : ℤ), (0 : ℤ)) • a) ⊗ₜ[ℤ × ℤ] b := by rw [h1]
          _ = a ⊗ₜ[ℤ × ℤ] (((1 : ℤ), (0 : ℤ)) • b) := by
            rw [TensorProduct.smul_tmul]
          _ = a ⊗ₜ[ℤ × ℤ] 0 := by rw [h2]
          _ = 0 := TensorProduct.tmul_zero _ _
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [hz x, hz y]
  have h0 : Subsingleton (FGProj.zero (ℤ × ℤ)).mod := by
    dsimp [FGProj.zero, FGProj.mod]
    exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
  have e : TensorProduct (ℤ × ℤ) e1Proj.mod e2Proj.mod ≃ₗ[ℤ × ℤ] (FGProj.zero (ℤ × ℤ)).mod :=
    LinearEquiv.ofBijective 0
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  exact (IsoClass.mulEquiv e1Proj e2Proj).trans e

lemma e1_mul_e1 : e1Class * e1Class = e1Class := by
  calc e1Class * e1Class
      = e1Class * e1Class + 0 := (add_zero _).symm
    _ = e1Class * e1Class + e1Class * e2Class := by rw [e1_mul_e2]
    _ = e1Class * (e1Class + e2Class) := (Distrib.left_distrib _ _ _).symm
    _ = e1Class * 1 := by rw [e1_add_e2]
    _ = e1Class := mul_one _

lemma e2_mul_e2 : e2Class * e2Class = e2Class := by
  calc e2Class * e2Class
      = 0 + e2Class * e2Class := (zero_add _).symm
    _ = e1Class * e2Class + e2Class * e2Class := by rw [e1_mul_e2]
    _ = (e1Class + e2Class) * e2Class := (Distrib.right_distrib _ _ _).symm
    _ = 1 * e2Class := by rw [e1_add_e2]
    _ = e2Class := one_mul _

noncomputable def fromNatProd : (ℕ × ℕ) →+* IsoClass (ℤ × ℤ) where
  toFun p := p.1 • e1Class + p.2 • e2Class
  map_one' := by
    change 1 • e1Class + 1 • e2Class = 1
    simp [e1_add_e2]
  map_mul' p q := by
    change (p.1 * q.1) • e1Class + (p.2 * q.2) • e2Class =
      (p.1 • e1Class + p.2 • e2Class) * (q.1 • e1Class + q.2 • e2Class)
    rw [Distrib.right_distrib, Distrib.left_distrib, Distrib.left_distrib]
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul, e1_mul_e1, e2_mul_e2, e1_mul_e2,
      mul_comm e2Class e1Class, smul_zero, add_zero, zero_add, mul_comm q.1 p.1, mul_comm q.2 p.2]
  map_zero' := by
    change 0 • e1Class + 0 • e2Class = 0
    simp
  map_add' p q := by
    change (p.1 + q.1) • e1Class + (p.2 + q.2) • e2Class =
      (p.1 • e1Class + p.2 • e2Class) + (q.1 • e1Class + q.2 • e2Class)
    simp only [add_nsmul]
    abel

lemma zeroModEquiv : Nonempty ((FGProj.zero (ℤ × ℤ)).mod ≃ₗ[ℤ × ℤ]
    ProdZZ (Fin 0 → ℤ) (Fin 0 → ℤ)) := by
  have h0 : Subsingleton (FGProj.zero (ℤ × ℤ)).mod := by
    dsimp [FGProj.zero, FGProj.mod]
    exact Function.Surjective.subsingleton (Submodule.Quotient.mk_surjective _)
  have h1 : Subsingleton (ProdZZ (Fin 0 → ℤ) (Fin 0 → ℤ)) :=
    ⟨fun x y => ProdZZ.ext (funext fun i => Fin.elim0 i) (funext fun i => Fin.elim0 i)⟩
  exact ⟨LinearEquiv.ofBijective 0
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ _⟩⟩⟩

noncomputable def mkClass (P : FGProj (ℤ × ℤ)) : IsoClass (ℤ × ℤ) := Quotient.mk _ P

lemma nsmul_e1_spec (a : ℕ) :
    ∃ P : FGProj (ℤ × ℤ), mkClass P = a • e1Class ∧
      Nonempty (P.mod ≃ₗ[ℤ × ℤ] ProdZZ (Fin a → ℤ) (Fin 0 → ℤ)) := by
  induction a with
  | zero =>
    exact ⟨FGProj.zero (ℤ × ℤ), by rw [zero_smul]; rfl, zeroModEquiv⟩
  | succ a ih =>
    obtain ⟨P, hP, ⟨eP⟩⟩ := ih
    refine ⟨FGProj.add P e1Proj, ?_, ⟨?_⟩⟩
    · change mkClass P + e1Class = (a + 1) • e1Class
      rw [hP, succ_nsmul]
    · let f1 := (IsoClass.addEquiv P e1Proj).trans (LinearEquiv.prodCongr eP e1ModEquiv)
      let f2 := f1.trans ProdZZ.prodEquiv
      let f3 := f2.trans (ProdZZ.congr (finAddEquiv a 1) (finAddEquiv 0 0))
      exact f3

lemma nsmul_e2_spec (b : ℕ) :
    ∃ Q : FGProj (ℤ × ℤ), mkClass Q = b • e2Class ∧
      Nonempty (Q.mod ≃ₗ[ℤ × ℤ] ProdZZ (Fin 0 → ℤ) (Fin b → ℤ)) := by
  induction b with
  | zero =>
    exact ⟨FGProj.zero (ℤ × ℤ), by rw [zero_smul]; rfl, zeroModEquiv⟩
  | succ b ih =>
    obtain ⟨Q, hQ, ⟨eQ⟩⟩ := ih
    refine ⟨FGProj.add Q e2Proj, ?_, ⟨?_⟩⟩
    · change mkClass Q + e2Class = (b + 1) • e2Class
      rw [hQ, succ_nsmul]
    · let f1 := (IsoClass.addEquiv Q e2Proj).trans (LinearEquiv.prodCongr eQ e2ModEquiv)
      let f2 := f1.trans ProdZZ.prodEquiv
      let f3 := f2.trans (ProdZZ.congr (finAddEquiv 0 0) (finAddEquiv b 1))
      exact f3

lemma fromNatProd_spec (a b : ℕ) :
    ∃ P : FGProj (ℤ × ℤ), mkClass P = fromNatProd (a, b) ∧
      Nonempty (P.mod ≃ₗ[ℤ × ℤ] ProdZZ (Fin a → ℤ) (Fin b → ℤ)) := by
  obtain ⟨P, hP, ⟨eP⟩⟩ := nsmul_e1_spec a
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := nsmul_e2_spec b
  refine ⟨FGProj.add P Q, ?_, ⟨?_⟩⟩
  · change mkClass P + mkClass Q = a • e1Class + b • e2Class
    rw [hP, hQ]
  · let f1 := (IsoClass.addEquiv P Q).trans (LinearEquiv.prodCongr eP eQ)
    let f2 := f1.trans ProdZZ.prodEquiv
    let eA : ((Fin a → ℤ) × (Fin 0 → ℤ)) ≃ₗ[ℤ] (Fin a → ℤ) :=
      LinearEquiv.ofBijective (LinearMap.fst ℤ (Fin a → ℤ) (Fin 0 → ℤ))
        ⟨fun x y h => Prod.ext h (funext fun i => Fin.elim0 i), fun x => ⟨(x, Fin.elim0), rfl⟩⟩
    let eB : ((Fin 0 → ℤ) × (Fin b → ℤ)) ≃ₗ[ℤ] (Fin b → ℤ) :=
      LinearEquiv.ofBijective (LinearMap.snd ℤ (Fin 0 → ℤ) (Fin b → ℤ))
        ⟨fun x y h => Prod.ext (funext fun i => Fin.elim0 i) h, fun y => ⟨(Fin.elim0, y), rfl⟩⟩
    exact f2.trans (ProdZZ.congr eA eB)

lemma fromNatProd_injective : Function.Injective fromNatProd := by
  rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  obtain ⟨P₁, hP₁, ⟨e₁⟩⟩ := fromNatProd_spec a₁ b₁
  obtain ⟨P₂, hP₂, ⟨e₂⟩⟩ := fromNatProd_spec a₂ b₂
  have hq : mkClass P₁ = mkClass P₂ := by
    rw [hP₁, hP₂, h]
  obtain ⟨eP⟩ := Quotient.exact hq
  let e : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ) ≃ₗ[ℤ × ℤ] ProdZZ (Fin a₂ → ℤ) (Fin b₂ → ℤ) :=
    (e₁.symm.trans eP).trans e₂
  have hfst_snd : ∀ x : Fin a₁ → ℤ, (e ⟨x, 0⟩).snd = 0 := by
    intro x
    have h1 : ((1 : ℤ), (0 : ℤ)) • (⟨x, 0⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = ⟨x, 0⟩ :=
      ProdZZ.ext (one_smul ℤ x) (zero_smul ℤ 0)
    have h2 := congrArg ProdZZ.snd (by rw [← map_smul, h1] : ((1 : ℤ), (0 : ℤ)) • e ⟨x, 0⟩ = e ⟨x, 0⟩)
    change (0 : ℤ) • (e ⟨x, 0⟩).snd = (e ⟨x, 0⟩).snd at h2
    rw [zero_smul] at h2
    exact h2.symm
  have hfst_snd' : ∀ y : Fin a₂ → ℤ, (e.symm ⟨y, 0⟩).snd = 0 := by
    intro y
    have h1 : ((1 : ℤ), (0 : ℤ)) • (⟨y, 0⟩ : ProdZZ (Fin a₂ → ℤ) (Fin b₂ → ℤ)) = ⟨y, 0⟩ :=
      ProdZZ.ext (one_smul ℤ y) (zero_smul ℤ 0)
    have h2 := congrArg ProdZZ.snd
      (by rw [← map_smul, h1] : ((1 : ℤ), (0 : ℤ)) • e.symm ⟨y, 0⟩ = e.symm ⟨y, 0⟩)
    change (0 : ℤ) • (e.symm ⟨y, 0⟩).snd = (e.symm ⟨y, 0⟩).snd at h2
    rw [zero_smul] at h2
    exact h2.symm
  let efst : (Fin a₁ → ℤ) ≃ₗ[ℤ] (Fin a₂ → ℤ) :=
    { toFun := fun x => (e ⟨x, 0⟩).fst
      invFun := fun y => (e.symm ⟨y, 0⟩).fst
      left_inv := fun x => by
        dsimp only
        have h0 : (⟨(e ⟨x, 0⟩).fst, 0⟩ : ProdZZ (Fin a₂ → ℤ) (Fin b₂ → ℤ)) = e ⟨x, 0⟩ :=
          ProdZZ.ext rfl (hfst_snd x).symm
        rw [h0, e.symm_apply_apply]
      right_inv := fun y => by
        dsimp only
        have h0 : (⟨(e.symm ⟨y, 0⟩).fst, 0⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = e.symm ⟨y, 0⟩ :=
          ProdZZ.ext rfl (hfst_snd' y).symm
        rw [h0, e.apply_symm_apply]
      map_add' := fun x₁ x₂ => by
        have h0 : (⟨x₁ + x₂, 0⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = ⟨x₁, 0⟩ + ⟨x₂, 0⟩ :=
          ProdZZ.ext rfl (add_zero 0).symm
        rw [h0, map_add]; rfl
      map_smul' := fun r x => by
        have h0 : (⟨r • x, 0⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = ((r, 0) : ℤ × ℤ) • ⟨x, 0⟩ :=
          ProdZZ.ext rfl (zero_smul ℤ 0).symm
        rw [h0, map_smul]; rfl }
  have hsnd_fst : ∀ x : Fin b₁ → ℤ, (e ⟨0, x⟩).fst = 0 := by
    intro x
    have h1 : ((0 : ℤ), (1 : ℤ)) • (⟨0, x⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = ⟨0, x⟩ :=
      ProdZZ.ext (zero_smul ℤ 0) (one_smul ℤ x)
    have h2 := congrArg ProdZZ.fst (by rw [← map_smul, h1] : ((0 : ℤ), (1 : ℤ)) • e ⟨0, x⟩ = e ⟨0, x⟩)
    change (0 : ℤ) • (e ⟨0, x⟩).fst = (e ⟨0, x⟩).fst at h2
    rw [zero_smul] at h2
    exact h2.symm
  have hsnd_fst' : ∀ y : Fin b₂ → ℤ, (e.symm ⟨0, y⟩).fst = 0 := by
    intro y
    have h1 : ((0 : ℤ), (1 : ℤ)) • (⟨0, y⟩ : ProdZZ (Fin a₂ → ℤ) (Fin b₂ → ℤ)) = ⟨0, y⟩ :=
      ProdZZ.ext (zero_smul ℤ 0) (one_smul ℤ y)
    have h2 := congrArg ProdZZ.fst
      (by rw [← map_smul, h1] : ((0 : ℤ), (1 : ℤ)) • e.symm ⟨0, y⟩ = e.symm ⟨0, y⟩)
    change (0 : ℤ) • (e.symm ⟨0, y⟩).fst = (e.symm ⟨0, y⟩).fst at h2
    rw [zero_smul] at h2
    exact h2.symm
  let esnd : (Fin b₁ → ℤ) ≃ₗ[ℤ] (Fin b₂ → ℤ) :=
    { toFun := fun x => (e ⟨0, x⟩).snd
      invFun := fun y => (e.symm ⟨0, y⟩).snd
      left_inv := fun x => by
        dsimp only
        have h0 : (⟨0, (e ⟨0, x⟩).snd⟩ : ProdZZ (Fin a₂ → ℤ) (Fin b₂ → ℤ)) = e ⟨0, x⟩ :=
          ProdZZ.ext (hsnd_fst x).symm rfl
        rw [h0, e.symm_apply_apply]
      right_inv := fun y => by
        dsimp only
        have h0 : (⟨0, (e.symm ⟨0, y⟩).snd⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = e.symm ⟨0, y⟩ :=
          ProdZZ.ext (hsnd_fst' y).symm rfl
        rw [h0, e.apply_symm_apply]
      map_add' := fun x₁ x₂ => by
        have h0 : (⟨0, x₁ + x₂⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = ⟨0, x₁⟩ + ⟨0, x₂⟩ :=
          ProdZZ.ext (add_zero 0).symm rfl
        rw [h0, map_add]; rfl
      map_smul' := fun r x => by
        have h0 : (⟨0, r • x⟩ : ProdZZ (Fin a₁ → ℤ) (Fin b₁ → ℤ)) = ((0, r) : ℤ × ℤ) • ⟨0, x⟩ :=
          ProdZZ.ext (zero_smul ℤ 0).symm rfl
        rw [h0, map_smul]; rfl }
  have ha : a₁ = a₂ := by
    have := LinearEquiv.finrank_eq efst
    simpa [Module.finrank_fin_fun] using this
  have hb : b₁ = b₂ := by
    have := LinearEquiv.finrank_eq esnd
    simpa [Module.finrank_fin_fun] using this
  exact Prod.ext ha hb

lemma zsmul_eq_diag_smul {M : Type} [AddCommGroup M] [Module (ℤ × ℤ) M] (n : ℤ) (m : M) :
    n • m = ((n, n) : ℤ × ℤ) • m := by
  have h : ((n : ℤ) : ℤ × ℤ) = (n, n) := rfl
  rw [← h, Int.cast_smul_eq_zsmul]

lemma fromNatProd_surjective : Function.Surjective fromNatProd := by
  rintro ⟨P⟩
  let M₁ : Submodule ℤ P.mod :=
    { carrier := { m | ((1 : ℤ), (0 : ℤ)) • m = m }
      zero_mem' := smul_zero _
      add_mem' := fun {x y} hx hy => by
        change ((1 : ℤ), (0 : ℤ)) • (x + y) = x + y
        rw [smul_add, hx, hy]
      smul_mem' := fun n {x} hx => by
        change ((1 : ℤ), (0 : ℤ)) • (n • x) = n • x
        rw [zsmul_eq_diag_smul, smul_smul]
        have hc : ((1 : ℤ), (0 : ℤ)) * (n, n) = (n, n) * (1, 0) := mul_comm _ _
        rw [hc, ← smul_smul, hx] }
  let M₂ : Submodule ℤ P.mod :=
    { carrier := { m | ((0 : ℤ), (1 : ℤ)) • m = m }
      zero_mem' := smul_zero _
      add_mem' := fun {x y} hx hy => by
        change ((0 : ℤ), (1 : ℤ)) • (x + y) = x + y
        rw [smul_add, hx, hy]
      smul_mem' := fun n {x} hx => by
        change ((0 : ℤ), (1 : ℤ)) • (n • x) = n • x
        rw [zsmul_eq_diag_smul, smul_smul]
        have hc : ((0 : ℤ), (1 : ℤ)) * (n, n) = (n, n) * (0, 1) := mul_comm _ _
        rw [hc, ← smul_smul, hx] }
  have hsplit : P.mod ≃ₗ[ℤ × ℤ] ProdZZ M₁ M₂ :=
    { toFun := fun m =>
        ⟨⟨((1 : ℤ), (0 : ℤ)) • m, by
            change ((1 : ℤ), (0 : ℤ)) • (((1 : ℤ), (0 : ℤ)) • m) = ((1 : ℤ), (0 : ℤ)) • m
            rw [smul_smul]; rfl⟩,
         ⟨((0 : ℤ), (1 : ℤ)) • m, by
            change ((0 : ℤ), (1 : ℤ)) • (((0 : ℤ), (1 : ℤ)) • m) = ((0 : ℤ), (1 : ℤ)) • m
            rw [smul_smul]; rfl⟩⟩
      invFun := fun x => x.fst.1 + x.snd.1
      left_inv := fun m => by
        change ((1 : ℤ), (0 : ℤ)) • m + ((0 : ℤ), (1 : ℤ)) • m = m
        rw [← add_smul]
        have h1 : ((1 : ℤ), (0 : ℤ)) + ((0 : ℤ), (1 : ℤ)) = 1 := rfl
        rw [h1, one_smul]
      right_inv := fun x => by
        apply ProdZZ.ext
        · apply Subtype.ext
          change ((1 : ℤ), (0 : ℤ)) • (x.fst.1 + x.snd.1) = x.fst.1
          rw [smul_add, x.fst.2]
          have h0 : ((1 : ℤ), (0 : ℤ)) • x.snd.1 = 0 := by
            rw [← x.snd.2, smul_smul]
            have hz : ((1 : ℤ), (0 : ℤ)) * ((0 : ℤ), (1 : ℤ)) = 0 := rfl
            rw [hz, zero_smul]
          rw [h0, add_zero]
        · apply Subtype.ext
          change ((0 : ℤ), (1 : ℤ)) • (x.fst.1 + x.snd.1) = x.snd.1
          rw [smul_add, x.snd.2]
          have h0 : ((0 : ℤ), (1 : ℤ)) • x.fst.1 = 0 := by
            rw [← x.fst.2, smul_smul]
            have hz : ((0 : ℤ), (1 : ℤ)) * ((1 : ℤ), (0 : ℤ)) = 0 := rfl
            rw [hz, zero_smul]
          rw [h0, zero_add]
      map_add' := fun m₁ m₂ => ProdZZ.ext (Subtype.ext (smul_add _ _ _)) (Subtype.ext (smul_add _ _ _))
      map_smul' := fun r m => by
        apply ProdZZ.ext
        · apply Subtype.ext
          change ((1 : ℤ), (0 : ℤ)) • (r • m) = r.1 • (((1 : ℤ), (0 : ℤ)) • m)
          rw [zsmul_eq_diag_smul, smul_smul, smul_smul]
          have h1 : ((1 : ℤ), (0 : ℤ)) * r = (r.1, r.1) * (1, 0) := Prod.ext (by simp) (by simp)
          rw [h1]
        · apply Subtype.ext
          change ((0 : ℤ), (1 : ℤ)) • (r • m) = r.2 • (((0 : ℤ), (1 : ℤ)) • m)
          rw [zsmul_eq_diag_smul, smul_smul, smul_smul]
          have h2 : ((0 : ℤ), (1 : ℤ)) * r = (r.2, r.2) * (0, 1) := Prod.ext (by simp) (by simp)
          rw [h2] }
  have : Module.Projective (ℤ × ℤ) P.mod := P.proj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property P.rel.mkQ LinearMap.id
    (Submodule.Quotient.mk_surjective _)
  have hs_inj : Function.Injective s := fun x y h => by
    have h1 := congrArg P.rel.mkQ h
    have hx : P.rel.mkQ (s x) = x := LinearMap.congr_fun hs x
    have hy : P.rel.mkQ (s y) = y := LinearMap.congr_fun hs y
    rw [hx, hy] at h1
    exact h1
  have : Module.IsTorsionFree ℤ P.mod :=
    Function.Injective.moduleIsTorsionFree s hs_inj (fun n m => map_zsmul s n m)
  have : Module.IsTorsionFree ℤ M₁ :=
    Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective (fun _ _ => rfl)
  have : Module.IsTorsionFree ℤ M₂ :=
    Function.Injective.moduleIsTorsionFree Subtype.val Subtype.val_injective (fun _ _ => rfl)
  let surj₁ : (Fin P.n → ℤ × ℤ) →ₗ[ℤ] M₁ :=
    { toFun := fun v => ⟨((1 : ℤ), (0 : ℤ)) • P.rel.mkQ v, by
        change ((1 : ℤ), (0 : ℤ)) • (((1 : ℤ), (0 : ℤ)) • P.rel.mkQ v) =
          ((1 : ℤ), (0 : ℤ)) • P.rel.mkQ v
        rw [smul_smul]; rfl⟩
      map_add' := fun u v => Subtype.ext (by simp [map_add, smul_add])
      map_smul' := fun n v => Subtype.ext (by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, map_zsmul]
        rw [zsmul_eq_diag_smul, zsmul_eq_diag_smul, smul_smul, smul_smul]
        have hc : ((1 : ℤ), (0 : ℤ)) * (n, n) = (n, n) * (1, 0) := mul_comm _ _
        rw [hc]) }
  have hsurj₁ : Function.Surjective surj₁ := by
    rintro ⟨m, hm⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨v, Subtype.ext hm⟩
  let surj₂ : (Fin P.n → ℤ × ℤ) →ₗ[ℤ] M₂ :=
    { toFun := fun v => ⟨((0 : ℤ), (1 : ℤ)) • P.rel.mkQ v, by
        change ((0 : ℤ), (1 : ℤ)) • (((0 : ℤ), (1 : ℤ)) • P.rel.mkQ v) =
          ((0 : ℤ), (1 : ℤ)) • P.rel.mkQ v
        rw [smul_smul]; rfl⟩
      map_add' := fun u v => Subtype.ext (by simp [map_add, smul_add])
      map_smul' := fun n v => Subtype.ext (by
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, map_zsmul]
        rw [zsmul_eq_diag_smul, zsmul_eq_diag_smul, smul_smul, smul_smul]
        have hc : ((0 : ℤ), (1 : ℤ)) * (n, n) = (n, n) * (0, 1) := mul_comm _ _
        rw [hc]) }
  have hsurj₂ : Function.Surjective surj₂ := by
    rintro ⟨m, hm⟩
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨v, Subtype.ext hm⟩
  have : Module.Finite ℤ M₁ := Module.Finite.of_surjective surj₁ hsurj₁
  have : Module.Finite ℤ M₂ := Module.Finite.of_surjective surj₂ hsurj₂
  obtain ⟨a, b₁⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M₁)
  obtain ⟨b, b₂⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := M₂)
  obtain ⟨Q, hQ, ⟨eQ⟩⟩ := fromNatProd_spec a b
  refine ⟨(a, b), ?_⟩
  rw [← hQ]
  exact Quotient.sound ⟨(eQ.trans (ProdZZ.congr b₁.equivFun.symm b₂.equivFun.symm)).trans hsplit.symm⟩

noncomputable def isoClassZZEquiv : (ℕ × ℕ) ≃+* IsoClass (ℤ × ℤ) :=
  RingEquiv.ofBijective fromNatProd ⟨fromNatProd_injective, fromNatProd_surjective⟩

def grothendieckNatProdEquiv : GrothendieckRing (ℕ × ℕ) ≃+* (ℤ × ℤ) where
  toFun := Quotient.lift (fun x => ((x.1.1 : ℤ) - x.2.1, (x.1.2 : ℤ) - x.2.2)) (by
    rintro ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩ ⟨⟨e₁, e₂⟩, he⟩
    have h1 := congrArg Prod.fst he
    have h2 := congrArg Prod.snd he
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega))
  invFun p := GrothendieckRing.mk (p.1.toNat, p.2.toNat) ((-p.1).toNat, (-p.2).toNat)
  left_inv := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩
    refine Quotient.sound ⟨(0, 0), ?_⟩
    change (((a₁ : ℤ) - b₁).toNat + b₁ + 0, ((a₂ : ℤ) - b₂).toNat + b₂ + 0) =
      (a₁ + (-((a₁ : ℤ) - b₁)).toNat + 0, a₂ + (-((a₂ : ℤ) - b₂)).toNat + 0)
    exact Prod.ext (by omega) (by omega)
  right_inv := by
    rintro ⟨x, y⟩
    change ((x.toNat : ℤ) - (-x).toNat, (y.toNat : ℤ) - (-y).toNat) = (x, y)
    exact Prod.ext (by omega) (by omega)
  map_mul' := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ ⟨⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩⟩
    change ((↑(a₁ * c₁ + b₁ * d₁) - ↑(a₁ * d₁ + b₁ * c₁) : ℤ),
            (↑(a₂ * c₂ + b₂ * d₂) - ↑(a₂ * d₂ + b₂ * c₂) : ℤ)) =
           (((a₁ : ℤ) - b₁) * ((c₁ : ℤ) - d₁), ((a₂ : ℤ) - b₂) * ((c₂ : ℤ) - d₂))
    exact Prod.ext (by push_cast; ring) (by push_cast; ring)
  map_add' := by
    rintro ⟨⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩⟩ ⟨⟨⟨c₁, c₂⟩, ⟨d₁, d₂⟩⟩⟩
    change ((↑(a₁ + c₁) - ↑(b₁ + d₁) : ℤ), (↑(a₂ + c₂) - ↑(b₂ + d₂) : ℤ)) =
           (((a₁ : ℤ) - b₁) + ((c₁ : ℤ) - d₁), ((a₂ : ℤ) - b₂) + ((c₂ : ℤ) - d₂))
    exact Prod.ext (by push_cast; ring) (by push_cast; ring)

noncomputable def k0ZZEquiv : K0 (ℤ × ℤ) ≃+* (ℤ × ℤ) :=
  (grothendieckRingEquiv isoClassZZEquiv.symm).trans grothendieckNatProdEquiv

end ZZComputation

end OMA.P_mo_436592

theorem OMA.solution : type_of% @OMA.S_mo_436592.main := by
  refine ⟨ℤ × ℤ, inferInstance, ?_, 1, Nat.one_pos, ?_⟩
  · have hiter : ∀ k : ℕ, Nonempty ((iterK0 k ⟨ℤ × ℤ, inferInstance⟩).carrier ≃+* (ℤ × ℤ)) := by
      intro k
      induction k with
      | zero => exact ⟨RingEquiv.refl (ℤ × ℤ)⟩
      | succ k ih =>
        obtain ⟨ek⟩ := ih
        exact ⟨(OMA.P_mo_436592.k0Equiv ek).trans OMA.P_mo_436592.k0ZZEquiv⟩
    intro k
    obtain ⟨ek⟩ := hiter k
    refine ⟨?_, ?_⟩
    · intro hsub
      have h01 : ek.symm (0, 0) = ek.symm (1, 0) := Subsingleton.elim _ _
      have h := ek.symm.injective h01
      have h1 := congrArg Prod.fst h
      exact zero_ne_one h1
    · refine ⟨fun f => ?_⟩
      let g : (ℤ × ℤ) ≃+* ℤ := ek.symm.trans f
      have hmul : g (1, 0) * g (0, 1) = 0 := by
        rw [← map_mul]
        have hz : ((1 : ℤ), (0 : ℤ)) * ((0 : ℤ), (1 : ℤ)) = (0, 0) := rfl
        rw [hz]
        exact map_zero g
      rcases mul_eq_zero.mp hmul with h1 | h2
      · have h1' : g (1, 0) = g 0 := by rw [h1, map_zero]
        have h := congrArg Prod.fst (g.injective h1')
        exact one_ne_zero h
      · have h2' : g (0, 1) = g 0 := by rw [h2, map_zero]
        have h := congrArg Prod.snd (g.injective h2')
        exact one_ne_zero h
  · exact ⟨OMA.P_mo_436592.k0ZZEquiv⟩
