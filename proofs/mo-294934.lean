import OMAStatements.S_mo_294934

open CategoryTheory OMA.S_mo_294934

namespace OMA.P_mo_294934

universe u

section Helpers

variable {R : Type u} [CommRing R]

private lemma negOnePow_add_one (n : ℤ) :
    ((n + 1).negOnePow : ℤ) = - (n.negOnePow : ℤ) := by
  rw [Int.negOnePow_add, Int.negOnePow_one]
  simp

private lemma negOnePow_sub_one (n : ℤ) :
    ((n - 1).negOnePow : ℤ) = - (n.negOnePow : ℤ) := by
  have h := negOnePow_add_one (n - 1)
  rw [sub_add_cancel] at h
  omega

private lemma directSum_of_eq {M : Type u} [AddCommGroup M] [Module R M]
    (Q : ℤ → Submodule R M) {i j : ℤ} (hij : i = j) (x : Q i) (y : Q j) (hxy : x.1 = y.1) :
    DirectSum.of (fun n => Q n) i x = DirectSum.of (fun n => Q n) j y := by
  subst hij
  congr 1
  exact Subtype.ext hxy

private lemma isInternal_prod {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    {P : ℤ → Submodule R M} {Q : ℤ → Submodule R N}
    (hP : DirectSum.IsInternal P) (hQ : DirectSum.IsInternal Q) :
    DirectSum.IsInternal (fun n => (P n).prod (Q n)) := by
  let PQ : ℤ → Submodule R (M × N) := fun n => (P n).prod (Q n)
  let fstHom : ∀ n, PQ n →+ P n := fun n =>
    { toFun := fun x => ⟨x.1.1, x.2.1⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let sndHom : ∀ n, PQ n →+ Q n := fun n =>
    { toFun := fun x => ⟨x.1.2, x.2.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let inlHom : ∀ n, P n →+ PQ n := fun n =>
    { toFun := fun x => ⟨(x.1, 0), x.2, (Q n).zero_mem⟩
      map_zero' := rfl
      map_add' := fun _ _ => by ext <;> simp }
  let inrHom : ∀ n, Q n →+ PQ n := fun n =>
    { toFun := fun y => ⟨(0, y.1), (P n).zero_mem, y.2⟩
      map_zero' := rfl
      map_add' := fun _ _ => by ext <;> simp }
  have hfst : ∀ v : DirectSum ℤ (fun n => PQ n),
      (DirectSum.coeAddMonoidHom PQ v).1 =
        DirectSum.coeAddMonoidHom P (DirectSum.map fstHom v) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n x => simp [fstHom]
    | add x y hx hy => simp [hx, hy]
  have hsnd : ∀ v : DirectSum ℤ (fun n => PQ n),
      (DirectSum.coeAddMonoidHom PQ v).2 =
        DirectSum.coeAddMonoidHom Q (DirectSum.map sndHom v) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n x => simp [sndHom]
    | add x y hx hy => simp [hx, hy]
  have hinl : ∀ v : DirectSum ℤ (fun n => P n),
      DirectSum.coeAddMonoidHom PQ (DirectSum.map inlHom v) =
        (DirectSum.coeAddMonoidHom P v, 0) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp; rfl
    | of n x => simp [inlHom]
    | add x y hx hy => simp [hx, hy]
  have hinr : ∀ v : DirectSum ℤ (fun n => Q n),
      DirectSum.coeAddMonoidHom PQ (DirectSum.map inrHom v) =
        (0, DirectSum.coeAddMonoidHom Q v) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp; rfl
    | of n x => simp [inrHom]
    | add x y hx hy => simp [hx, hy]
  constructor
  · intro v₁ v₂ hv
    have h1 : DirectSum.map fstHom v₁ = DirectSum.map fstHom v₂ :=
      hP.1 (by rw [← hfst, ← hfst, hv])
    have h2 : DirectSum.map sndHom v₁ = DirectSum.map sndHom v₂ :=
      hQ.1 (by rw [← hsnd, ← hsnd, hv])
    apply DFinsupp.ext
    intro n
    have h1n : (v₁ n).1.1 = (v₂ n).1.1 := by
      have := congrArg (fun f => (f n).1) h1
      simpa [fstHom] using this
    have h2n : (v₁ n).1.2 = (v₂ n).1.2 := by
      have := congrArg (fun f => (f n).1) h2
      simpa [sndHom] using this
    exact Subtype.ext (Prod.ext h1n h2n)
  · rintro ⟨x, y⟩
    obtain ⟨v₁, hv₁⟩ := hP.2 x
    obtain ⟨v₂, hv₂⟩ := hQ.2 y
    refine ⟨DirectSum.map inlHom v₁ + DirectSum.map inrHom v₂, ?_⟩
    rw [map_add, hinl, hinr, hv₁, hv₂]
    simp

private lemma isInternal_shift {M : Type u} [AddCommGroup M] [Module R M]
    {P : ℤ → Submodule R M} (hP : DirectSum.IsInternal P) (k : ℤ) :
    DirectSum.IsInternal (fun n => P (n + k)) := by
  let Pk : ℤ → Submodule R M := fun n => P (n + k)
  let fwd : DirectSum ℤ (fun n => Pk n) →+ DirectSum ℤ (fun m => P m) :=
    DirectSum.toAddMonoid fun n => DirectSum.of (fun m => P m) (n + k)
  let bwd : DirectSum ℤ (fun m => P m) →+ DirectSum ℤ (fun n => Pk n) :=
    DirectSum.toAddMonoid fun m =>
      (DirectSum.of (fun n => Pk n) (m - k)).comp
        { toFun := fun x => ⟨x.1, by change x.1 ∈ P (m - k + k); rw [sub_add_cancel]; exact x.2⟩
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
  have hcoe : ∀ v : DirectSum ℤ (fun n => Pk n),
      DirectSum.coeAddMonoidHom Pk v = DirectSum.coeAddMonoidHom P (fwd v) := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n x => simp [fwd]
    | add x y hx hy => simp [hx, hy]
  have hbf : ∀ v : DirectSum ℤ (fun n => Pk n), bwd (fwd v) = v := by
    intro v
    induction v using DirectSum.induction_on with
    | zero => simp
    | of n x =>
      simp only [fwd, bwd, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp,
        Function.comp_apply]
      exact directSum_of_eq Pk (add_sub_cancel_right n k) _ x rfl
    | add x y hx hy => simp [hx, hy]
  have hfb : ∀ w : DirectSum ℤ (fun m => P m), fwd (bwd w) = w := by
    intro w
    induction w using DirectSum.induction_on with
    | zero => simp
    | of m x =>
      simp only [fwd, bwd, DirectSum.toAddMonoid_of, AddMonoidHom.coe_comp,
        Function.comp_apply]
      exact directSum_of_eq P (sub_add_cancel m k) _ x rfl
    | add x y hx hy => simp [hx, hy]
  constructor
  · intro v₁ v₂ hv
    have h1 : fwd v₁ = fwd v₂ := hP.1 (by rw [← hcoe, ← hcoe, hv])
    rw [← hbf v₁, ← hbf v₂, h1]
  · intro x
    obtain ⟨w, hw⟩ := hP.2 x
    exact ⟨bwd w, by rw [hcoe, hfb, hw]⟩

private lemma isInternal_shift_sub {M : Type u} [AddCommGroup M] [Module R M]
    {P : ℤ → Submodule R M} (hP : DirectSum.IsInternal P) (k : ℤ) :
    DirectSum.IsInternal (fun n => P (n - k)) := by
  simpa [sub_eq_add_neg] using isInternal_shift hP (-k)

private lemma cohomologyMap_mk {C D : DGComplex R}
    (f : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x)) (n : ℤ)
    (x : cocycles C n) :
    cohomologyMap f hf_piece hf_d n (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (cocyclesMap f hf_piece hf_d n x) :=
  rfl

private lemma cohomologyMap_id (C : DGComplex R) (n : ℤ) :
    cohomologyMap (C := C) (D := C) LinearMap.id (fun _ _ hx => hx) (fun _ => rfl) n =
      LinearMap.id := by
  ext ⟨x, hx⟩
  rfl

private lemma cohomologyMap_comp {C D E : DGComplex R}
    (f : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x))
    (g : D.carrier →ₗ[R] E.carrier)
    (hg_piece : ∀ (n : ℤ) (x : D.carrier), x ∈ D.piece n → g x ∈ E.piece n)
    (hg_d : ∀ x : D.carrier, g (D.d x) = E.d (g x)) (n : ℤ) :
    cohomologyMap (g.comp f)
      (fun m x hx => hg_piece m (f x) (hf_piece m x hx))
      (fun x => by simp [hf_d, hg_d]) n =
      (cohomologyMap g hg_piece hg_d n).comp (cohomologyMap f hf_piece hf_d n) := by
  ext ⟨x, hx⟩
  rfl

private lemma isQuasiIsoMap_id (C : DGComplex R) :
    IsQuasiIsoMap (C := C) (D := C) LinearMap.id (fun _ _ hx => hx) (fun _ => rfl) := by
  intro n
  rw [cohomologyMap_id]
  exact Function.bijective_id

private lemma isQuasiIsoMap_comp {C D E : DGComplex R}
    (f : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x))
    (g : D.carrier →ₗ[R] E.carrier)
    (hg_piece : ∀ (n : ℤ) (x : D.carrier), x ∈ D.piece n → g x ∈ E.piece n)
    (hg_d : ∀ x : D.carrier, g (D.d x) = E.d (g x))
    (hf : IsQuasiIsoMap f hf_piece hf_d)
    (hg : IsQuasiIsoMap g hg_piece hg_d) :
    IsQuasiIsoMap (g.comp f)
      (fun m x hx => hg_piece m (f x) (hf_piece m x hx))
      (fun x => by simp [hf_d, hg_d]) := by
  intro n
  rw [cohomologyMap_comp f hf_piece hf_d g hg_piece hg_d n]
  exact (hg n).comp (hf n)

private lemma cohomologyMap_eq_of_homotopy {C D : DGComplex R}
    (f g : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x))
    (hg_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → g x ∈ D.piece n)
    (hg_d : ∀ x : C.carrier, g (C.d x) = D.d (g x))
    (h : C.carrier →ₗ[R] D.carrier)
    (hh_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → h x ∈ D.piece (n - 1))
    (hh_eq : ∀ x : C.carrier, g x - f x = D.d (h x) + h (C.d x)) (n : ℤ) :
    cohomologyMap f hf_piece hf_d n = cohomologyMap g hg_piece hg_d n := by
  ext ⟨x, hx⟩
  change Submodule.Quotient.mk (cocyclesMap f hf_piece hf_d n ⟨x, hx⟩) =
    Submodule.Quotient.mk (cocyclesMap g hg_piece hg_d n ⟨x, hx⟩)
  symm
  rw [Submodule.Quotient.eq]
  refine ⟨h x, hh_piece n x hx.1, ?_⟩
  have h1 := hh_eq x
  rw [hx.2, map_zero, add_zero] at h1
  exact h1.symm

private lemma isQuasiIsoMap_iff {C D : DGComplex R}
    (f : C.carrier →ₗ[R] D.carrier)
    (hf_piece : ∀ (n : ℤ) (x : C.carrier), x ∈ C.piece n → f x ∈ D.piece n)
    (hf_d : ∀ x : C.carrier, f (C.d x) = D.d (f x)) :
    IsQuasiIsoMap f hf_piece hf_d ↔
      ∀ n : ℤ,
        (∀ x ∈ C.piece n, C.d x = 0 →
          (∃ y ∈ D.piece (n - 1), D.d y = f x) →
          ∃ u ∈ C.piece (n - 1), C.d u = x) ∧
        (∀ y ∈ D.piece n, D.d y = 0 →
          ∃ x ∈ C.piece n, C.d x = 0 ∧ ∃ z ∈ D.piece (n - 1), D.d z = y - f x) := by
  constructor
  · intro hf n
    constructor
    · intro x hxp hxd ⟨y, hyp, hyd⟩
      have h0 : cohomologyMap f hf_piece hf_d n (Submodule.Quotient.mk ⟨x, hxp, hxd⟩) = 0 := by
        rw [cohomologyMap_mk]
        exact (Submodule.Quotient.mk_eq_zero _).2 ⟨y, hyp, hyd⟩
      have hinj := (hf n).1
      have hmk0 : (Submodule.Quotient.mk ⟨x, hxp, hxd⟩ : Cohomology C n) = 0 :=
        hinj (by rw [h0, map_zero])
      exact (Submodule.Quotient.mk_eq_zero _).1 hmk0
    · intro y hyp hyd
      obtain ⟨q, hq⟩ := (hf n).2 (Submodule.Quotient.mk ⟨y, hyp, hyd⟩)
      obtain ⟨⟨x, hxp, hxd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [cohomologyMap_mk, Submodule.Quotient.eq] at hq
      obtain ⟨z, hzp, hzd⟩ := hq
      refine ⟨x, hxp, hxd, -z, (D.piece (n - 1)).neg_mem hzp, ?_⟩
      rw [map_neg, hzd]
      change -(f x - y) = y - f x
      abel
  · intro h n
    constructor
    · intro q₁ q₂ hq
      obtain ⟨⟨x₁, hx₁⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₁
      obtain ⟨⟨x₂, hx₂⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q₂
      rw [cohomologyMap_mk, cohomologyMap_mk, Submodule.Quotient.eq] at hq
      obtain ⟨y, hyp, hyd⟩ := hq
      rw [Submodule.Quotient.eq]
      have hdiffp : x₁ - x₂ ∈ C.piece n := (C.piece n).sub_mem hx₁.1 hx₂.1
      have hdiffd : C.d (x₁ - x₂) = 0 := by rw [map_sub, hx₁.2, hx₂.2, sub_self]
      have hfy : D.d y = f (x₁ - x₂) := by
        rw [map_sub]
        exact hyd
      exact (h n).1 (x₁ - x₂) hdiffp hdiffd ⟨y, hyp, hfy⟩
    · intro q
      obtain ⟨⟨y, hyp, hyd⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      obtain ⟨x, hxp, hxd, z, hzp, hzd⟩ := (h n).2 y hyp hyd
      refine ⟨Submodule.Quotient.mk ⟨x, hxp, hxd⟩, ?_⟩
      rw [cohomologyMap_mk, Submodule.Quotient.eq]
      refine ⟨-z, (D.piece (n - 1)).neg_mem hzp, ?_⟩
      rw [map_neg, hzd]
      change -(y - f x) = f x - y
      abel

private lemma RightDGModHom.ext {A : DGAlgebra R} {M N : RightDGModule A}
    {f g : M ⟶ N} (h : ∀ x : M.carrier, f.toLinearMap x = g.toLinearMap x) : f = g := by
  change RightDGModHom M N at f g
  cases f
  cases g
  congr
  ext x
  exact h x

end Helpers

section HomotopyAndCylinder

variable {R : Type u} [CommRing R] {A : DGAlgebra R}

/-- A right `A`-linear chain homotopy between two morphisms of right dg `A`-modules. -/
private structure RightDGModHomotopy {M N : RightDGModule A} (f g : M ⟶ N) where
  h : M.carrier →ₗ[R] N.carrier
  h_piece : ∀ (n : ℤ) (x : M.carrier), x ∈ M.piece n → h x ∈ N.piece (n - 1)
  h_act : ∀ (x : M.carrier) (a : A.carrier), h (M.act x a) = N.act (h x) a
  h_eq : ∀ x : M.carrier, g.toLinearMap x - f.toLinearMap x = N.d (h x) + h (M.d x)

/-- The homotopy relation on morphisms of right dg `A`-modules. -/
private def dgHomotopic (A : DGAlgebra R) : HomRel (RightDGModule A) :=
  fun _ _ f g => Nonempty (RightDGModHomotopy f g)

private instance instCongruenceDgHomotopic (A : DGAlgebra R) :
    Congruence (dgHomotopic A) where
  equivalence :=
    { refl := fun f =>
        ⟨{ h := 0
           h_piece := fun _ _ _ => (Submodule.zero_mem _)
           h_act := fun _ _ => by simp
           h_eq := fun x => by simp }⟩
      symm := fun ⟨H⟩ =>
        ⟨{ h := -H.h
           h_piece := fun n x hx => (Submodule.neg_mem _ (H.h_piece n x hx))
           h_act := fun x a => by simp [H.h_act]
           h_eq := fun x => by
             have := H.h_eq x
             simp only [LinearMap.neg_apply, map_neg]
             rw [← neg_add, ← this]
             abel }⟩
      trans := by
        rintro f₁ f₂ f₃ ⟨H₁⟩ ⟨H₂⟩
        exact ⟨{ h := H₁.h + H₂.h
                 h_piece := fun n x hx =>
                   Submodule.add_mem _ (H₁.h_piece n x hx) (H₂.h_piece n x hx)
                 h_act := fun x a => by simp [H₁.h_act, H₂.h_act]
                 h_eq := fun x => by
                   have h1 := H₁.h_eq x
                   have h2 := H₂.h_eq x
                   simp only [LinearMap.add_apply, map_add]
                   rw [← sub_add_sub_cancel (f₃.toLinearMap x) (f₂.toLinearMap x) (f₁.toLinearMap x),
                     h2, h1]
                   abel }⟩ }
  comp_left := fun k _ _ ⟨H⟩ =>
    ⟨{ h := H.h.comp k.toLinearMap
       h_piece := fun n x hx => H.h_piece n (k.toLinearMap x) (k.map_piece n x hx)
       h_act := fun x a => by simp [k.map_act, H.h_act]
       h_eq := fun x => by
         change _ - _ = _ + H.h (k.toLinearMap _)
         rw [k.map_d]
         exact H.h_eq (k.toLinearMap x) }⟩
  comp_right := fun k ⟨H⟩ =>
    ⟨{ h := k.toLinearMap.comp H.h
       h_piece := fun n x hx => k.map_piece (n - 1) (H.h x) (H.h_piece n x hx)
       h_act := fun x a => by simp [H.h_act, k.map_act]
       h_eq := fun x => by
         change k.toLinearMap _ - k.toLinearMap _ = _ + k.toLinearMap _
         rw [← map_sub, H.h_eq x, map_add, k.map_d]
         rfl }⟩

/-- The cylinder object `Cyl(M)` of a right dg `A`-module `M`, with underlying graded module
`M ⊕ M ⊕ M[1]`. -/
private def cyl (M : RightDGModule A) : RightDGModule A where
  carrier := M.carrier × (M.carrier × M.carrier)
  addCommGroup := inferInstance
  module := inferInstance
  piece n := (M.piece n).prod ((M.piece n).prod (M.piece (n + 1)))
  isInternal := isInternal_prod M.isInternal (isInternal_prod M.isInternal (isInternal_shift M.isInternal 1))
  d :=
    { toFun := fun p => (M.d p.1 - p.2.2, (M.d p.2.1 + p.2.2, -M.d p.2.2))
      map_add' := fun p q => by
        ext <;> simp [map_add] <;> abel
      map_smul' := fun r p => by
        ext <;> simp [map_smul, smul_add, smul_sub, smul_neg] }
  d_mem := fun n p hp => by
    refine ⟨(M.piece (n + 1)).sub_mem (M.d_mem n p.1 hp.1) hp.2.2,
      (M.piece (n + 1)).add_mem (M.d_mem n p.2.1 hp.2.1) hp.2.2,
      (M.piece (n + 1 + 1)).neg_mem (M.d_mem (n + 1) p.2.2 hp.2.2)⟩
  d_d := fun p => by
    ext <;> simp [M.d_d]
  act :=
    { toFun := fun p =>
        { toFun := fun a => (M.act p.1 a, (M.act p.2.1 a, M.act p.2.2 a))
          map_add' := fun a b => by ext <;> simp
          map_smul' := fun r a => by ext <;> simp }
      map_add' := fun p q => by ext a <;> simp
      map_smul' := fun r p => by ext a <;> simp }
  act_assoc := fun p a b => by
    ext <;> exact M.act_assoc _ a b
  act_mem := fun p q x a hx ha => by
    refine ⟨M.act_mem p q x.1 a hx.1 ha,
      M.act_mem p q x.2.1 a hx.2.1 ha, ?_⟩
    have h1 := M.act_mem (p + 1) q x.2.2 a hx.2.2 ha
    have heq : p + 1 + q = p + q + 1 := by omega
    rwa [heq] at h1
  d_act := fun p x a hx => by
    have h1 := M.d_act p x.1 a hx.1
    have h2 := M.d_act p x.2.1 a hx.2.1
    have h3 := M.d_act (p + 1) x.2.2 a hx.2.2
    rw [negOnePow_add_one p, neg_zsmul] at h3
    ext
    · change M.d (M.act x.1 a) - M.act x.2.2 a =
        M.act (M.d x.1 - x.2.2) a + (p.negOnePow : ℤ) • M.act x.1 (A.d a)
      rw [h1, map_sub, LinearMap.sub_apply]
      abel
    · change M.d (M.act x.2.1 a) + M.act x.2.2 a =
        M.act (M.d x.2.1 + x.2.2) a + (p.negOnePow : ℤ) • M.act x.2.1 (A.d a)
      rw [h2, map_add, LinearMap.add_apply]
      abel
    · change -M.d (M.act x.2.2 a) =
        M.act (-M.d x.2.2) a + (p.negOnePow : ℤ) • M.act x.2.2 (A.d a)
      rw [h3, map_neg, LinearMap.neg_apply]
      abel

private def cylI0 (M : RightDGModule A) : M ⟶ cyl M where
  toLinearMap :=
    { toFun := fun x => (x, (0, 0))
      map_add' := fun x y => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> exact (add_zero 0).symm
      map_smul' := fun r x => by
        refine Prod.ext rfl (Prod.ext ?_ ?_) <;> exact (smul_zero r).symm }
  map_piece := fun n x hx => ⟨hx, (M.piece n).zero_mem, (M.piece (n + 1)).zero_mem⟩
  map_d := fun x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change M.d x = M.d x - 0; simp
    · change (0 : M.carrier) = M.d 0 + 0; simp
    · change (0 : M.carrier) = -M.d 0; simp
  map_act := fun x a => by
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> (change (0 : M.carrier) = M.act 0 a; simp)

private def cylI1 (M : RightDGModule A) : M ⟶ cyl M where
  toLinearMap :=
    { toFun := fun x => (0, (x, 0))
      map_add' := fun x y => by
        refine Prod.ext ?_ (Prod.ext rfl ?_) <;> exact (add_zero 0).symm
      map_smul' := fun r x => by
        refine Prod.ext ?_ (Prod.ext rfl ?_) <;> exact (smul_zero r).symm }
  map_piece := fun n x hx => ⟨(M.piece n).zero_mem, hx, (M.piece (n + 1)).zero_mem⟩
  map_d := fun x => by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change (0 : M.carrier) = M.d 0 - 0; simp
    · change M.d x = M.d x + 0; simp
    · change (0 : M.carrier) = -M.d 0; simp
  map_act := fun x a => by
    refine Prod.ext ?_ (Prod.ext rfl ?_) <;> (change (0 : M.carrier) = M.act 0 a; simp)

private def cylP (M : RightDGModule A) : cyl M ⟶ M where
  toLinearMap :=
    { toFun := fun p => p.1 + p.2.1
      map_add' := fun p q => by
        change (p.1 + q.1) + (p.2.1 + q.2.1) = (p.1 + p.2.1) + (q.1 + q.2.1)
        abel
      map_smul' := fun r p => by
        change r • p.1 + r • p.2.1 = r • (p.1 + p.2.1)
        rw [smul_add] }
  map_piece := fun n p hp => (M.piece n).add_mem hp.1 hp.2.1
  map_d := fun p => by
    change (M.d p.1 - p.2.2) + (M.d p.2.1 + p.2.2) = M.d (p.1 + p.2.1)
    rw [map_add]
    abel
  map_act := fun p a => by
    change M.act p.1 a + M.act p.2.1 a = M.act (p.1 + p.2.1) a
    rw [map_add, LinearMap.add_apply]

private lemma cylI0_comp_cylP (M : RightDGModule A) : cylI0 M ≫ cylP M = 𝟙 M := by
  apply RightDGModHom.ext
  intro x
  change x + 0 = x
  simp

private lemma cylI1_comp_cylP (M : RightDGModule A) : cylI1 M ≫ cylP M = 𝟙 M := by
  apply RightDGModHom.ext
  intro x
  change 0 + x = x
  simp

private lemma cylI0_isQuasiIso (M : RightDGModule A) : quasiIsos A (cylI0 M) := by
  intro n
  have h1 : (cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n).comp
      (cohomologyMap (cylI0 M).toLinearMap (cylI0 M).map_piece (cylI0 M).map_d n) = LinearMap.id := by
    rw [← cohomologyMap_comp]
    have hcomp : (cylP M).toLinearMap.comp (cylI0 M).toLinearMap = LinearMap.id := by
      ext x
      change x + 0 = x
      simp
    convert cohomologyMap_id M.toDGComplex n
  have h2 : (cohomologyMap (cylI0 M).toLinearMap (cylI0 M).map_piece (cylI0 M).map_d n).comp
      (cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n) = LinearMap.id := by
    rw [← cohomologyMap_comp]
    let s : (cyl M).carrier →ₗ[R] (cyl M).carrier :=
      { toFun := fun p => (0, (0, p.2.1))
        map_add' := fun p q => by
          refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> exact (add_zero 0).symm
        map_smul' := fun r p => by
          refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> exact (smul_zero r).symm }
    have hs_piece : ∀ m p, p ∈ (cyl M).piece m → s p ∈ (cyl M).piece (m - 1) := by
      intro m p hp
      refine ⟨(M.piece (m - 1)).zero_mem, (M.piece (m - 1)).zero_mem, ?_⟩
      have heq : m - 1 + 1 = m := sub_add_cancel m 1
      rw [heq]
      exact hp.2.1
    have hs_eq : ∀ p : (cyl M).carrier,
        (LinearMap.id : (cyl M).carrier →ₗ[R] (cyl M).carrier) p -
          ((cylI0 M).toLinearMap.comp (cylP M).toLinearMap) p =
          (cyl M).d (s p) + s ((cyl M).d p) := by
      intro p
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change p.1 - (p.1 + p.2.1) = (M.d 0 - p.2.1) + 0
        simp
      · change p.2.1 - 0 = (M.d 0 + p.2.1) + 0
        simp
      · change p.2.2 - 0 = -M.d p.2.1 + (M.d p.2.1 + p.2.2)
        abel
    rw [cohomologyMap_eq_of_homotopy _ (LinearMap.id : (cyl M).carrier →ₗ[R] (cyl M).carrier)
      _ _ (fun _ _ hx => hx) (fun _ => rfl) s hs_piece hs_eq n, cohomologyMap_id]
  refine ⟨Function.LeftInverse.injective (g := cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n) ?_,
    Function.RightInverse.surjective (g := cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n) ?_⟩
  · intro x
    exact LinearMap.congr_fun h1 x
  · intro y
    exact LinearMap.congr_fun h2 y

private lemma cylI1_isQuasiIso (M : RightDGModule A) : quasiIsos A (cylI1 M) := by
  intro n
  have h1 : (cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n).comp
      (cohomologyMap (cylI1 M).toLinearMap (cylI1 M).map_piece (cylI1 M).map_d n) = LinearMap.id := by
    rw [← cohomologyMap_comp]
    have hcomp : (cylP M).toLinearMap.comp (cylI1 M).toLinearMap = LinearMap.id := by
      ext x
      change 0 + x = x
      simp
    convert cohomologyMap_id M.toDGComplex n
  have h2 : (cohomologyMap (cylI1 M).toLinearMap (cylI1 M).map_piece (cylI1 M).map_d n).comp
      (cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n) = LinearMap.id := by
    rw [← cohomologyMap_comp]
    let s : (cyl M).carrier →ₗ[R] (cyl M).carrier :=
      { toFun := fun p => (0, (0, -p.1))
        map_add' := fun p q => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · exact (add_zero 0).symm
          · exact (add_zero 0).symm
          · change -(p.1 + q.1) = -p.1 + -q.1; abel
        map_smul' := fun r p => by
          refine Prod.ext ?_ (Prod.ext ?_ ?_)
          · exact (smul_zero r).symm
          · exact (smul_zero r).symm
          · change -(r • p.1) = r • (-p.1); rw [smul_neg] }
    have hs_piece : ∀ m p, p ∈ (cyl M).piece m → s p ∈ (cyl M).piece (m - 1) := by
      intro m p hp
      refine ⟨(M.piece (m - 1)).zero_mem, (M.piece (m - 1)).zero_mem, ?_⟩
      have heq : m - 1 + 1 = m := sub_add_cancel m 1
      rw [heq]
      exact (M.piece m).neg_mem hp.1
    have hs_eq : ∀ p : (cyl M).carrier,
        (LinearMap.id : (cyl M).carrier →ₗ[R] (cyl M).carrier) p -
          ((cylI1 M).toLinearMap.comp (cylP M).toLinearMap) p =
          (cyl M).d (s p) + s ((cyl M).d p) := by
      intro p
      refine Prod.ext ?_ (Prod.ext ?_ ?_)
      · change p.1 - 0 = (M.d 0 - -p.1) + 0
        simp
      · change p.2.1 - (p.1 + p.2.1) = (M.d 0 + -p.1) + 0
        simp
      · change p.2.2 - 0 = -M.d (-p.1) + -(M.d p.1 - p.2.2)
        rw [map_neg, neg_neg]
        abel
    rw [cohomologyMap_eq_of_homotopy _ (LinearMap.id : (cyl M).carrier →ₗ[R] (cyl M).carrier)
      _ _ (fun _ _ hx => hx) (fun _ => rfl) s hs_piece hs_eq n, cohomologyMap_id]
  refine ⟨Function.LeftInverse.injective (g := cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n) ?_,
    Function.RightInverse.surjective (g := cohomologyMap (cylP M).toLinearMap (cylP M).map_piece (cylP M).map_d n) ?_⟩
  · intro x
    exact LinearMap.congr_fun h1 x
  · intro y
    exact LinearMap.congr_fun h2 y

private def cylHom {M N : RightDGModule A} {f g : M ⟶ N} (H : RightDGModHomotopy f g) :
    cyl M ⟶ N where
  toLinearMap :=
    { toFun := fun p => f.toLinearMap p.1 + g.toLinearMap p.2.1 + H.h p.2.2
      map_add' := fun p q => by
        change f.toLinearMap (p.1 + q.1) + g.toLinearMap (p.2.1 + q.2.1) + H.h (p.2.2 + q.2.2) =
          (f.toLinearMap p.1 + g.toLinearMap p.2.1 + H.h p.2.2) +
            (f.toLinearMap q.1 + g.toLinearMap q.2.1 + H.h q.2.2)
        rw [map_add, map_add, map_add]
        abel
      map_smul' := fun r p => by
        change f.toLinearMap (r • p.1) + g.toLinearMap (r • p.2.1) + H.h (r • p.2.2) =
          r • (f.toLinearMap p.1 + g.toLinearMap p.2.1 + H.h p.2.2)
        rw [map_smul, map_smul, map_smul, smul_add, smul_add] }
  map_piece := fun n p hp => by
    have h1 := f.map_piece n p.1 hp.1
    have h2 := g.map_piece n p.2.1 hp.2.1
    have h3 := H.h_piece (n + 1) p.2.2 hp.2.2
    rw [add_sub_cancel_right] at h3
    exact (N.piece n).add_mem ((N.piece n).add_mem h1 h2) h3
  map_d := fun p => by
    change f.toLinearMap (M.d p.1 - p.2.2) + g.toLinearMap (M.d p.2.1 + p.2.2) + H.h (-M.d p.2.2) =
      N.d (f.toLinearMap p.1 + g.toLinearMap p.2.1 + H.h p.2.2)
    have hH := H.h_eq p.2.2
    rw [map_sub, map_add, map_neg, f.map_d, g.map_d, map_add, map_add]
    have hD : N.d (H.h p.2.2) = g.toLinearMap p.2.2 - f.toLinearMap p.2.2 - H.h (M.d p.2.2) := by
      rw [hH]
      abel
    rw [hD]
    abel
  map_act := fun p a => by
    change f.toLinearMap (M.act p.1 a) + g.toLinearMap (M.act p.2.1 a) + H.h (M.act p.2.2 a) =
      N.act (f.toLinearMap p.1 + g.toLinearMap p.2.1 + H.h p.2.2) a
    rw [f.map_act, g.map_act, H.h_act, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]

private lemma cylI0_comp_cylHom {M N : RightDGModule A} {f g : M ⟶ N}
    (H : RightDGModHomotopy f g) : cylI0 M ≫ cylHom H = f := by
  apply RightDGModHom.ext
  intro x
  change f.toLinearMap x + g.toLinearMap 0 + H.h 0 = f.toLinearMap x
  simp

private lemma cylI1_comp_cylHom {M N : RightDGModule A} {f g : M ⟶ N}
    (H : RightDGModHomotopy f g) : cylI1 M ≫ cylHom H = g := by
  apply RightDGModHom.ext
  intro x
  change f.toLinearMap 0 + g.toLinearMap x + H.h 0 = g.toLinearMap x
  simp

/-- Functoriality of `inducedDGAlgebra`: a right dg `A`-module map `q : N ⟶ M` induces a
dg algebra morphism `inducedDGAlgebra (q ≫ f) → inducedDGAlgebra f`, which is a
quasi-isomorphism whenever `q` is. -/
private def inducedDGAlgebraMap {N M : RightDGModule A} (q : N ⟶ M)
    (f : M ⟶ A.asRightModule) :
    DGAlgHom (inducedDGAlgebra (q ≫ f)) (inducedDGAlgebra f) where
  toLinearMap := q.toLinearMap
  map_piece := q.map_piece
  map_d := q.map_d
  map_mul := fun x y => by
    change q.toLinearMap (N.act x (f.toLinearMap (q.toLinearMap y))) =
      M.act (q.toLinearMap x) (f.toLinearMap (q.toLinearMap y))
    exact q.map_act x (f.toLinearMap (q.toLinearMap y))

private lemma inducedDGAlgebraMap_isQuasiIso {N M : RightDGModule A} (q : N ⟶ M)
    (f : M ⟶ A.asRightModule) (hq : quasiIsos A q) :
    (inducedDGAlgebraMap q f).IsQuasiIso :=
  hq

private lemma quasiIsomorphic_of_comp {N M : RightDGModule A} (q : N ⟶ M)
    (f : M ⟶ A.asRightModule) (hq : quasiIsos A q) :
    DGAlgebra.QuasiIsomorphic (inducedDGAlgebra (q ≫ f)) (inducedDGAlgebra f) :=
  Relation.EqvGen.rel _ _ ⟨inducedDGAlgebraMap q f, inducedDGAlgebraMap_isQuasiIso q f hq⟩

private lemma quasiIsomorphic_of_comp_eq {N M : RightDGModule A} (q : N ⟶ M)
    (f : M ⟶ A.asRightModule) (f' : N ⟶ A.asRightModule)
    (heq : q ≫ f = f') (hq : quasiIsos A q) :
    DGAlgebra.QuasiIsomorphic (inducedDGAlgebra f') (inducedDGAlgebra f) := by
  subst heq
  exact quasiIsomorphic_of_comp q f hq

private lemma quasiIsomorphic_of_homotopic {M : RightDGModule A}
    {f g : M ⟶ A.asRightModule} (H : RightDGModHomotopy f g) :
    DGAlgebra.QuasiIsomorphic (inducedDGAlgebra f) (inducedDGAlgebra g) := by
  have h0 : DGAlgebra.QuasiIsomorphic (inducedDGAlgebra f) (inducedDGAlgebra (cylHom H)) :=
    quasiIsomorphic_of_comp_eq (cylI0 M) (cylHom H) f (cylI0_comp_cylHom H) (cylI0_isQuasiIso M)
  have h1 : DGAlgebra.QuasiIsomorphic (inducedDGAlgebra g) (inducedDGAlgebra (cylHom H)) :=
    quasiIsomorphic_of_comp_eq (cylI1 M) (cylHom H) g (cylI1_comp_cylHom H) (cylI1_isQuasiIso M)
  exact Relation.EqvGen.trans _ _ _ h0 (Relation.EqvGen.symm _ _ h1)

end HomotopyAndCylinder

section CalculusOfFractions

variable {R : Type u} [CommRing R] {A : DGAlgebra R}

/-- The zero right dg `A`-module. -/
private def zeroMod (A : DGAlgebra R) : RightDGModule A where
  carrier := PUnit.{u + 1}
  addCommGroup := inferInstance
  module := inferInstance
  piece := fun _ : ℤ => (⊥ : Submodule R PUnit.{u + 1})
  isInternal :=
    ⟨fun _ _ _ => Subsingleton.elim _ _,
     fun _ => ⟨DirectSum.of (fun _ : ℤ => (⊥ : Submodule R PUnit.{u + 1})) 0 ⟨PUnit.unit, rfl⟩,
       Subsingleton.elim _ _⟩⟩
  d := 0
  d_mem := fun _ _ _ => rfl
  d_d := fun _ => rfl
  act := 0
  act_assoc := fun _ _ _ => rfl
  act_mem := fun _ _ _ _ _ _ => rfl
  d_act := fun _ _ _ _ => rfl

private def zeroTo (M : RightDGModule A) : zeroMod A ⟶ M where
  toLinearMap := 0
  map_piece := fun n _ _ => (M.piece n).zero_mem
  map_d := fun _ => (map_zero M.d).symm
  map_act := fun _ a => by simp

private def toZero (M : RightDGModule A) : M ⟶ zeroMod A where
  toLinearMap := 0
  map_piece := fun _ _ _ => rfl
  map_d := fun _ => rfl
  map_act := fun _ _ => rfl

/-- The homotopy pullback `X ×^h_{Y'} Y` of `f : X ⟶ Y'` and `s : Y ⟶ Y'`. -/
private def hPullback {X Y Y' : RightDGModule A} (f : X ⟶ Y') (s : Y ⟶ Y') :
    RightDGModule A where
  carrier := X.carrier × (Y.carrier × Y'.carrier)
  addCommGroup := inferInstance
  module := inferInstance
  piece n := (X.piece n).prod ((Y.piece n).prod (Y'.piece (n - 1)))
  isInternal := isInternal_prod X.isInternal
    (isInternal_prod Y.isInternal (isInternal_shift_sub Y'.isInternal 1))
  d :=
    { toFun := fun p => (X.d p.1, (Y.d p.2.1, f.toLinearMap p.1 - s.toLinearMap p.2.1 - Y'.d p.2.2))
      map_add' := fun p q => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [map_add]
        · simp [map_add]
        · simp [map_add]; abel
      map_smul' := fun r p => by
        refine Prod.ext ?_ (Prod.ext ?_ ?_)
        · simp [map_smul]
        · simp [map_smul]
        · simp [map_smul, smul_sub] }
  d_mem := fun n p hp => by
    refine ⟨X.d_mem n p.1 hp.1, Y.d_mem n p.2.1 hp.2.1, ?_⟩
    have h1 : f.toLinearMap p.1 ∈ Y'.piece (n + 1 - 1) := by
      rw [add_sub_cancel_right]
      exact f.map_piece n p.1 hp.1
    have h2 : s.toLinearMap p.2.1 ∈ Y'.piece (n + 1 - 1) := by
      rw [add_sub_cancel_right]
      exact s.map_piece n p.2.1 hp.2.1
    have h3 : Y'.d p.2.2 ∈ Y'.piece (n + 1 - 1) := by
      rw [add_sub_cancel_right]
      have hd := Y'.d_mem (n - 1) p.2.2 hp.2.2
      rwa [sub_add_cancel] at hd
    exact (Y'.piece (n + 1 - 1)).sub_mem ((Y'.piece (n + 1 - 1)).sub_mem h1 h2) h3
  d_d := fun p => by
    ext
    · exact X.d_d p.1
    · exact Y.d_d p.2.1
    · change f.toLinearMap (X.d p.1) - s.toLinearMap (Y.d p.2.1) -
        Y'.d (f.toLinearMap p.1 - s.toLinearMap p.2.1 - Y'.d p.2.2) = 0
      rw [f.map_d, s.map_d, map_sub, map_sub, Y'.d_d]
      abel
  act :=
    { toFun := fun p =>
        { toFun := fun a => (X.act p.1 a, (Y.act p.2.1 a, Y'.act p.2.2 a))
          map_add' := fun a b => by ext <;> simp
          map_smul' := fun r a => by ext <;> simp }
      map_add' := fun p q => by ext a <;> simp
      map_smul' := fun r p => by ext a <;> simp }
  act_assoc := fun p a b => by
    ext
    · exact X.act_assoc p.1 a b
    · exact Y.act_assoc p.2.1 a b
    · exact Y'.act_assoc p.2.2 a b
  act_mem := fun p q x a hx ha => by
    refine ⟨X.act_mem p q x.1 a hx.1 ha, Y.act_mem p q x.2.1 a hx.2.1 ha, ?_⟩
    have h1 := Y'.act_mem (p - 1) q x.2.2 a hx.2.2 ha
    have heq : p - 1 + q = p + q - 1 := by omega
    rwa [heq] at h1
  d_act := fun p x a hx => by
    have h1 := X.d_act p x.1 a hx.1
    have h2 := Y.d_act p x.2.1 a hx.2.1
    have h3 := Y'.d_act (p - 1) x.2.2 a hx.2.2
    rw [negOnePow_sub_one p, neg_zsmul] at h3
    ext
    · exact h1
    · exact h2
    · change f.toLinearMap (X.act x.1 a) - s.toLinearMap (Y.act x.2.1 a) -
        Y'.d (Y'.act x.2.2 a) =
        Y'.act (f.toLinearMap x.1 - s.toLinearMap x.2.1 - Y'.d x.2.2) a +
          (p.negOnePow : ℤ) • Y'.act x.2.2 (A.d a)
      rw [f.map_act, s.map_act, h3, map_sub, map_sub, LinearMap.sub_apply, LinearMap.sub_apply]
      abel

private def hPullbackFst {X Y Y' : RightDGModule A} (f : X ⟶ Y') (s : Y ⟶ Y') :
    hPullback f s ⟶ X where
  toLinearMap :=
    { toFun := fun p => p.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_piece := fun _ _ hp => hp.1
  map_d := fun _ => rfl
  map_act := fun _ _ => rfl

private def hPullbackSnd {X Y Y' : RightDGModule A} (f : X ⟶ Y') (s : Y ⟶ Y') :
    hPullback f s ⟶ Y where
  toLinearMap :=
    { toFun := fun p => p.2.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_piece := fun _ _ hp => hp.2.1
  map_d := fun _ => rfl
  map_act := fun _ _ => rfl

private def hPullbackHomotopy {X Y Y' : RightDGModule A} (f : X ⟶ Y') (s : Y ⟶ Y') :
    RightDGModHomotopy (hPullbackSnd f s ≫ s) (hPullbackFst f s ≫ f) where
  h :=
    { toFun := fun p => p.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  h_piece := fun _ _ hp => hp.2.2
  h_act := fun _ _ => rfl
  h_eq := fun p => by
    change f.toLinearMap p.1 - s.toLinearMap p.2.1 =
      Y'.d p.2.2 + (f.toLinearMap p.1 - s.toLinearMap p.2.1 - Y'.d p.2.2)
    abel

private lemma hPullbackFst_isQuasiIso {X Y Y' : RightDGModule A} (f : X ⟶ Y') (s : Y ⟶ Y')
    (hs : quasiIsos A s) : quasiIsos A (hPullbackFst f s) := by
  have hs' := (isQuasiIsoMap_iff s.toLinearMap s.map_piece s.map_d).1 hs
  rw [quasiIsos, isQuasiIsoMap_iff]
  intro n
  constructor
  · rintro ⟨x, y, z⟩ ⟨hxp, hyp, hzp⟩ hdz ⟨u, hup, hud⟩
    have hdx : X.d x = 0 := congrArg Prod.fst hdz
    have hdy : Y.d y = 0 := congrArg (fun p => p.2.1) hdz
    have hfz : f.toLinearMap x - s.toLinearMap y - Y'.d z = 0 :=
      congrArg (fun p => p.2.2) hdz
    have hsy : Y'.d (f.toLinearMap u - z) = s.toLinearMap y := by
      change X.d u = x at hud
      rw [map_sub, ← f.map_d, hud, ← sub_eq_zero]
      have := hfz
      abel_nf at this ⊢
      exact this
    have hfu_z_mem : f.toLinearMap u - z ∈ Y'.piece (n - 1) :=
      (Y'.piece (n - 1)).sub_mem (f.map_piece (n - 1) u hup) hzp
    obtain ⟨v, hvp, hvd⟩ := (hs' n).1 y hyp hdy ⟨f.toLinearMap u - z, hfu_z_mem, hsy⟩
    let w' : Y'.carrier := f.toLinearMap u - s.toLinearMap v - z
    have hw'p : w' ∈ Y'.piece (n - 1) :=
      (Y'.piece (n - 1)).sub_mem
        ((Y'.piece (n - 1)).sub_mem (f.map_piece (n - 1) u hup) (s.map_piece (n - 1) v hvp)) hzp
    have hw'd : Y'.d w' = 0 := by
      dsimp only [w']
      rw [map_sub, map_sub, ← f.map_d, ← s.map_d, hud, hvd]
      exact hfz
    obtain ⟨v₀, hv₀p, hv₀d, w, hwp, hwd⟩ := (hs' (n - 1)).2 w' hw'p hw'd
    refine ⟨(u, (v + v₀, w)), ⟨hup, (Y.piece (n - 1)).add_mem hvp hv₀p, hwp⟩, ?_⟩
    refine Prod.ext hud (Prod.ext ?_ ?_)
    · change Y.d (v + v₀) = y
      rw [map_add, hvd, hv₀d, add_zero]
    · change f.toLinearMap u - s.toLinearMap (v + v₀) - Y'.d w = z
      rw [map_add, hwd]
      dsimp only [w']
      abel
  · intro x hxp hxd
    have hfxp : f.toLinearMap x ∈ Y'.piece n := f.map_piece n x hxp
    have hfxd : Y'.d (f.toLinearMap x) = 0 := by rw [← f.map_d, hxd, map_zero]
    obtain ⟨y, hyp, hyd, z, hzp, hzd⟩ := (hs' n).2 (f.toLinearMap x) hfxp hfxd
    refine ⟨(x, (y, z)), ⟨hxp, hyp, hzp⟩, ?_, 0, (X.piece (n - 1)).zero_mem, ?_⟩
    · refine Prod.ext hxd (Prod.ext hyd ?_)
      change f.toLinearMap x - s.toLinearMap y - Y'.d z = 0
      rw [hzd, sub_self]
    · change X.d 0 = x - x
      rw [map_zero, sub_self]

private lemma zeroTo_isQuasiIso_of_toZero {K : RightDGModule A}
    (hK : quasiIsos A (toZero K)) : quasiIsos A (zeroTo K) := by
  have hK' := (isQuasiIsoMap_iff (toZero K).toLinearMap (toZero K).map_piece (toZero K).map_d).1 hK
  rw [quasiIsos, isQuasiIsoMap_iff]
  intro n
  constructor
  · intro x _ _ _
    exact ⟨PUnit.unit, rfl, rfl⟩
  · intro y hyp hyd
    have h0 : ∃ z ∈ (zeroMod A).piece (n - 1), (zeroMod A).d z = (toZero K).toLinearMap y :=
      ⟨PUnit.unit, rfl, rfl⟩
    obtain ⟨u, hup, hud⟩ := (hK' n).1 y hyp hyd h0
    refine ⟨PUnit.unit, rfl, rfl, u, hup, ?_⟩
    change K.d u = y - 0
    rw [sub_zero]
    exact hud

/-- The homotopy category `K(A)` of right dg `A`-modules. -/
private abbrev HomotopyCat (A : DGAlgebra R) :=
  CategoryTheory.Quotient (dgHomotopic A)

private abbrev toHomotopy (A : DGAlgebra R) : RightDGModule A ⥤ HomotopyCat A :=
  CategoryTheory.Quotient.functor (dgHomotopic A)

/-- Quasi-isomorphisms in the homotopy category `K(A)`. -/
private def quasiIsosK (A : DGAlgebra R) : MorphismProperty (HomotopyCat A) :=
  fun X Y => Quot.lift (fun f : X.as ⟶ Y.as => quasiIsos A f) (by
    intro f g hfg
    apply propext
    have hhom : dgHomotopic A f g :=
      (CategoryTheory.Quotient.functor_map_eq_iff (dgHomotopic A) f g).1 (Quot.sound hfg)
    obtain ⟨H⟩ := hhom
    have heq : ∀ n,
        cohomologyMap f.toLinearMap f.map_piece f.map_d n =
          cohomologyMap g.toLinearMap g.map_piece g.map_d n :=
      cohomologyMap_eq_of_homotopy f.toLinearMap g.toLinearMap f.map_piece f.map_d
        g.map_piece g.map_d H.h H.h_piece H.h_eq
    constructor
    · intro hf n
      rw [← heq n]
      exact hf n
    · intro hg n
      rw [heq n]
      exact hg n)

private lemma quasiIsosK_map_iff {M N : RightDGModule A} (f : M ⟶ N) :
    quasiIsosK A ((toHomotopy A).map f) ↔ quasiIsos A f :=
  Iff.rfl

private instance instIsMultiplicativeQuasiIsosK (A : DGAlgebra R) :
    (quasiIsosK A).IsMultiplicative where
  id_mem X := isQuasiIsoMap_id X.as.toDGComplex
  comp_mem := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Z⟩ ⟨f⟩ ⟨g⟩ hf hg
    exact isQuasiIsoMap_comp f.toLinearMap f.map_piece f.map_d
      g.toLinearMap g.map_piece g.map_d hf hg

private instance instHasRightCalculusOfFractions (A : DGAlgebra R) :
    (quasiIsosK A).HasRightCalculusOfFractions where
  exists_rightFraction := by
    intro X Y φ
    rcases X with ⟨X⟩
    rcases Y with ⟨Y⟩
    obtain ⟨Y', f, s, hs, rfl⟩ := φ.cases
    rcases Y' with ⟨Y'⟩
    rcases f with ⟨f⟩
    rcases s with ⟨s⟩
    have hs' : quasiIsos A s := hs
    let P := hPullback f s
    let t : P ⟶ X := hPullbackFst f s
    let g : P ⟶ Y := hPullbackSnd f s
    have ht : quasiIsos A t := hPullbackFst_isQuasiIso f s hs'
    refine ⟨MorphismProperty.RightFraction.mk (X' := (toHomotopy A).obj P)
      ((toHomotopy A).map t) ht ((toHomotopy A).map g), ?_⟩
    change (toHomotopy A).map (t ≫ f) = (toHomotopy A).map (g ≫ s)
    symm
    exact (CategoryTheory.Quotient.functor_map_eq_iff (dgHomotopic A) _ _).2
      ⟨hPullbackHomotopy f s⟩
  ext := by
    rintro ⟨X⟩ ⟨Y⟩ ⟨Y'⟩ ⟨f₁⟩ ⟨f₂⟩ ⟨s⟩ hs hcomp
    have hs' : quasiIsos A s := hs
    have hhom : dgHomotopic A (f₂ ≫ s) (f₁ ≫ s) := by
      have : (toHomotopy A).map (f₂ ≫ s) = (toHomotopy A).map (f₁ ≫ s) := hcomp.symm
      exact (CategoryTheory.Quotient.functor_map_eq_iff (dgHomotopic A) _ _).1 this
    obtain ⟨H⟩ := hhom
    let K := hPullback (zeroTo Y') s
    have hK_fst : quasiIsos A (hPullbackFst (zeroTo Y') s) :=
      hPullbackFst_isQuasiIso (zeroTo Y') s hs'
    have hK_toZero : hPullbackFst (zeroTo Y') s = toZero K := by
      apply RightDGModHom.ext
      intro _
      rfl
    have hK_zeroTo : quasiIsos A (zeroTo K) :=
      zeroTo_isQuasiIso_of_toZero (hK_toZero ▸ hK_fst)
    let α : X ⟶ K :=
      { toLinearMap :=
          { toFun := fun x => (PUnit.unit, (f₁.toLinearMap x - f₂.toLinearMap x, -H.h x))
            map_add' := fun x₁ x₂ => by
              refine Prod.ext rfl (Prod.ext ?_ ?_)
              · change f₁.toLinearMap (x₁ + x₂) - f₂.toLinearMap (x₁ + x₂) =
                  (f₁.toLinearMap x₁ - f₂.toLinearMap x₁) + (f₁.toLinearMap x₂ - f₂.toLinearMap x₂)
                rw [map_add, map_add]
                abel
              · change -H.h (x₁ + x₂) = -H.h x₁ + -H.h x₂
                rw [map_add]
                abel
            map_smul' := fun r x => by
              refine Prod.ext rfl (Prod.ext ?_ ?_)
              · change f₁.toLinearMap (r • x) - f₂.toLinearMap (r • x) =
                  r • (f₁.toLinearMap x - f₂.toLinearMap x)
                rw [map_smul, map_smul, smul_sub]
              · change -H.h (r • x) = r • (-H.h x)
                rw [map_smul, smul_neg] }
        map_piece := fun n x hx =>
          ⟨rfl, (Y.piece n).sub_mem (f₁.map_piece n x hx) (f₂.map_piece n x hx),
            (Y'.piece (n - 1)).neg_mem (H.h_piece n x hx)⟩
        map_d := fun x => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · change f₁.toLinearMap (X.d x) - f₂.toLinearMap (X.d x) =
              Y.d (f₁.toLinearMap x - f₂.toLinearMap x)
            rw [f₁.map_d, f₂.map_d, map_sub]
          · change -H.h (X.d x) =
              0 - s.toLinearMap (f₁.toLinearMap x - f₂.toLinearMap x) - Y'.d (-H.h x)
            have hH := H.h_eq x
            change s.toLinearMap (f₁.toLinearMap x) - s.toLinearMap (f₂.toLinearMap x) =
              Y'.d (H.h x) + H.h (X.d x) at hH
            rw [map_sub, map_neg, hH]
            abel
        map_act := fun x a => by
          refine Prod.ext rfl (Prod.ext ?_ ?_)
          · change f₁.toLinearMap (X.act x a) - f₂.toLinearMap (X.act x a) =
              Y.act (f₁.toLinearMap x - f₂.toLinearMap x) a
            rw [f₁.map_act, f₂.map_act, map_sub, LinearMap.sub_apply]
          · change -H.h (X.act x a) = Y'.act (-H.h x) a
            rw [H.h_act, map_neg, LinearMap.neg_apply] }
    let X' := hPullback α (zeroTo K)
    let t : X' ⟶ X := hPullbackFst α (zeroTo K)
    have ht : quasiIsos A t := hPullbackFst_isQuasiIso α (zeroTo K) hK_zeroTo
    refine ⟨(toHomotopy A).obj X', (toHomotopy A).map t, ht, ?_⟩
    change (toHomotopy A).map (t ≫ f₁) = (toHomotopy A).map (t ≫ f₂)
    symm
    refine (CategoryTheory.Quotient.functor_map_eq_iff (dgHomotopic A) _ _).2 ?_
    refine ⟨{ h :=
                { toFun := fun p => p.2.2.2.1
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }
              h_piece := fun _ p hp => hp.2.2.2.1
              h_act := fun _ _ => rfl
              h_eq := fun p => by
                change f₁.toLinearMap p.1 - f₂.toLinearMap p.1 =
                  Y.d p.2.2.2.1 + ((f₁.toLinearMap p.1 - f₂.toLinearMap p.1) - 0 - Y.d p.2.2.2.1)
                abel }⟩

end CalculusOfFractions

private theorem main_proof {R : Type u} [CommRing R] (A : DGAlgebra R) (M : RightDGModule A)
    (f g : M ⟶ A.asRightModule) (hfg : (toDerived A).map f = (toDerived A).map g) :
    DGAlgebra.QuasiIsomorphic (inducedDGAlgebra f) (inducedDGAlgebra g) := by
  let G : RightDGModule A ⥤ (quasiIsosK A).Localization :=
    toHomotopy A ⋙ (quasiIsosK A).Q
  have hG : (quasiIsos A).IsInvertedBy G := by
    intro X Y w hw
    exact Localization.inverts (quasiIsosK A).Q (quasiIsosK A) ((toHomotopy A).map w) hw
  have hfac : (quasiIsos A).Q ⋙ Localization.Construction.lift G hG = G :=
    Localization.Construction.fac G hG
  have hmap : G.map f = G.map g := by
    have hf := Functor.congr_hom hfac f
    have hg := Functor.congr_hom hfac g
    simp only [Functor.comp_map] at hf hg
    rw [hfg] at hf
    have heq := hf.symm.trans hg
    exact (cancel_mono (eqToHom _)).1 ((cancel_epi (eqToHom _)).1 heq)
  have hK : (quasiIsosK A).Q.map ((toHomotopy A).map f) =
      (quasiIsosK A).Q.map ((toHomotopy A).map g) := hmap
  rw [MorphismProperty.map_eq_iff_precomp (W := quasiIsosK A) (L := (quasiIsosK A).Q)] at hK
  obtain ⟨⟨N⟩, ⟨q⟩, hq, hcomp⟩ := hK
  have hq' : quasiIsos A q := hq
  have hhom : dgHomotopic A (q ≫ f) (q ≫ g) :=
    (CategoryTheory.Quotient.functor_map_eq_iff (dgHomotopic A) (q ≫ f) (q ≫ g)).1 hcomp
  obtain ⟨H⟩ := hhom
  have h1 : DGAlgebra.QuasiIsomorphic (inducedDGAlgebra (q ≫ f)) (inducedDGAlgebra f) :=
    quasiIsomorphic_of_comp q f hq'
  have h2 : DGAlgebra.QuasiIsomorphic (inducedDGAlgebra (q ≫ f)) (inducedDGAlgebra (q ≫ g)) :=
    quasiIsomorphic_of_homotopic H
  have h3 : DGAlgebra.QuasiIsomorphic (inducedDGAlgebra (q ≫ g)) (inducedDGAlgebra g) :=
    quasiIsomorphic_of_comp q g hq'
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ h1)
    (Relation.EqvGen.trans _ _ _ h2 h3)

end OMA.P_mo_294934

theorem OMA.solution : type_of% @OMA.S_mo_294934.main := by
  intro R _ A M f g hfg
  exact OMA.P_mo_294934.main_proof A M f g hfg
