import OMAStatements.S_mo_232611

open CategoryTheory

namespace OMA.S_mo_232611_Proof

section ProdMod

variable (R₁ R₂ : Type) [Ring R₁] [Ring R₂]

/-- Left component of an `(R₁ × R₂)`-module: elements fixed by `(1, 0)`. -/
structure leftComp (M : Type) [AddCommMonoid M] [Module (R₁ × R₂) M] : Type where
  val : M
  prop : ((1 : R₁), (0 : R₂)) • val = val

/-- Right component of an `(R₁ × R₂)`-module: elements fixed by `(0, 1)`. -/
structure rightComp (M : Type) [AddCommMonoid M] [Module (R₁ × R₂) M] : Type where
  val : M
  prop : ((0 : R₁), (1 : R₂)) • val = val

lemma leftComp.ext {M : Type} [AddCommMonoid M] [Module (R₁ × R₂) M]
    {x y : leftComp R₁ R₂ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

lemma rightComp.ext {M : Type} [AddCommMonoid M] [Module (R₁ × R₂) M]
    {x y : rightComp R₁ R₂ M} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance leftCompAddCommMonoid (M : Type) [AddCommMonoid M] [Module (R₁ × R₂) M] :
    AddCommMonoid (leftComp R₁ R₂ M) where
  add x y := ⟨x.val + y.val, by rw [smul_add, x.prop, y.prop]⟩
  zero := ⟨0, smul_zero _⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  nsmul_zero x := leftComp.ext R₁ R₂ (zero_smul ℕ x.val)
  nsmul_succ n x := leftComp.ext R₁ R₂ (succ_nsmul x.val n)
  add_assoc x y z := leftComp.ext R₁ R₂ (add_assoc x.val y.val z.val)
  zero_add x := leftComp.ext R₁ R₂ (zero_add x.val)
  add_zero x := leftComp.ext R₁ R₂ (add_zero x.val)
  add_comm x y := leftComp.ext R₁ R₂ (add_comm x.val y.val)

instance rightCompAddCommMonoid (M : Type) [AddCommMonoid M] [Module (R₁ × R₂) M] :
    AddCommMonoid (rightComp R₁ R₂ M) where
  add x y := ⟨x.val + y.val, by rw [smul_add, x.prop, y.prop]⟩
  zero := ⟨0, smul_zero _⟩
  nsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  nsmul_zero x := rightComp.ext R₁ R₂ (zero_smul ℕ x.val)
  nsmul_succ n x := rightComp.ext R₁ R₂ (succ_nsmul x.val n)
  add_assoc x y z := rightComp.ext R₁ R₂ (add_assoc x.val y.val z.val)
  zero_add x := rightComp.ext R₁ R₂ (zero_add x.val)
  add_zero x := rightComp.ext R₁ R₂ (add_zero x.val)
  add_comm x y := rightComp.ext R₁ R₂ (add_comm x.val y.val)

instance leftCompAddCommGroup (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    AddCommGroup (leftComp R₁ R₂ M) where
  toAddCommMonoid := leftCompAddCommMonoid R₁ R₂ M
  neg x := ⟨-x.val, by rw [smul_neg, x.prop]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul_zero' x := leftComp.ext R₁ R₂ (zero_zsmul x.val)
  zsmul_succ' n x := leftComp.ext R₁ R₂ (by
    show ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := leftComp.ext R₁ R₂ (by
    show (Int.negSucc n) • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := leftComp.ext R₁ R₂ (neg_add_cancel x.val)

instance rightCompAddCommGroup (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M] :
    AddCommGroup (rightComp R₁ R₂ M) where
  toAddCommMonoid := rightCompAddCommMonoid R₁ R₂ M
  neg x := ⟨-x.val, by rw [smul_neg, x.prop]⟩
  zsmul n x := ⟨n • x.val, by rw [smul_comm, x.prop]⟩
  zsmul_zero' x := rightComp.ext R₁ R₂ (zero_zsmul x.val)
  zsmul_succ' n x := rightComp.ext R₁ R₂ (by
    show ((n : ℤ) + 1) • x.val = (n : ℤ) • x.val + x.val
    rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := rightComp.ext R₁ R₂ (by
    show (Int.negSucc n) • x.val = -(((n + 1 : ℕ) : ℤ) • x.val)
    rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := rightComp.ext R₁ R₂ (neg_add_cancel x.val)

instance leftCompModule (M : Type) [AddCommMonoid M] [Module (R₁ × R₂) M] :
    Module R₁ (leftComp R₁ R₂ M) where
  smul r x := ⟨(r, (0 : R₂)) • x.val, by
    rw [← mul_smul]
    congr 1
    exact Prod.ext (one_mul r) (zero_mul 0)⟩
  one_smul x := leftComp.ext R₁ R₂ x.prop
  mul_smul r s x := leftComp.ext R₁ R₂ (by
    show (r * s, (0 : R₂)) • x.val = (r, (0 : R₂)) • ((s, (0 : R₂)) • x.val)
    rw [← mul_smul]
    congr 1
    exact Prod.ext rfl (mul_zero 0).symm)
  smul_zero r := leftComp.ext R₁ R₂ (smul_zero _)
  smul_add r x y := leftComp.ext R₁ R₂ (smul_add _ _ _)
  add_smul r s x := leftComp.ext R₁ R₂ (by
    show (r + s, (0 : R₂)) • x.val = (r, (0 : R₂)) • x.val + (s, (0 : R₂)) • x.val
    rw [← add_smul]
    congr 1
    exact Prod.ext rfl (add_zero 0).symm)
  zero_smul x := leftComp.ext R₁ R₂ (by
    show ((0 : R₁), (0 : R₂)) • x.val = 0
    exact zero_smul (R₁ × R₂) x.val)

instance rightCompModule (M : Type) [AddCommMonoid M] [Module (R₁ × R₂) M] :
    Module R₂ (rightComp R₁ R₂ M) where
  smul r x := ⟨((0 : R₁), r) • x.val, by
    rw [← mul_smul]
    congr 1
    exact Prod.ext (zero_mul 0) (one_mul r)⟩
  one_smul x := rightComp.ext R₁ R₂ x.prop
  mul_smul r s x := rightComp.ext R₁ R₂ (by
    show ((0 : R₁), r * s) • x.val = ((0 : R₁), r) • (((0 : R₁), s) • x.val)
    rw [← mul_smul]
    congr 1
    exact Prod.ext (mul_zero 0).symm rfl)
  smul_zero r := rightComp.ext R₁ R₂ (smul_zero _)
  smul_add r x y := rightComp.ext R₁ R₂ (smul_add _ _ _)
  add_smul r s x := rightComp.ext R₁ R₂ (by
    show ((0 : R₁), r + s) • x.val = ((0 : R₁), r) • x.val + ((0 : R₁), s) • x.val
    rw [← add_smul]
    congr 1
    exact Prod.ext (add_zero 0).symm rfl)
  zero_smul x := rightComp.ext R₁ R₂ (by
    show ((0 : R₁), (0 : R₂)) • x.val = 0
    exact zero_smul (R₁ × R₂) x.val)

/-- Product of an `R₁`-module and an `R₂`-module as an `(R₁ × R₂)`-module. -/
structure prodMod (M₁ M₂ : Type) : Type where
  fst : M₁
  snd : M₂

lemma prodMod.ext {M₁ M₂ : Type} {x y : prodMod M₁ M₂}
    (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y := by
  cases x; cases y; cases h₁; cases h₂; rfl

instance prodModAddCommMonoid (M₁ M₂ : Type) [AddCommMonoid M₁] [AddCommMonoid M₂] :
    AddCommMonoid (prodMod M₁ M₂) where
  add x y := ⟨x.fst + y.fst, x.snd + y.snd⟩
  zero := ⟨0, 0⟩
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  nsmul_zero x := prodMod.ext (zero_smul ℕ x.fst) (zero_smul ℕ x.snd)
  nsmul_succ n x := prodMod.ext (succ_nsmul x.fst n) (succ_nsmul x.snd n)
  add_assoc x y z := prodMod.ext (add_assoc x.fst y.fst z.fst) (add_assoc x.snd y.snd z.snd)
  zero_add x := prodMod.ext (zero_add x.fst) (zero_add x.snd)
  add_zero x := prodMod.ext (add_zero x.fst) (add_zero x.snd)
  add_comm x y := prodMod.ext (add_comm x.fst y.fst) (add_comm x.snd y.snd)

instance prodModAddCommGroup (M₁ M₂ : Type) [AddCommGroup M₁] [AddCommGroup M₂] :
    AddCommGroup (prodMod M₁ M₂) where
  toAddCommMonoid := prodModAddCommMonoid M₁ M₂
  neg x := ⟨-x.fst, -x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul_zero' x := prodMod.ext (zero_zsmul x.fst) (zero_zsmul x.snd)
  zsmul_succ' n x := prodMod.ext
    (by show ((n : ℤ) + 1) • x.fst = (n : ℤ) • x.fst + x.fst; rw [add_zsmul, one_zsmul])
    (by show ((n : ℤ) + 1) • x.snd = (n : ℤ) • x.snd + x.snd; rw [add_zsmul, one_zsmul])
  zsmul_neg' n x := prodMod.ext
    (by show (Int.negSucc n) • x.fst = -(((n + 1 : ℕ) : ℤ) • x.fst); rw [negSucc_zsmul, natCast_zsmul])
    (by show (Int.negSucc n) • x.snd = -(((n + 1 : ℕ) : ℤ) • x.snd); rw [negSucc_zsmul, natCast_zsmul])
  neg_add_cancel x := prodMod.ext (neg_add_cancel x.fst) (neg_add_cancel x.snd)

instance prodModModule (M₁ M₂ : Type) [AddCommMonoid M₁] [Module R₁ M₁]
    [AddCommMonoid M₂] [Module R₂ M₂] :
    Module (R₁ × R₂) (prodMod M₁ M₂) where
  smul r x := ⟨r.1 • x.fst, r.2 • x.snd⟩
  one_smul x := prodMod.ext (one_smul R₁ x.fst) (one_smul R₂ x.snd)
  mul_smul r s x := prodMod.ext (mul_smul r.1 s.1 x.fst) (mul_smul r.2 s.2 x.snd)
  smul_zero r := prodMod.ext (smul_zero r.1) (smul_zero r.2)
  smul_add r x y := prodMod.ext (smul_add r.1 x.fst y.fst) (smul_add r.2 x.snd y.snd)
  add_smul r s x := prodMod.ext (add_smul r.1 s.1 x.fst) (add_smul r.2 s.2 x.snd)
  zero_smul x := prodMod.ext (zero_smul R₁ x.fst) (zero_smul R₂ x.snd)

lemma leftComp_projective (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M]
    [Module.Projective (R₁ × R₂) M] : Module.Projective R₁ (leftComp R₁ R₂ M) := by
  refine Module.Projective.of_lifting_property' fun {E X} _ _ _ _ f g hf => ?_
  let f' : prodMod E PUnit →ₗ[R₁ × R₂] prodMod X PUnit :=
    { toFun := fun p => ⟨f p.fst, PUnit.unit⟩
      map_add' := fun a b => prodMod.ext (f.map_add a.fst b.fst) rfl
      map_smul' := fun r a => prodMod.ext (f.map_smul r.1 a.fst) rfl }
  let projL : M → leftComp R₁ R₂ M := fun m =>
    ⟨((1 : R₁), (0 : R₂)) • m, by rw [← mul_smul]; congr 1; exact Prod.ext (one_mul 1) (zero_mul 0)⟩
  let g' : M →ₗ[R₁ × R₂] prodMod X PUnit :=
    { toFun := fun m => ⟨g (projL m), PUnit.unit⟩
      map_add' := fun a b => by
        refine prodMod.ext ?_ rfl
        have h : projL (a + b) = projL a + projL b := leftComp.ext R₁ R₂ (smul_add _ _ _)
        show g (projL (a + b)) = g (projL a) + g (projL b)
        rw [h, g.map_add]
      map_smul' := fun r a => by
        refine prodMod.ext ?_ rfl
        have h : projL (r • a) = r.1 • projL a := by
          apply leftComp.ext R₁ R₂
          show ((1 : R₁), (0 : R₂)) • (r • a) = (r.1, (0 : R₂)) • (((1 : R₁), (0 : R₂)) • a)
          rw [← mul_smul, ← mul_smul]
          congr 1
          exact Prod.ext (by simp) (by simp)
        show g (projL (r • a)) = r.1 • g (projL a)
        rw [h, g.map_smul] }
  have hf' : Function.Surjective f' := fun ⟨x, _⟩ => by
    rcases hf x with ⟨e, rfl⟩
    exact ⟨⟨e, PUnit.unit⟩, rfl⟩
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf'
  refine ⟨{
    toFun := fun x => (h' x.val).fst
    map_add' := fun a b => by
      show (h' (a.val + b.val)).fst = (h' a.val).fst + (h' b.val).fst
      rw [h'.map_add]; rfl
    map_smul' := fun r a => by
      show (h' ((r, (0 : R₂)) • a.val)).fst = r • (h' a.val).fst
      rw [h'.map_smul]; rfl }, ?_⟩
  ext x
  have hx : (f' (h' x.val)).fst = (g' x.val).fst := congrArg (fun k => (k x.val).fst) hh'
  show f (h' x.val).fst = g x
  rw [show f (h' x.val).fst = (f' (h' x.val)).fst from rfl, hx]
  show g (projL x.val) = g x
  congr 1
  exact leftComp.ext R₁ R₂ x.prop

lemma rightComp_projective (M : Type) [AddCommGroup M] [Module (R₁ × R₂) M]
    [Module.Projective (R₁ × R₂) M] : Module.Projective R₂ (rightComp R₁ R₂ M) := by
  refine Module.Projective.of_lifting_property' fun {E X} _ _ _ _ f g hf => ?_
  let f' : prodMod PUnit E →ₗ[R₁ × R₂] prodMod PUnit X :=
    { toFun := fun p => ⟨PUnit.unit, f p.snd⟩
      map_add' := fun a b => prodMod.ext rfl (f.map_add a.snd b.snd)
      map_smul' := fun r a => prodMod.ext rfl (f.map_smul r.2 a.snd) }
  let projR : M → rightComp R₁ R₂ M := fun m =>
    ⟨((0 : R₁), (1 : R₂)) • m, by rw [← mul_smul]; congr 1; exact Prod.ext (zero_mul 0) (one_mul 1)⟩
  let g' : M →ₗ[R₁ × R₂] prodMod PUnit X :=
    { toFun := fun m => ⟨PUnit.unit, g (projR m)⟩
      map_add' := fun a b => by
        refine prodMod.ext rfl ?_
        have h : projR (a + b) = projR a + projR b := rightComp.ext R₁ R₂ (smul_add _ _ _)
        show g (projR (a + b)) = g (projR a) + g (projR b)
        rw [h, g.map_add]
      map_smul' := fun r a => by
        refine prodMod.ext rfl ?_
        have h : projR (r • a) = r.2 • projR a := by
          apply rightComp.ext R₁ R₂
          show ((0 : R₁), (1 : R₂)) • (r • a) = ((0 : R₁), r.2) • (((0 : R₁), (1 : R₂)) • a)
          rw [← mul_smul, ← mul_smul]
          congr 1
          exact Prod.ext (by simp) (by simp)
        show g (projR (r • a)) = r.2 • g (projR a)
        rw [h, g.map_smul] }
  have hf' : Function.Surjective f' := fun ⟨_, x⟩ => by
    rcases hf x with ⟨e, rfl⟩
    exact ⟨⟨PUnit.unit, e⟩, rfl⟩
  obtain ⟨h', hh'⟩ := Module.projective_lifting_property f' g' hf'
  refine ⟨{
    toFun := fun x => (h' x.val).snd
    map_add' := fun a b => by
      show (h' (a.val + b.val)).snd = (h' a.val).snd + (h' b.val).snd
      rw [h'.map_add]; rfl
    map_smul' := fun r a => by
      show (h' (((0 : R₁), r) • a.val)).snd = r • (h' a.val).snd
      rw [h'.map_smul]; rfl }, ?_⟩
  ext x
  have hx : (f' (h' x.val)).snd = (g' x.val).snd := congrArg (fun k => (k x.val).snd) hh'
  show f (h' x.val).snd = g x
  rw [show f (h' x.val).snd = (f' (h' x.val)).snd from rfl, hx]
  show g (projR x.val) = g x
  congr 1
  exact rightComp.ext R₁ R₂ x.prop

lemma prodMod_projective (M₁ M₂ : Type) [AddCommGroup M₁] [Module R₁ M₁] [Module.Projective R₁ M₁]
    [AddCommGroup M₂] [Module R₂ M₂] [Module.Projective R₂ M₂] :
    Module.Projective (R₁ × R₂) (prodMod M₁ M₂) := by
  refine Module.Projective.of_lifting_property' fun {E X} _ _ _ _ f g hf => ?_
  let f₁ : leftComp R₁ R₂ E →ₗ[R₁] leftComp R₁ R₂ X :=
    { toFun := fun e => ⟨f e.val, by rw [← f.map_smul, e.prop]⟩
      map_add' := fun a b => leftComp.ext R₁ R₂ (f.map_add a.val b.val)
      map_smul' := fun r a => leftComp.ext R₁ R₂ (f.map_smul (r, (0 : R₂)) a.val) }
  let g₁ : M₁ →ₗ[R₁] leftComp R₁ R₂ X :=
    { toFun := fun m => ⟨g ⟨m, 0⟩, by
        rw [← g.map_smul]
        congr 1
        exact prodMod.ext (one_smul R₁ m) (zero_smul R₂ (0 : M₂))⟩
      map_add' := fun a b => leftComp.ext R₁ R₂ (by
        show g ⟨a + b, 0⟩ = g ⟨a, 0⟩ + g ⟨b, 0⟩
        have h : (⟨a + b, 0⟩ : prodMod M₁ M₂) = ⟨a, 0⟩ + ⟨b, 0⟩ :=
          prodMod.ext rfl (add_zero (0 : M₂)).symm
        rw [h, g.map_add])
      map_smul' := fun r a => leftComp.ext R₁ R₂ (by
        show g ⟨r • a, 0⟩ = (r, (0 : R₂)) • g ⟨a, 0⟩
        have h : (⟨r • a, 0⟩ : prodMod M₁ M₂) = (r, (0 : R₂)) • (⟨a, 0⟩ : prodMod M₁ M₂) :=
          prodMod.ext rfl (zero_smul R₂ (0 : M₂)).symm
        rw [h, g.map_smul]) }
  have hf₁ : Function.Surjective f₁ := fun ⟨x, hx⟩ => by
    rcases hf x with ⟨e, rfl⟩
    refine ⟨⟨((1 : R₁), (0 : R₂)) • e, by rw [← mul_smul]; congr 1; exact Prod.ext (one_mul 1) (zero_mul 0)⟩,
      leftComp.ext R₁ R₂ ?_⟩
    show f (((1 : R₁), (0 : R₂)) • e) = f e
    rw [f.map_smul, hx]
  obtain ⟨h₁, hh₁⟩ := Module.projective_lifting_property f₁ g₁ hf₁
  let f₂ : rightComp R₁ R₂ E →ₗ[R₂] rightComp R₁ R₂ X :=
    { toFun := fun e => ⟨f e.val, by rw [← f.map_smul, e.prop]⟩
      map_add' := fun a b => rightComp.ext R₁ R₂ (f.map_add a.val b.val)
      map_smul' := fun r a => rightComp.ext R₁ R₂ (f.map_smul ((0 : R₁), r) a.val) }
  let g₂ : M₂ →ₗ[R₂] rightComp R₁ R₂ X :=
    { toFun := fun m => ⟨g ⟨0, m⟩, by
        rw [← g.map_smul]
        congr 1
        exact prodMod.ext (zero_smul R₁ (0 : M₁)) (one_smul R₂ m)⟩
      map_add' := fun a b => rightComp.ext R₁ R₂ (by
        show g ⟨0, a + b⟩ = g ⟨0, a⟩ + g ⟨0, b⟩
        have h : (⟨0, a + b⟩ : prodMod M₁ M₂) = ⟨0, a⟩ + ⟨0, b⟩ :=
          prodMod.ext (add_zero (0 : M₁)).symm rfl
        rw [h, g.map_add])
      map_smul' := fun r a => rightComp.ext R₁ R₂ (by
        show g ⟨0, r • a⟩ = ((0 : R₁), r) • g ⟨0, a⟩
        have h : (⟨0, r • a⟩ : prodMod M₁ M₂) = ((0 : R₁), r) • (⟨0, a⟩ : prodMod M₁ M₂) :=
          prodMod.ext (zero_smul R₁ (0 : M₁)).symm rfl
        rw [h, g.map_smul]) }
  have hf₂ : Function.Surjective f₂ := fun ⟨x, hx⟩ => by
    rcases hf x with ⟨e, rfl⟩
    refine ⟨⟨((0 : R₁), (1 : R₂)) • e, by rw [← mul_smul]; congr 1; exact Prod.ext (zero_mul 0) (one_mul 1)⟩,
      rightComp.ext R₁ R₂ ?_⟩
    show f (((0 : R₁), (1 : R₂)) • e) = f e
    rw [f.map_smul, hx]
  obtain ⟨h₂, hh₂⟩ := Module.projective_lifting_property f₂ g₂ hf₂
  refine ⟨{
    toFun := fun p => (h₁ p.fst).val + (h₂ p.snd).val
    map_add' := fun a b => by
      show (h₁ (a.fst + b.fst)).val + (h₂ (a.snd + b.snd)).val =
        ((h₁ a.fst).val + (h₂ a.snd).val) + ((h₁ b.fst).val + (h₂ b.snd).val)
      rw [h₁.map_add, h₂.map_add]
      show ((h₁ a.fst).val + (h₁ b.fst).val) + ((h₂ a.snd).val + (h₂ b.snd).val) = _
      abel
    map_smul' := fun r a => by
      show (h₁ (r.1 • a.fst)).val + (h₂ (r.2 • a.snd)).val = r • ((h₁ a.fst).val + (h₂ a.snd).val)
      rw [h₁.map_smul, h₂.map_smul, smul_add]
      congr 1
      · show (r.1, (0 : R₂)) • (h₁ a.fst).val = r • (h₁ a.fst).val
        rw [← (h₁ a.fst).prop, ← mul_smul, ← mul_smul]
        congr 1; exact Prod.ext (by simp) (by simp)
      · show ((0 : R₁), r.2) • (h₂ a.snd).val = r • (h₂ a.snd).val
        rw [← (h₂ a.snd).prop, ← mul_smul, ← mul_smul]
        congr 1; exact Prod.ext (by simp) (by simp) }, ?_⟩
  ext ⟨m₁, m₂⟩
  show f ((h₁ m₁).val + (h₂ m₂).val) = g ⟨m₁, m₂⟩
  rw [f.map_add]
  have h1 := congrArg (fun k => (k m₁).val) hh₁
  have h2 := congrArg (fun k => (k m₂).val) hh₂
  change f (h₁ m₁).val = g ⟨m₁, 0⟩ at h1
  change f (h₂ m₂).val = g ⟨0, m₂⟩ at h2
  rw [h1, h2, ← g.map_add]
  congr 1
  exact prodMod.ext (add_zero m₁) (zero_add m₂)

/-- Forward functor `Proj(R₁ × R₂) ⥤ Proj(R₁) × Proj(R₂)`. -/
def projProdFunctor :
    ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{0} (R₁ × R₂) => Module.Projective (R₁ × R₂) M) ⥤
    ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R₁ => Module.Projective R₁ M) ×
    ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R₂ => Module.Projective R₂ M) where
  obj M :=
    letI : Module.Projective (R₁ × R₂) M.obj := M.property
    (⟨ModuleCat.of R₁ (leftComp R₁ R₂ M.obj), leftComp_projective R₁ R₂ M.obj⟩,
     ⟨ModuleCat.of R₂ (rightComp R₁ R₂ M.obj), rightComp_projective R₁ R₂ M.obj⟩)
  map {M N} f :=
    (ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun x => ⟨f.hom x.val, by rw [← f.hom.hom.map_smul, x.prop]⟩
        map_add' := fun a b => leftComp.ext R₁ R₂ (f.hom.hom.map_add a.val b.val)
        map_smul' := fun r a => leftComp.ext R₁ R₂ (f.hom.hom.map_smul (r, (0 : R₂)) a.val) }),
     ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun x => ⟨f.hom x.val, by rw [← f.hom.hom.map_smul, x.prop]⟩
        map_add' := fun a b => rightComp.ext R₁ R₂ (f.hom.hom.map_add a.val b.val)
        map_smul' := fun r a => rightComp.ext R₁ R₂ (f.hom.hom.map_smul ((0 : R₁), r) a.val) }))
  map_id _ := Prod.ext (by ext x; rfl) (by ext x; rfl)
  map_comp _ _ := Prod.ext (by ext x; rfl) (by ext x; rfl)

/-- Inverse functor `Proj(R₁) × Proj(R₂) ⥤ Proj(R₁ × R₂)`. -/
def projProdInverse :
    ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R₁ => Module.Projective R₁ M) ×
    ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R₂ => Module.Projective R₂ M) ⥤
    ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{0} (R₁ × R₂) => Module.Projective (R₁ × R₂) M) where
  obj P :=
    letI : Module.Projective R₁ P.1.obj := P.1.property
    letI : Module.Projective R₂ P.2.obj := P.2.property
    ⟨ModuleCat.of (R₁ × R₂) (prodMod P.1.obj P.2.obj),
     prodMod_projective R₁ R₂ P.1.obj P.2.obj⟩
  map {P Q} f :=
    ObjectProperty.homMk (ModuleCat.ofHom
      { toFun := fun x => ⟨f.1.hom x.fst, f.2.hom x.snd⟩
        map_add' := fun a b => prodMod.ext (f.1.hom.hom.map_add a.fst b.fst) (f.2.hom.hom.map_add a.snd b.snd)
        map_smul' := fun r a => prodMod.ext (f.1.hom.hom.map_smul r.1 a.fst) (f.2.hom.hom.map_smul r.2 a.snd) })
  map_id _ := by ext x; rfl
  map_comp _ _ := by ext x; rfl

/-- Unit isomorphism for `projProdEquiv`. -/
def projProdUnitIso :
    𝟭 _ ≅ projProdFunctor R₁ R₂ ⋙ projProdInverse R₁ R₂ :=
  NatIso.ofComponents (fun M =>
    { hom := ObjectProperty.homMk (ModuleCat.ofHom
        { toFun := fun m =>
            ⟨⟨((1 : R₁), (0 : R₂)) • m, by rw [← mul_smul]; congr 1; exact Prod.ext (one_mul 1) (zero_mul 0)⟩,
             ⟨((0 : R₁), (1 : R₂)) • m, by rw [← mul_smul]; congr 1; exact Prod.ext (zero_mul 0) (one_mul 1)⟩⟩
          map_add' := fun a b => prodMod.ext (leftComp.ext R₁ R₂ (smul_add _ _ _)) (rightComp.ext R₁ R₂ (smul_add _ _ _))
          map_smul' := fun r a => prodMod.ext
            (leftComp.ext R₁ R₂ (by
              show ((1 : R₁), (0 : R₂)) • (r • a) = (r.1, (0 : R₂)) • (((1 : R₁), (0 : R₂)) • a)
              rw [← mul_smul, ← mul_smul]; congr 1; exact Prod.ext (by simp) (by simp)))
            (rightComp.ext R₁ R₂ (by
              show ((0 : R₁), (1 : R₂)) • (r • a) = ((0 : R₁), r.2) • (((0 : R₁), (1 : R₂)) • a)
              rw [← mul_smul, ← mul_smul]; congr 1; exact Prod.ext (by simp) (by simp))) })
      inv := ObjectProperty.homMk (ModuleCat.ofHom
        { toFun := fun p => p.fst.val + p.snd.val
          map_add' := fun a b => by
            show (a.fst.val + b.fst.val) + (a.snd.val + b.snd.val) = (a.fst.val + a.snd.val) + (b.fst.val + b.snd.val)
            abel
          map_smul' := fun r a => by
            show (r.1, (0 : R₂)) • a.fst.val + ((0 : R₁), r.2) • a.snd.val = r • (a.fst.val + a.snd.val)
            rw [smul_add]
            congr 1
            · rw [← a.fst.prop, ← mul_smul, ← mul_smul]; congr 1; exact Prod.ext (by simp) (by simp)
            · rw [← a.snd.prop, ← mul_smul, ← mul_smul]; congr 1; exact Prod.ext (by simp) (by simp) })
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        ext m
        show ((1 : R₁), (0 : R₂)) • m + ((0 : R₁), (1 : R₂)) • m = m
        rw [← add_smul]
        have h : ((1 : R₁), (0 : R₂)) + ((0 : R₁), (1 : R₂)) = 1 := Prod.ext (add_zero 1) (zero_add 1)
        rw [h, one_smul]
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        ext ⟨⟨x, hx⟩, ⟨y, hy⟩⟩
        refine prodMod.ext (leftComp.ext R₁ R₂ ?_) (rightComp.ext R₁ R₂ ?_)
        · show ((1 : R₁), (0 : R₂)) • (x + y) = x
          rw [smul_add, hx, ← hy, ← mul_smul]
          have h0 : ((1 : R₁), (0 : R₂)) * ((0 : R₁), (1 : R₂)) = 0 := Prod.ext (mul_zero 1) (zero_mul 1)
          rw [h0, zero_smul, add_zero]
        · show ((0 : R₁), (1 : R₂)) • (x + y) = y
          rw [smul_add, hy, ← hx, ← mul_smul]
          have h0 : ((0 : R₁), (1 : R₂)) * ((1 : R₁), (0 : R₂)) = 0 := Prod.ext (zero_mul 1) (mul_zero 1)
          rw [h0, zero_smul, zero_add] })
    (fun f => by
      apply ObjectProperty.hom_ext
      ext m
      refine prodMod.ext (leftComp.ext R₁ R₂ ?_) (rightComp.ext R₁ R₂ ?_)
      · show ((1 : R₁), (0 : R₂)) • f.hom m = f.hom (((1 : R₁), (0 : R₂)) • m)
        exact (f.hom.hom.map_smul _ _).symm
      · show ((0 : R₁), (1 : R₂)) • f.hom m = f.hom (((0 : R₁), (1 : R₂)) • m)
        exact (f.hom.hom.map_smul _ _).symm)

/-- Counit isomorphism for `projProdEquiv`. -/
def projProdCounitIso :
    projProdInverse R₁ R₂ ⋙ projProdFunctor R₁ R₂ ≅ 𝟭 _ :=
  NatIso.ofComponents (fun P =>
    { hom :=
        (ObjectProperty.homMk (ModuleCat.ofHom
          { toFun := fun x => x.val.fst
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }),
         ObjectProperty.homMk (ModuleCat.ofHom
          { toFun := fun x => x.val.snd
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }))
      inv :=
        (ObjectProperty.homMk (ModuleCat.ofHom
          { toFun := fun x => ⟨⟨x, 0⟩, prodMod.ext (one_smul R₁ x) (zero_smul R₂ (0 : P.2.obj))⟩
            map_add' := fun a b => leftComp.ext R₁ R₂ (prodMod.ext rfl (add_zero (0 : P.2.obj)).symm)
            map_smul' := fun r a => leftComp.ext R₁ R₂ (prodMod.ext rfl (zero_smul R₂ (0 : P.2.obj)).symm) }),
         ObjectProperty.homMk (ModuleCat.ofHom
          { toFun := fun x => ⟨⟨0, x⟩, prodMod.ext (zero_smul R₁ (0 : P.1.obj)) (one_smul R₂ x)⟩
            map_add' := fun a b => rightComp.ext R₁ R₂ (prodMod.ext (add_zero (0 : P.1.obj)).symm rfl)
            map_smul' := fun r a => rightComp.ext R₁ R₂ (prodMod.ext (zero_smul R₁ (0 : P.1.obj)).symm rfl) }))
      hom_inv_id := Prod.ext
        (by
          apply ObjectProperty.hom_ext
          ext ⟨⟨x, y⟩, h⟩
          apply leftComp.ext R₁ R₂
          have hy : (0 : R₂) • y = y := congrArg prodMod.snd h
          rw [zero_smul] at hy
          exact prodMod.ext rfl hy)
        (by
          apply ObjectProperty.hom_ext
          ext ⟨⟨x, y⟩, h⟩
          apply rightComp.ext R₁ R₂
          have hx : (0 : R₁) • x = x := congrArg prodMod.fst h
          rw [zero_smul] at hx
          exact prodMod.ext hx rfl)
      inv_hom_id := Prod.ext (by ext x; rfl) (by ext x; rfl) })
    (fun f => Prod.ext (by ext x; rfl) (by ext x; rfl))

/-- Equivalence between `Proj(R₁ × R₂)` and `Proj(R₁) × Proj(R₂)`. -/
def projProdEquiv :
    ObjectProperty.FullSubcategory
      (fun M : ModuleCat.{0} (R₁ × R₂) => Module.Projective (R₁ × R₂) M) ≌
    ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R₁ => Module.Projective R₁ M) ×
    ObjectProperty.FullSubcategory (fun M : ModuleCat.{0} R₂ => Module.Projective R₂ M) where
  functor := projProdFunctor R₁ R₂
  inverse := projProdInverse R₁ R₂
  unitIso := projProdUnitIso R₁ R₂
  counitIso := projProdCounitIso R₁ R₂
  functor_unitIso_comp := fun X => Prod.ext
    (by apply ObjectProperty.hom_ext; ext x; exact leftComp.ext R₁ R₂ x.prop)
    (by apply ObjectProperty.hom_ext; ext x; exact rightComp.ext R₁ R₂ x.prop)

end ProdMod

end OMA.S_mo_232611_Proof

theorem OMA.solution : type_of% @OMA.S_mo_232611.main := by
  intro R₁ R₂ _ _ D₁ D₂ _ _ ⟨e₁⟩ ⟨e₂⟩
  exact ⟨(OMA.S_mo_232611_Proof.projProdEquiv R₁ R₂).trans (e₁.prod e₂)⟩
