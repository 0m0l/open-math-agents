import OMAStatements.S_mo_312311

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

open CategoryTheory OMA.S_mo_312311

universe u

private abbrev K := ULift.{u} ℚ

namespace MO312311

/- The radical-square-zero algebra of a loop at the first vertex and two arrows
from the first vertex to the second. -/
private structure R where
  first : K.{u}
  second : K.{u}
  loop : K.{u}
  arrow₁ : K.{u}
  arrow₂ : K.{u}

namespace R

private lemma eq_of_coords {a b : R.{u}} (h₁ : a.first = b.first)
    (h₂ : a.second = b.second) (h₃ : a.loop = b.loop) (h₄ : a.arrow₁ = b.arrow₁)
    (h₅ : a.arrow₂ = b.arrow₂) : a = b := by
  cases a; cases b; congr

instance : Zero R := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : One R := ⟨⟨1, 1, 0, 0, 0⟩⟩
instance : Add R :=
  ⟨fun a b => ⟨a.first + b.first, a.second + b.second, a.loop + b.loop,
    a.arrow₁ + b.arrow₁, a.arrow₂ + b.arrow₂⟩⟩
instance : Neg R :=
  ⟨fun a => ⟨-a.first, -a.second, -a.loop, -a.arrow₁, -a.arrow₂⟩⟩
instance : Mul R :=
  ⟨fun a b => ⟨a.first * b.first, a.second * b.second,
    a.first * b.loop + a.loop * b.first,
    a.first * b.arrow₁ + a.arrow₁ * b.second,
    a.first * b.arrow₂ + a.arrow₂ * b.second⟩⟩

@[simp] lemma first_add (a b : R.{u}) : (a + b).first = a.first + b.first := rfl
@[simp] lemma second_add (a b : R.{u}) : (a + b).second = a.second + b.second := rfl
@[simp] lemma loop_add (a b : R.{u}) : (a + b).loop = a.loop + b.loop := rfl
@[simp] lemma arrow₁_add (a b : R.{u}) : (a + b).arrow₁ = a.arrow₁ + b.arrow₁ := rfl
@[simp] lemma arrow₂_add (a b : R.{u}) : (a + b).arrow₂ = a.arrow₂ + b.arrow₂ := rfl

@[simp] lemma first_mul (a b : R.{u}) : (a * b).first = a.first * b.first := rfl
@[simp] lemma second_mul (a b : R.{u}) : (a * b).second = a.second * b.second := rfl
@[simp] lemma loop_mul (a b : R.{u}) :
    (a * b).loop = a.first * b.loop + a.loop * b.first := rfl
@[simp] lemma arrow₁_mul (a b : R.{u}) :
    (a * b).arrow₁ = a.first * b.arrow₁ + a.arrow₁ * b.second := rfl
@[simp] lemma arrow₂_mul (a b : R.{u}) :
    (a * b).arrow₂ = a.first * b.arrow₂ + a.arrow₂ * b.second := rfl

@[simp] lemma first_zero : (0 : R.{u}).first = 0 := rfl
@[simp] lemma second_zero : (0 : R.{u}).second = 0 := rfl
@[simp] lemma loop_zero : (0 : R.{u}).loop = 0 := rfl
@[simp] lemma arrow₁_zero : (0 : R.{u}).arrow₁ = 0 := rfl
@[simp] lemma arrow₂_zero : (0 : R.{u}).arrow₂ = 0 := rfl

@[simp] lemma first_neg (a : R.{u}) : (-a).first = -a.first := rfl
@[simp] lemma second_neg (a : R.{u}) : (-a).second = -a.second := rfl
@[simp] lemma loop_neg (a : R.{u}) : (-a).loop = -a.loop := rfl
@[simp] lemma arrow₁_neg (a : R.{u}) : (-a).arrow₁ = -a.arrow₁ := rfl
@[simp] lemma arrow₂_neg (a : R.{u}) : (-a).arrow₂ = -a.arrow₂ := rfl
@[simp] lemma first_one : (1 : R.{u}).first = 1 := rfl
@[simp] lemma second_one : (1 : R.{u}).second = 1 := rfl
@[simp] lemma loop_one : (1 : R.{u}).loop = 0 := rfl
@[simp] lemma arrow₁_one : (1 : R.{u}).arrow₁ = 0 := rfl
@[simp] lemma arrow₂_one : (1 : R.{u}).arrow₂ = 0 := rfl

instance : Ring R := Ring.ofMinimalAxioms
  (by intros; apply R.eq_of_coords <;> simp [add_assoc])
  (by intro a; apply R.eq_of_coords <;> simp)
  (by intro a; apply R.eq_of_coords <;> simp)
  (by intros; apply R.eq_of_coords <;> simp <;> ring)
  (by intro a; apply R.eq_of_coords <;> simp)
  (by intro a; apply R.eq_of_coords <;> simp)
  (by intros; apply R.eq_of_coords <;> simp <;> ring)
  (by intros; apply R.eq_of_coords <;> simp <;> ring)

private def scalar : K.{u} →+* R.{u} where
  toFun q := ⟨q, q, 0, 0, 0⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' a b := by apply R.eq_of_coords <;> simp
  map_mul' a b := by apply R.eq_of_coords <;> simp

instance : Algebra K.{u} R := scalar.toAlgebra' (by
  intro q a
  apply R.eq_of_coords <;> simp [scalar, mul_comm])

@[simp] lemma scalar_eq (q : K.{u}) : algebraMap K.{u} R.{u} q = ⟨q, q, 0, 0, 0⟩ := rfl

def e : R := ⟨1, 0, 0, 0, 0⟩
def f : R := ⟨0, 1, 0, 0, 0⟩
def t : R := ⟨0, 0, 1, 0, 0⟩
def x : R := ⟨0, 0, 0, 1, 0⟩
def y : R := ⟨0, 0, 0, 0, 1⟩

lemma idem_e : IsIdempotentElem e := by apply R.eq_of_coords <;> simp [e]
lemma idem_f : IsIdempotentElem f := by apply R.eq_of_coords <;> simp [f]

def Radical (a : R.{u}) : Prop := a.first = 0 ∧ a.second = 0

lemma radical_mul {a b : R.{u}} (ha : Radical a) (hb : Radical b) : a * b = 0 := by
  apply R.eq_of_coords <;> simp [ha.1, ha.2, hb.1, hb.2]

private def coordinates : R.{u} ≃ₗ[K.{u}] K.{u} × K.{u} × K.{u} × K.{u} × K.{u} where
  toFun a := (a.first, a.second, a.loop, a.arrow₁, a.arrow₂)
  invFun a := ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q a := by
    simp [Algebra.smul_def]

end R


local instance : Module.Finite K.{u} R := Module.Finite.equiv R.coordinates.symm

private lemma dimR : Module.finrank K.{u} R.{u} = 5 := by
  rw [R.coordinates.finrank_eq]
  norm_num [Module.finrank_prod]

/- adapted from `leftIdem_proj` in proofs/mo-499727.lean -/
private def leftIdeal (e : R.{u}) : Submodule R.{u} R.{u} where
  carrier := {a | a * e = a}
  zero_mem' := zero_mul _
  add_mem' ha hb := by change (_ + _) * e = _; rw [add_mul, ha, hb]
  smul_mem' r a ha := by change (r * a) * e = r * a; rw [mul_assoc, ha]

private def leftProjection (e : R.{u}) (he : IsIdempotentElem e) :
    R.{u} →ₗ[R.{u}] leftIdeal e where
  toFun a := ⟨a * e, by change (a * e) * e = a * e; rw [mul_assoc, he.eq]⟩
  map_add' := by intros; apply Subtype.ext; exact add_mul ..
  map_smul' := by
    intro r a; apply Subtype.ext
    change (r * a) * e = r * (a * e)
    exact mul_assoc _ _ _

private lemma leftIdeal_projective (e : R.{u}) (he : IsIdempotentElem e) :
    Module.Projective R.{u} (leftIdeal e) := by
  apply Module.Projective.of_split (leftIdeal e).subtype (leftProjection e he)
  apply LinearMap.ext; intro a; apply Subtype.ext
  exact a.property

private abbrev E : Type u := leftIdeal R.e
private abbrev F : Type u := leftIdeal R.f
private abbrev L : Type u := E.{u} × F.{u} × F.{u} × F.{u}

local instance : Module.Projective R.{u} E.{u} := leftIdeal_projective _ R.idem_e
local instance : Module.Projective R.{u} F.{u} := leftIdeal_projective _ R.idem_f

private def eE : E.{u} := ⟨R.e, R.idem_e⟩
private def fF : F.{u} := ⟨R.f, R.idem_f⟩

private lemma E_zero (a : E.{u}) : a.val.second = 0 ∧ a.val.arrow₁ = 0 ∧ a.val.arrow₂ = 0 := by
  have h : a.val * R.e = a.val := a.property
  exact ⟨by simpa [R.e] using (congrArg R.second h).symm,
    by simpa [R.e] using (congrArg R.arrow₁ h).symm,
    by simpa [R.e] using (congrArg R.arrow₂ h).symm⟩

private lemma F_zero (a : F.{u}) : a.val.first = 0 ∧ a.val.loop = 0 := by
  have h : a.val * R.f = a.val := a.property
  exact ⟨by simpa [R.f] using (congrArg R.first h).symm,
    by simpa [R.f] using (congrArg R.loop h).symm⟩

private def makeE (a b : K.{u}) : E.{u} :=
  ⟨⟨a, 0, b, 0, 0⟩, by change _ * R.e = _; apply R.eq_of_coords <;> simp [R.e]⟩

private def makeF (a b c : K.{u}) : F.{u} :=
  ⟨⟨0, a, 0, b, c⟩, by change _ * R.f = _; apply R.eq_of_coords <;> simp [R.f]⟩

private def E_coord : E.{u} ≃ₗ[K.{u}] K.{u} × K.{u} where
  toFun a := (a.val.first, a.val.loop)
  invFun v := makeE v.1 v.2
  left_inv a := by apply Subtype.ext; apply R.eq_of_coords <;> simp [makeE, (E_zero a).1,
    (E_zero a).2.1, (E_zero a).2.2]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q a := by
    change (((algebraMap K.{u} R.{u} q) * a.val).first, ((algebraMap K.{u} R.{u} q) * a.val).loop) = _
    simp

private def F_coord : F.{u} ≃ₗ[K.{u}] K.{u} × K.{u} × K.{u} where
  toFun a := (a.val.second, a.val.arrow₁, a.val.arrow₂)
  invFun v := makeF v.1 v.2.1 v.2.2
  left_inv a := by apply Subtype.ext; apply R.eq_of_coords <;> simp [makeF, (F_zero a).1, (F_zero a).2]
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' q a := by
    change (((algebraMap K.{u} R.{u} q) * a.val).second, ((algebraMap K.{u} R.{u} q) * a.val).arrow₁,
      ((algebraMap K.{u} R.{u} q) * a.val).arrow₂) = _
    simp

private lemma dimL : Module.finrank K.{u} L = 11 := by
  have hE : Module.finrank K.{u} E = 2 := by rw [E_coord.finrank_eq]; norm_num [Module.finrank_prod]
  have hF : Module.finrank K.{u} F = 3 := by rw [F_coord.finrank_eq]; norm_num [Module.finrank_prod]
  change Module.finrank K.{u} (E.{u} × F.{u} × F.{u} × F.{u}) = 11
  simp [Module.finrank_prod, hE, hF]

private abbrev D := regularDual K.{u} R.{u}

local instance : Module K.{u} D.{u} := inferInstanceAs (Module K.{u} (Module.Dual K.{u} R.{u}))

private def ev (φ : D.{u}) (a : R.{u}) : K.{u} := (show Module.Dual K.{u} R.{u} from φ) a

@[simp] private lemma ev_add (φ ψ : D.{u}) (a : R.{u}) : ev (φ + ψ) a = ev φ a + ev ψ a := rfl
@[simp] private lemma ev_zero (a : R.{u}) : ev (0 : D.{u}) a = 0 := rfl
@[simp] private lemma ev_smul (r : R.{u}) (φ : D.{u}) (a : R.{u}) : ev (r • φ) a = ev φ (a * r) := rfl
@[simp] private lemma ev_qsmul (q : K.{u}) (φ : D.{u}) (a : R.{u}) : ev (q • φ) a = q * ev φ a := rfl

private lemma D_ext {φ ψ : D.{u}} (h : ∀ a, ev φ a = ev ψ a) : φ = ψ := LinearMap.ext h

local instance : IsScalarTower K.{u} R.{u} D.{u} := IsScalarTower.of_algebraMap_smul (by
  intro q φ
  apply D_ext; intro a
  change ev φ (a * algebraMap K.{u} R.{u} q) = q * ev φ a
  rw [← Algebra.commutes, ← Algebra.smul_def]
  exact (show Module.Dual K.{u} R.{u} from φ).map_smul q a)

private lemma ev_basis (φ : D.{u}) (a : R.{u}) : ev φ a =
    a.first * ev φ R.e + a.second * ev φ R.f + a.loop * ev φ R.t +
      a.arrow₁ * ev φ R.x + a.arrow₂ * ev φ R.y := by
  have ha : a = a.first • R.e + a.second • R.f + a.loop • R.t +
      a.arrow₁ • R.x + a.arrow₂ • R.y := by
    apply R.eq_of_coords <;> simp [Algebra.smul_def, R.e, R.f, R.t, R.x, R.y]
  conv_lhs => rw [ha]
  have add (x y : R.{u}) : ev φ (x + y) = ev φ x + ev φ y :=
    (show Module.Dual K.{u} R.{u} from φ).map_add x y
  have smul (q : K.{u}) (x : R.{u}) : ev φ (q • x) = q * ev φ x :=
    (show Module.Dual K.{u} R.{u} from φ).map_smul q x
  simp only [add, smul]

private def delta (c : R.{u} → K.{u}) (ha : ∀ a b, c (a + b) = c a + c b)
    (hs : ∀ (q : K.{u}) a, c (q • a) = q * c a) : D.{u} :=
  (show Module.Dual K.{u} R.{u} from ⟨⟨c, ha⟩, hs⟩)

private def dSecond : D.{u} := delta R.second (by simp) (by simp [Algebra.smul_def])
private def dLoop : D.{u} := delta R.loop (by simp) (by simp [Algebra.smul_def])
private def dArrow₁ : D.{u} := delta R.arrow₁ (by simp) (by simp [Algebra.smul_def])
private def dArrow₂ : D.{u} := delta R.arrow₂ (by simp) (by simp [Algebra.smul_def])

@[simp] private lemma dSecond_ev (a : R.{u}) : ev dSecond a = a.second := rfl
@[simp] private lemma dLoop_ev (a : R.{u}) : ev dLoop a = a.loop := rfl
@[simp] private lemma dArrow₁_ev (a : R.{u}) : ev dArrow₁ a = a.arrow₁ := rfl
@[simp] private lemma dArrow₂_ev (a : R.{u}) : ev dArrow₂ a = a.arrow₂ := rfl

private lemma dimD : Module.finrank K.{u} D = 5 := by
  change Module.finrank K.{u} (Module.Dual K.{u} R.{u}) = 5
  simpa using dimR

private def cover : L.{u} →ₗ[R.{u}] D.{u} where
  toFun z := z.1.val • dLoop + z.2.1.val • dArrow₁ +
    z.2.2.1.val • dArrow₂ + z.2.2.2.val • dSecond
  map_add' _ _ := by
    apply D_ext; intro a
    simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul, ev_add]; abel
  map_smul' r z := by
    apply D_ext; intro a
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul,
      smul_add, mul_smul, smul_eq_mul]

private lemma cover_ev (z : L.{u}) (a : R.{u}) : ev (cover z) a =
    a.first * (z.1.val.loop + z.2.1.val.arrow₁ + z.2.2.1.val.arrow₂) +
      a.loop * z.1.val.first + a.arrow₁ * z.2.1.val.second +
      a.arrow₂ * z.2.2.1.val.second + a.second * z.2.2.2.val.second := by
  change ev (z.1.val • dLoop + z.2.1.val • dArrow₁ + z.2.2.1.val • dArrow₂ +
    z.2.2.2.val • dSecond) a = _
  simp; ring

private lemma cover_surj : Function.Surjective cover := by
  intro φ
  refine ⟨(makeE (ev φ R.t) (ev φ R.e), makeF (ev φ R.x) 0 0,
    makeF (ev φ R.y) 0 0, makeF (ev φ R.f) 0 0), ?_⟩
  apply D_ext; intro a
  rw [cover_ev, ev_basis φ a]
  simp [makeE, makeF]
  ring

private lemma cover_ker_diag {z : L.{u}} (hz : z ∈ LinearMap.ker cover) :
    R.Radical z.1.val ∧ R.Radical z.2.1.val ∧
      R.Radical z.2.2.1.val ∧ R.Radical z.2.2.2.val := by
  have he (a : R.{u}) := (cover_ev z a).symm.trans
    (congrArg (fun φ => ev φ a) (LinearMap.mem_ker.mp hz))
  exact ⟨⟨by simpa [R.t] using he R.t, (E_zero _).1⟩,
    ⟨(F_zero _).1, by simpa [R.x] using he R.x⟩,
    ⟨(F_zero _).1, by simpa [R.y] using he R.y⟩,
    ⟨(F_zero _).1, by simpa [R.f] using he R.f⟩⟩

private lemma smul_mem_of_sup {X : Type u} [AddCommGroup X] [Module R.{u} X]
    {S T : Submodule R.{u} X} (h : S ⊔ T = ⊤)
    {r : R.{u}} (hr : ∀ x ∈ T, r • x = 0) (x : X) : r • x ∈ S := by
  have hx : x ∈ S ⊔ T := h.symm ▸ Submodule.mem_top
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hx
  simpa [smul_add, hr t ht] using S.smul_mem r hs

private lemma cover_small (S : Submodule R.{u} L.{u}) (h : S ⊔ LinearMap.ker cover = ⊤) :
    S = ⊤ := by
  suffices hker : LinearMap.ker cover ≤ S by simpa [sup_eq_left.mpr hker] using h
  have hsmul (r : R.{u}) (hr : R.Radical r) (z : L.{u}) : r • z ∈ S := by
    apply smul_mem_of_sup h _ z
    intro w hw
    obtain ⟨h₀, h₁, h₂, h₃⟩ := cover_ker_diag hw
    apply Prod.ext
    · exact Subtype.ext (R.radical_mul hr h₀)
    apply Prod.ext
    · exact Subtype.ext (R.radical_mul hr h₁)
    apply Prod.ext
    · exact Subtype.ext (R.radical_mul hr h₂)
    · exact Subtype.ext (R.radical_mul hr h₃)
  intro z hz
  obtain ⟨h₀, h₁, h₂, h₃⟩ := cover_ker_diag hz
  have m₀ : (z.1, 0, 0, 0) ∈ S := by
    convert hsmul z.1.val h₀ (eE, 0, 0, 0) using 1
    exact Prod.ext (Subtype.ext z.1.property.symm) (by simp)
  have m₁ : (0, z.2.1, 0, 0) ∈ S := by
    convert hsmul z.2.1.val h₁ (0, fF, 0, 0) using 1
    exact Prod.ext (by simp) (Prod.ext (Subtype.ext z.2.1.property.symm) (by simp))
  have m₂ : (0, 0, z.2.2.1, 0) ∈ S := by
    convert hsmul z.2.2.1.val h₂ (0, 0, fF, 0) using 1
    exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (Subtype.ext z.2.2.1.property.symm) (by simp)))
  have m₃ : (0, 0, 0, z.2.2.2) ∈ S := by
    convert hsmul z.2.2.2.val h₃ (0, 0, 0, fF) using 1
    exact Prod.ext (by simp) (Prod.ext (by simp) (Prod.ext (by simp) (Subtype.ext z.2.2.2.property.symm)))
  simpa using S.add_mem (S.add_mem (S.add_mem m₀ m₁) m₂) m₃

private abbrev U : Submodule R.{u} L.{u} := LinearMap.ker cover
private abbrev uObj : ModuleCat.{u} R.{u} := ModuleCat.of R.{u} U.{u}

local instance : Module.Finite K.{u} U.{u} := by
  change Module.Finite K.{u} ↥((U.{u}).restrictScalars K.{u})
  infer_instance

private lemma is_cover : IsProjectiveCover (ModuleCat.ofHom cover.{u}) := by
  refine ⟨?_, cover_surj, cover_small⟩
  exact ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R.{u} L.{u})

private lemma dimU : Module.finrank K.{u} U = 6 := by
  have h := (cover.restrictScalars K.{u}).finrank_range_add_finrank_ker
  have hs : Function.Surjective (cover.restrictScalars K.{u}) := cover_surj
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, dimD, dimL] at h
  change 5 + Module.finrank K.{u} U = 11 at h
  omega


private lemma radical_scalar (r a : R.{u}) (ha : R.Radical a) :
    r * a = algebraMap K.{u} R.{u} r.first * a := by
  apply R.eq_of_coords <;> simp [ha.1, ha.2]

set_option synthInstance.maxHeartbeats 120000 in
private lemma scalarU (r : R.{u}) (z : U.{u}) : r • z = SMul.smul r.first z := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := cover_ker_diag z.property
  apply Subtype.ext
  exact Prod.ext (Subtype.ext (radical_scalar r _ h₀))
    (Prod.ext (Subtype.ext (radical_scalar r _ h₁))
      (Prod.ext (Subtype.ext (radical_scalar r _ h₂)) (Subtype.ext (radical_scalar r _ h₃))))

private abbrev indexU := Fin (Module.finrank K.{u} U.{u})
private abbrev L₂ : Type u := indexU.{u} → E.{u}

private noncomputable def coordU : U.{u} ≃ₗ[K.{u}] (indexU.{u} → K.{u}) :=
  (Module.finBasis K.{u} U.{u}).equivFun

private noncomputable def cover₂ : L₂.{u} →ₗ[R.{u}] U.{u} where
  toFun z := coordU.symm fun j => (z j).val.first
  map_add' z w := by
    apply coordU.injective
    simp only [LinearEquiv.apply_symm_apply, map_add]
    rfl
  map_smul' r z := by
    apply coordU.injective
    rw [RingHom.id_apply, scalarU]
    refine Eq.trans ?_ (coordU.map_smul r.first
      (coordU.symm fun j => (z j).val.first)).symm
    simp only [LinearEquiv.apply_symm_apply] <;> rfl

private lemma cover₂_diag (z : L₂.{u}) :
    z ∈ LinearMap.ker cover₂ ↔ ∀ j, (z j).val.first = 0 := by
  rw [LinearMap.mem_ker]
  change coordU.symm (fun j => (z j).val.first) = 0 ↔ _
  constructor
  · intro hz j
    have hh := congrArg (fun w : U.{u} => coordU w j) hz
    simpa only [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero, Pi.zero_apply] using hh
  · intro hz
    have hh : (fun j : indexU.{u} => (z j).val.first) = 0 := funext hz
    rw [hh, LinearEquiv.map_zero]

private lemma cover₂_surj : Function.Surjective cover₂ := by
  intro z
  refine ⟨fun j => makeE (coordU z j) 0, ?_⟩
  exact coordU.symm_apply_apply z

private lemma cover₂_small (S : Submodule R.{u} L₂.{u})
    (h : S ⊔ LinearMap.ker cover₂ = ⊤) : S = ⊤ := by
  classical
  suffices hker : LinearMap.ker cover₂ ≤ S by simpa [sup_eq_left.mpr hker] using h
  have hsmul (r : R.{u}) (hr : R.Radical r) (z : L₂.{u}) : r • z ∈ S := by
    apply smul_mem_of_sup h _ z
    intro w hw
    funext j
    exact Subtype.ext (R.radical_mul hr ⟨(cover₂_diag w).mp hw j, (E_zero _).1⟩)
  intro z hz
  have single_mem (j : indexU.{u}) : Pi.single j (z j) ∈ S := by
    have hj : R.Radical (z j).val := ⟨(cover₂_diag z).mp hz j, (E_zero _).1⟩
    convert hsmul (z j).val hj (Pi.single j eE) using 1
    funext k
    by_cases hk : k = j
    · subst k
      simp only [Pi.single_eq_same, Pi.smul_apply]
      exact Subtype.ext (z j).property.symm
    · simp [Pi.single_eq_of_ne hk]
  convert S.sum_mem (fun j (_ : j ∈ Finset.univ) => single_mem j) using 1
  funext j
  simp [Finset.sum_apply, Pi.single_apply]

private noncomputable def repeatKerEquiv : LinearMap.ker cover₂ ≃ₗ[R.{u}] U.{u} where
  toFun z := coordU.symm fun j => (z.val j).val.loop
  invFun z := ⟨fun j => makeE 0 (coordU z j), (cover₂_diag _).mpr (fun _ => rfl)⟩
  left_inv z := by
    apply Subtype.ext; funext j; apply E_coord.injective
    have hj := (cover₂_diag z.val).mp z.property j
    change (0, coordU (coordU.symm (fun j => (z.val j).val.loop)) j) = _
    rw [LinearEquiv.apply_symm_apply]
    exact Prod.ext hj.symm rfl
  right_inv z := coordU.symm_apply_apply z
  map_add' z w := by
    apply coordU.injective
    simp only [LinearEquiv.apply_symm_apply, map_add]
    rfl
  map_smul' r z := by
    apply coordU.injective
    rw [RingHom.id_apply, scalarU]
    refine Eq.trans ?_ (coordU.map_smul r.first
      (coordU.symm fun j => (z.val j).val.loop)).symm
    simp only [LinearEquiv.apply_symm_apply]
    funext j
    change (r * (z.val j).val).loop = r.first * (z.val j).val.loop
    simp [(cover₂_diag z.val).mp z.property j]

private def coverHom : ModuleCat.of R.{u} L.{u} ⟶ D.{u} :=
  ConcreteCategory.ofHom (C := ModuleCat R.{u}) cover

private noncomputable def cover₂Hom : ModuleCat.of R.{u} L₂.{u} ⟶ uObj.{u} :=
  ConcreteCategory.ofHom (C := ModuleCat R.{u}) cover₂

local instance : Module.Projective R.{u} L₂.{u} := by
  let i : L₂.{u} →ₗ[R.{u}] (indexU.{u} → R.{u}) :=
    LinearMap.piMap fun _ => (leftIdeal R.e).subtype
  let p : (indexU.{u} → R.{u}) →ₗ[R.{u}] L₂.{u} :=
    LinearMap.piMap fun _ => leftProjection R.e R.idem_e
  let : Module.Free R.{u} (indexU.{u} → R.{u}) :=
    Module.Free.of_basis (Pi.basisFun R.{u} indexU.{u})
  apply Module.Projective.of_split i p
  apply LinearMap.ext
  intro z
  funext j
  exact Subtype.ext (z j).property

private lemma first_two_syzygies :
    IsSyzygy 1 D.{u} uObj.{u} ∧ IsSyzygy (1 + 1) D.{u} uObj.{u} := by
  constructor
  · exact ⟨_, coverHom, is_cover, ⟨Iso.refl uObj.{u}⟩⟩
  · refine ⟨_, coverHom, is_cover, _, cover₂Hom, ?_, ⟨repeatKerEquiv.toModuleIso⟩⟩
    exact ⟨ModuleCat.projective_of_categoryTheory_projective (ModuleCat.of R.{u} L₂.{u}),
      cover₂_surj, cover₂_small⟩

private lemma dual_injective : Module.Injective R.{u} D.{u} where
  out X Y _ _ _ _ f hf g := by
    let : Module K.{u} X := Module.compHom X (algebraMap K.{u} R.{u})
    let : Module K.{u} Y := Module.compHom Y (algebraMap K.{u} R.{u})
    let : IsScalarTower K.{u} R.{u} X := IsScalarTower.of_compHom ..
    let : IsScalarTower K.{u} R.{u} Y := IsScalarTower.of_compHom ..
    let fK := f.restrictScalars K.{u}
    obtain ⟨p, hp⟩ := fK.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let h : Y →ₗ[R.{u}] D.{u} :=
      { toFun := fun y => delta (fun a => ev (g (p (a • y))) 1)
          (by intro a b; simp [add_smul])
          (by
            intro q a
            rw [smul_assoc, map_smul, ← ev_qsmul]
            exact congrArg (fun φ => ev φ 1) ((g.restrictScalars K.{u}).map_smul q (p (a • y))))
        map_add' := by
          intro y z; apply D_ext; intro a
          change ev (g (p (a • (y + z)))) 1 = ev (g (p (a • y))) 1 + ev (g (p (a • z))) 1
          simp [smul_add]
        map_smul' := by
          intro r y; apply D_ext; intro a
          change ev (g (p (a • (r • y)))) 1 = ev (g (p ((a * r) • y))) 1
          rw [mul_smul] }
    refine ⟨h, fun x => D_ext fun a => ?_⟩
    have hp' (z : X) : p (f z) = z := LinearMap.congr_fun hp z
    change ev (g (p (a • f x))) 1 = ev (g x) a
    rw [← f.map_smul, hp', g.map_smul, ev_smul, one_mul]

private lemma ev_smul_f (r : R.{u}) (φ : D.{u}) : ev (r • φ) R.f = r.second * ev φ R.f := by
  have h : R.f * r = r.second • R.f := by
    apply R.eq_of_coords <;> simp [R.f, Algebra.smul_def]
  rw [ev_smul, h]
  exact (show Module.Dual K.{u} R.{u} from φ).map_smul _ _

private def H : Submodule R.{u} D.{u} where
  carrier := {φ | ev φ R.f = 0}
  zero_mem' := ev_zero _
  add_mem' ha hb := by change ev (_ + _) R.f = 0; rw [ev_add, ha, hb, add_zero]
  smul_mem' r φ h := by change ev (r • φ) R.f = 0; rw [ev_smul_f, h, mul_zero]

private def projH : D.{u} →ₗ[R.{u}] H.{u} where
  toFun φ := ⟨φ - ev φ R.f • dSecond, by
    change ev (φ - ev φ R.f • dSecond) R.f = 0
    change ev φ R.f - ev φ R.f * (R.f).second = 0
    simp [R.f]⟩
  map_add' φ ψ := by
    apply Subtype.ext; apply D_ext; intro a
    change ev φ a + ev ψ a - (ev φ R.f + ev ψ R.f) * a.second =
      (ev φ a - ev φ R.f * a.second) + (ev ψ a - ev ψ R.f * a.second)
    ring
  map_smul' r φ := by
    apply Subtype.ext; apply D_ext; intro a
    change ev φ (a * r) - ev (r • φ) R.f * a.second =
      ev φ (a * r) - ev φ R.f * (a * r).second
    rw [ev_smul_f, R.second_mul]
    ring

local instance : Module.Injective R.{u} H.{u} := by
  let := dual_injective
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := Module.Injective.out f hf ((H.{u}).subtype.comp g)
  refine ⟨projH.comp h, fun x => ?_⟩
  change projH (h (f x)) = g x
  rw [hh x]
  apply Subtype.ext
  change (g x).val - ev (g x).val R.f • dSecond = (g x).val
  have hz : ev (g x).val R.f = 0 := (g x).property
  rw [hz, zero_smul, sub_zero]

private abbrev J : Type u := Fin 3 → H.{u}

private def gens : Fin 3 → H.{u} :=
  ![⟨dLoop, rfl⟩, ⟨dArrow₁, rfl⟩, ⟨dArrow₂, rfl⟩]

private def embed : R.{u} →ₗ[R.{u}] J.{u} where
  toFun a j := a • gens j
  map_add' a b := by funext j; exact add_smul a b _
  map_smul' a b := by funext j; exact mul_smul a b _

@[simp] private lemma embed_ev₀ (a b : R.{u}) : ev (embed a 0).val b = (b * a).loop := rfl
@[simp] private lemma embed_ev₁ (a b : R.{u}) : ev (embed a 1).val b = (b * a).arrow₁ := rfl
@[simp] private lemma embed_ev₂ (a b : R.{u}) : ev (embed a 2).val b = (b * a).arrow₂ := rfl

private lemma embed_inj : Function.Injective embed.{u} := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro a ha
  have eq (j : Fin 3) (b : R.{u}) := congrArg (fun z : J => ev (z j).val b) (LinearMap.mem_ker.mp ha)
  exact R.eq_of_coords (by simpa [R.t] using eq 0 R.t)
    (by simpa [R.x] using eq 1 R.x)
    (by simpa [R.e] using eq 0 R.e)
    (by simpa [R.e] using eq 1 R.e)
    (by simpa [R.e] using eq 2 R.e)

private lemma socle_in_range (z : J.{u})
    (h : ∀ j, ev (z j).val R.t = 0 ∧ ev (z j).val R.x = 0 ∧ ev (z j).val R.y = 0) :
    z ∈ LinearMap.range embed := by
  refine ⟨⟨0, 0, ev (z 0).val R.e, ev (z 1).val R.e, ev (z 2).val R.e⟩, ?_⟩
  funext j
  apply Subtype.ext; apply D_ext; intro a
  have hz : ev (z j).val R.f = 0 := (z j).property
  rw [ev_basis (z j).val a, hz, (h j).1, (h j).2.1, (h j).2.2]
  fin_cases j <;> simp

private lemma radical_into_range (r : R.{u}) (hr : R.Radical r) (z : J.{u}) :
    r • z ∈ LinearMap.range embed := by
  apply socle_in_range
  intro j
  change ev (r • (z j).val) R.t = 0 ∧ ev (r • (z j).val) R.x = 0 ∧
    ev (r • (z j).val) R.y = 0
  simp only [ev_smul, R.radical_mul (show R.Radical R.t from ⟨rfl, rfl⟩) hr,
    R.radical_mul (show R.Radical R.x from ⟨rfl, rfl⟩) hr, R.radical_mul (show R.Radical R.y from ⟨rfl, rfl⟩) hr]
  exact ⟨(show Module.Dual K.{u} R.{u} from (z j).val).map_zero,
    (show Module.Dual K.{u} R.{u} from (z j).val).map_zero,
    (show Module.Dual K.{u} R.{u} from (z j).val).map_zero⟩

private lemma embed_essential (S : Submodule R.{u} J.{u}) (h : S ⊓ LinearMap.range embed = ⊥) :
    S = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro z hz
  have killed (r : R.{u}) (hr : R.Radical r) : r • z = 0 :=
    (Submodule.mem_bot (R := R.{u})).mp (h ▸ ⟨S.smul_mem r hz, radical_into_range r hr z⟩)
  have vanish (r : R.{u}) (hr : R.Radical r) (he : R.e * r = r) (j : Fin 3) :
      ev (z j).val r = 0 := by
    have hh := congrArg (fun v : J => ev (v j).val R.e) (killed r hr)
    change ev (r • (z j).val) R.e = 0 at hh
    simpa [he] using hh
  have hz' : z ∈ LinearMap.range embed := socle_in_range z fun j =>
    ⟨vanish _ ⟨rfl, rfl⟩ (by apply R.eq_of_coords <;> simp [R.e, R.t]) j,
      vanish _ ⟨rfl, rfl⟩ (by apply R.eq_of_coords <;> simp [R.e, R.x]) j,
      vanish _ ⟨rfl, rfl⟩ (by apply R.eq_of_coords <;> simp [R.e, R.y]) j⟩
  exact (Submodule.mem_bot (R := R.{u})).mp (h ▸ ⟨hz, hz'⟩)

private def embedHom : ModuleCat.of R.{u} R.{u} ⟶ ModuleCat.of R.{u} J.{u} := ModuleCat.ofHom embed

private lemma is_envelope : IsInjectiveEnvelope embedHom.{u} :=
  ⟨Module.injective_object_of_injective_module R.{u} J.{u}, embed_inj, embed_essential⟩


private lemma injective_of_essential {X Y Z : Type u} [AddCommGroup X] [Module R.{u} X]
    [AddCommGroup Y] [Module R.{u} Y] [AddCommGroup Z] [Module R.{u} Z]
    (f : X →ₗ[R.{u}] Y) (g : Y →ₗ[R.{u}] Z)
    (essential : ∀ S : Submodule R.{u} Y, S ⊓ LinearMap.range f = ⊥ → S = ⊥)
    (hinj : Function.Injective (g.comp f)) : Function.Injective g := by
  apply LinearMap.ker_eq_bot.mp
  apply essential
  rw [Submodule.eq_bot_iff]
  rintro y ⟨hy, x, rfl⟩
  have hx : (g.comp f) x = (g.comp f) 0 := by
    rw [map_zero]
    exact LinearMap.mem_ker.mp hy
  rw [hinj hx, map_zero]

private lemma envelope_quotient_iso {I : ModuleCat R.{u}} {f : ModuleCat.of R.{u} R.{u} ⟶ I}
    (hf : IsInjectiveEnvelope f) :
    Nonempty (ModuleCat.of R.{u} (I ⧸ LinearMap.range f.hom) ≅
      ModuleCat.of R.{u} (J.{u} ⧸ LinearMap.range embed)) := by
  let : Injective I := hf.1
  let : Module.Injective R.{u} I := Module.injective_module_of_injective_object R.{u} I
  obtain ⟨h, hh⟩ := Module.Injective.out f.hom hf.2.1 embed
  have hcomp : h.comp f.hom = embed := LinearMap.ext hh
  have hInj : Function.Injective h := injective_of_essential _ _ hf.2.2 (hcomp ▸ embed_inj)
  obtain ⟨l, hl⟩ := Module.Injective.out h hInj (LinearMap.id : I →ₗ[R.{u}] I)
  have hlcomp : l.comp embed = f.hom := LinearMap.ext fun a => by
    change l (embed a) = f.hom a
    rw [← hh a]
    exact hl _
  have lInj : Function.Injective l := injective_of_essential _ _ embed_essential (hlcomp ▸ hf.2.1)
  let e : I ≃ₗ[R.{u}] J.{u} := LinearEquiv.ofBijective h ⟨hInj, fun z => ⟨l z, lInj (hl (l z))⟩⟩
  have hmap : Submodule.map (e : I →ₗ[R.{u}] J.{u}) (LinearMap.range f.hom) = LinearMap.range embed := by
    rw [← LinearMap.range_comp]
    exact congrArg LinearMap.range hcomp
  exact ⟨(Submodule.Quotient.equiv _ _ e hmap).toModuleIso⟩

private lemma dimension_iso {M N : ModuleCat R.{u}} (e : M ≅ N) :
    vectorDimension K.{u} R.{u} M = vectorDimension K.{u} R.{u} N := by
  let : Module K.{u} M := Module.compHom M (algebraMap K.{u} R.{u})
  let : Module K.{u} N := Module.compHom N (algebraMap K.{u} R.{u})
  let : IsScalarTower K.{u} R.{u} M := IsScalarTower.of_compHom K.{u} R.{u} M
  let : IsScalarTower K.{u} R.{u} N := IsScalarTower.of_compHom K.{u} R.{u} N
  exact (e.toLinearEquiv.restrictScalars K.{u}).finrank_eq

private lemma dimension_of (X : Type u) [AddCommGroup X] [Module R.{u} X]
    [m : Module K.{u} X] [IsScalarTower K.{u} R.{u} X] :
    vectorDimension K.{u} R.{u} (ModuleCat.of R.{u} X) = Module.finrank K.{u} X := by
  have hm : Module.compHom X (algebraMap K.{u} R.{u}) = m :=
    Module.ext' _ _ fun q x => IsScalarTower.algebraMap_smul R.{u} q x
  unfold vectorDimension
  exact congrArg (fun m' : Module K.{u} X => @Module.finrank K.{u} X _ _ m') hm

private def evalF : D.{u} →ₗ[K.{u}] K.{u} where
  toFun φ := ev φ R.f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

local instance : Module.Finite K.{u} D.{u} := by
  change Module.Finite K.{u} (Module.Dual K.{u} R.{u})
  infer_instance

private lemma dimH : Module.finrank K.{u} H = 4 := by
  have hs : Function.Surjective evalF := fun q => ⟨q • dSecond, by
    change ev (q • dSecond) R.f = q
    simp [R.f]⟩
  have h := evalF.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self, dimD] at h
  change 1 + Module.finrank K.{u} H = 5 at h
  omega

local instance : Module.Finite K.{u} H.{u} := by
  change Module.Finite K.{u} ↥((H.{u}).restrictScalars K.{u})
  infer_instance

private lemma dimJ : Module.finrank K.{u} J = 12 := by
  simp [Module.finrank_pi_fintype, dimH]

private lemma dimCosyzygy :
    vectorDimension K.{u} R.{u} (ModuleCat.of R.{u} (J.{u} ⧸ LinearMap.range embed)) = 7 := by
  rw [dimension_of, Submodule.finrank_quotient, dimJ]
  have hr := LinearMap.finrank_range_of_inj (f := embed.restrictScalars K.{u}) embed_inj
  change Module.finrank K.{u} ↥(LinearMap.range embed) = Module.finrank K.{u} R.{u} at hr
  rw [hr, dimR]

private lemma first_cosyzygy_dim {P : ModuleCat R.{u}}
    (h : IsCosyzygy 1 (ModuleCat.of R.{u} R.{u}) P) : vectorDimension K.{u} R.{u} P = 7 := by
  obtain ⟨I, f, hf, ⟨e⟩⟩ := h
  obtain ⟨e'⟩ := envelope_quotient_iso hf
  exact (dimension_iso (e.symm ≪≫ e')).trans dimCosyzygy

private theorem counterexample (h : type_of% @OMA.S_mo_312311.main.{u}) : False := by
  obtain ⟨P, _, hP, _, _, hdim⟩ :=
    h K.{u} R.{u} 1 1 (by decide) (by decide) uObj.{u} uObj.{u}
      first_two_syzygies.1 first_two_syzygies.2 ⟨Iso.refl uObj.{u}⟩
  have hh := hdim rfl
  rw [first_cosyzygy_dim hP, dimension_of, dimU] at hh
  omega

end MO312311

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_312311.main) := MO312311.counterexample
