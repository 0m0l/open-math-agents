import OMAStatements.S_mo_6799
import Mathlib

-- Problem: mo-6799
-- Upstream: https://mathoverflow.net/questions/6799
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_6799
open OMA.S_mo_6799

local instance grp (A : AbGrp) : AddCommGroup A.Carrier where
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  add_comm := A.add_comm
  zero_add := A.zero_add
  add_zero a := (A.add_comm _ _).trans (A.zero_add a)
  neg_add_cancel := A.add_left_neg
  nsmul := @nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩
  zsmul := @zsmulRec _ ⟨A.zero⟩ ⟨A.add⟩ ⟨A.neg⟩ (@nsmulRec _ ⟨A.zero⟩ ⟨A.add⟩)

theorem mz (K : FieldData) (a : K.Carrier) : K.mul a K.zero = K.zero := by
  have h := K.left_distrib a K.zero K.zero
  rw [K.zero_add] at h
  let : AddCommGroup K.Carrier := grp (fieldAbGrp K)
  exact add_left_cancel (a := K.mul a K.zero) (h.symm.trans (add_zero _).symm)

local instance cr (K : FieldData) : CommRing K.Carrier where
  __ := grp (fieldAbGrp K)
  mul := K.mul
  one := K.one
  mul_assoc := K.mul_assoc
  mul_comm := K.mul_comm
  one_mul := K.one_mul
  mul_one a := (K.mul_comm _ _).trans (K.one_mul a)
  left_distrib := K.left_distrib
  right_distrib a b c := by
    change K.mul (K.add a b) c = K.add (K.mul _ _) (K.mul _ _)
    rw [K.mul_comm, K.left_distrib, K.mul_comm c a, K.mul_comm c b]
  mul_zero := mz K
  zero_mul a := (K.mul_comm _ _).trans (mz K a)

theorem diff {A B : AbGrp} (f : AbHom A B) (a b : A.Carrier) :
    f.toFun (A.add a (A.neg b)) = B.add (f.toFun a) (B.neg (f.toFun b)) := by
  let g : A.Carrier →+ B.Carrier := AddMonoidHom.mk' f.toFun f.map_add
  exact (map_add g a (-b)).trans (congrArg (g a + ·) (map_neg g b))

theorem exchange (A : AbGrp) (a b c d : A.Carrier) :
    A.add (A.add a (A.neg b)) (A.neg (A.add c (A.neg d))) =
    A.add (A.add a (A.neg c)) (A.neg (A.add b (A.neg d))) := by
  change a + -b + -(c + -d) = a + -c + -(b + -d)
  abel

theorem kernel {A B : AbGrp} (f : AbHom A B) {a b : A.Carrier}
    (h : f.toFun a = f.toFun b) : f.toFun (A.add a (A.neg b)) = B.zero := by
  rw [diff, h, B.add_comm, B.add_left_neg]

theorem indep (S : TwoChartHomSystem) {f : GlobalQ S} (l m : LocalLift S f)
    (x y : S.homK₀₁.Carrier) (hx : IsObstructionCocycle S l x)
    (hy : IsObstructionCocycle S m y) :
    IsCechCoboundary S (S.homK₀₁.add x (S.homK₀₁.neg y)) := by
  obtain ⟨a, ha⟩ := S.exact₀ _ (kernel S.π₀ (l.lift₀.trans m.lift₀.symm))
  obtain ⟨b, hb⟩ := S.exact₁ _ (kernel S.π₁ (l.lift₁.trans m.lift₁.symm))
  refine ⟨a, b, S.ι₀₁_inj _ _ ?_⟩
  unfold IsObstructionCocycle at hx hy
  rw [diff, hx, hy, diff, ← S.resI₀_ι₀, ← S.resI₁_ι₁, ha, hb, diff, diff]
  exact exchange _ _ _ _ _

theorem glue (S : TwoChartHomSystem) {f : GlobalQ S} (l : LocalLift S f)
    (x : S.homK₀₁.Carrier) (hx : IsObstructionCocycle S l x) :
    (∃ g : GlobalI S, IsGlobalLift S f g) ↔ IsCechCoboundary S x := by
  constructor
  · rintro ⟨g, h₀, h₁⟩
    let m : LocalLift S f := ⟨g.g₀, g.g₁, h₀, h₁⟩
    have hm : IsObstructionCocycle S m 0 := by
      let i : S.homK₀₁.Carrier →+ S.homI₀₁.Carrier :=
        AddMonoidHom.mk' S.ι₀₁.toFun S.ι₀₁.map_add
      change i 0 = S.resI₀.toFun g.g₀ + -S.resI₁.toFun g.g₁
      rw [map_zero, g.compat, add_neg_cancel]
    have h := indep S l m x 0 hx hm
    change IsCechCoboundary S (x + -0) at h
    simpa using h
  · rintro ⟨a,b,rfl⟩
    unfold IsObstructionCocycle at hx
    rw [diff, ← S.resI₀_ι₀, ← S.resI₁_ι₁] at hx
    refine ⟨⟨S.homI₀.add l.l₀ (S.homI₀.neg (S.ι₀.toFun a)),
      S.homI₁.add l.l₁ (S.homI₁.neg (S.ι₁.toFun b)), ?_⟩, ?_, ?_⟩
    · rw [diff, diff]
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg]
      change S.homI₀₁.add _ (S.homI₀₁.neg _) = S.homI₀₁.zero
      rw [exchange, hx, S.homI₀₁.add_comm, S.homI₀₁.add_left_neg]
    · dsimp only
      rw [diff, l.lift₀, S.π₀_ι₀]
      change f.f₀ + -0 = f.f₀
      simp
    · dsimp only
      rw [diff, l.lift₁, S.π₁_ι₁]
      change f.f₁ + -0 = f.f₁
      simp

theorem rankTwo {R : Type} [CommRing R] (hne : (0 : R) ≠ 1)
    (x y z p q r : R)
    (h : ∀ i j k : R, ∃ a b : R, a*x+b*p=i ∧ a*y+b*q=j ∧ a*z+b*r=k) : False := by
  obtain ⟨a,b,A,B,C⟩ := h 1 0 0
  obtain ⟨c,d,D,E,F⟩ := h 0 1 0
  obtain ⟨e,f,G,H,I⟩ := h 0 0 1
  let det (s t u v w l m n o : R) := s*(w*o-l*n)-t*(v*o-l*m)+u*(v*n-w*m)
  have hz : det (a*x+b*p) (a*y+b*q) (a*z+b*r)
      (c*x+d*p) (c*y+d*q) (c*z+d*r) (e*x+f*p) (e*y+f*q) (e*z+f*r) = 0 := by
    unfold det
    ring
  rw [A,B,C,D,E,F,G,H,I] at hz
  exact hne (by simpa [det] using hz.symm)

def mono (K : FieldData) (d : ℕ) : PolyFun K :=
  ⟨fun n => if n = d then K.one else K.zero,
    d+1, fun n hn => if_neg (by omega)⟩

theorem noLift (K : FieldData) :
    ¬ ∃ g : GlobalI (p1TrivialBundleSystem K),
      IsGlobalLift (p1TrivialBundleSystem K) (p1EvalMorph K) g := by
  rintro ⟨g,h,_⟩
  have hc := congrArg (fun p : LaurFun K => p.val 1) g.compat
  exact K.zero_ne_one (hc.symm.trans h)

theorem constantCompat (K : FieldData) :
    (resPos K).toFun (mono K 0) = (resNeg K).toFun (mono K 0) := by
  apply Subtype.ext
  funext n
  simp only [resPos, resNeg, mono]
  split_ifs <;> first | rfl | omega

def lin (K : FieldData) (a b c : K.Carrier) : BivPoly K :=
  ⟨fun i j => if i = 0 ∧ j = 0 then a else if i = 1 ∧ j = 0 then b
    else if i = 0 ∧ j = 1 then c else K.zero,
    2, fun i j h => by dsimp only; split_ifs <;> first | rfl | omega⟩

theorem onto (K : FieldData) (q : FatConormal K) :
    ∃ p₁ p₂ p₃ : BivPoly K, fatConormalMap p₁ p₂ p₃ = q := by
  refine ⟨lin K q.c20 q.c30 q.c21, lin K q.c11 K.zero K.zero,
    lin K q.c02 q.c12 q.c03, ?_⟩
  have az (x : K.Carrier) : K.add x K.zero = x :=
    (K.add_comm _ _).trans (K.zero_add x)
  simp [fatConormalMap, fatProj, fatGlobalLift, bivAdd, bivMulX2,
    bivMulXY, bivMulY2, lin, az, K.zero_add]

theorem obstruction (S : TwoChartHomSystem) {f : GlobalQ S} (l : LocalLift S f) :
    ∃ x, IsObstructionCocycle S l x ∧ ∀ y, IsObstructionCocycle S l y → y = x := by
  have h : S.π₀₁.toFun (S.resI₀.toFun l.l₀) = S.π₀₁.toFun (S.resI₁.toFun l.l₁) := by
    rw [← S.resQ₀_π₀, ← S.resQ₁_π₁, l.lift₀, l.lift₁, f.compat]
  obtain ⟨x,hx⟩ := S.exact₀₁ _ (kernel _ h)
  exact ⟨x,hx,fun y hy => S.ι₀₁_inj _ _ (Eq.trans hy hx.symm)⟩

theorem nonspan (K : FieldData) (u v : BivPoly K) :
    ¬ ∀ (i j k : K.Carrier), ∃ (a b : K.Carrier),
      K.add (K.mul a (u.1 2 0)) (K.mul b (v.1 2 0)) = i ∧
      K.add (K.mul a (u.1 1 1)) (K.mul b (v.1 1 1)) = j ∧
      K.add (K.mul a (u.1 0 2)) (K.mul b (v.1 0 2)) = k :=
  rankTwo (R := K.Carrier) K.zero_ne_one (u.val 2 0) (u.val 1 1) (u.val 0 2)
    (v.val 2 0) (v.val 1 1) (v.val 0 2)

end OMA.Aux_mo_6799

open OMA.S_mo_6799 OMA.Aux_mo_6799 in
theorem OMA.solution : type_of% @OMA.S_mo_6799.main := by
  refine ⟨fun S f l => ⟨obstruction S l, indep S l, glue S l⟩, ?_, ?_, ?_⟩
  · intro K
    let l : LocalLift (p1TrivialBundleSystem K) (p1EvalMorph K) :=
      ⟨⟨mono K 1, rfl⟩, polyZero K, rfl, rfl⟩
    obtain ⟨x,hx,_⟩ := obstruction _ l
    exact ⟨⟨l,x,hx,fun h => noLift K ((glue _ l x hx).mpr h)⟩,noLift K⟩
  · intro K
    exact ⟨⟨⟨mono K 1,rfl⟩,rfl⟩,⟨⟨mono K 0,mono K 0,constantCompat K⟩,rfl,rfl⟩⟩
  · intro K
    refine ⟨fun u v _ _ => nonspan K u v, ?_, onto K⟩
    intro a b c
    refine ⟨?_,rfl⟩
    simp [InFatIdeal, fatGlobalLift, bivAdd, bivMulX2, bivMulXY, bivMulY2, K.zero_add]
