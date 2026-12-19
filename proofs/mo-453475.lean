import OMAStatements.S_mo_453475

/-!
# Proof of MathOverflow 453475: Langlands Parameters and Weyl Group Actions

Constructive proof (zero `Classical.choice`, axioms `[propext, Quot.sound]`) of the
main theorem in `OMAStatements.S_mo_453475`.
-/

namespace OMA.P_mo_453475
open OMA.S_mo_453475

universe u

/-! ### 1. Basic Group and Automorphism Action Lemmas -/

private theorem grp_mul_left_cancel {G : GroupObj.{u}} {a b c : G.Carrier}
    (h : G.mul a b = G.mul a c) : b = c := by
  have h1 := congrArg (G.mul (G.inv a)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.inv_mul, G.one_mul, G.one_mul] at h1
  exact h1

private theorem grp_inv_one (G : GroupObj.{u}) : G.inv G.one = G.one := by
  apply grp_mul_left_cancel (a := G.one)
  rw [G.mul_inv, G.mul_one]

private theorem grp_inv_mul (G : GroupObj.{u}) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  apply grp_mul_left_cancel (a := G.mul a b)
  rw [G.mul_inv]
  calc G.one = G.mul a (G.inv a) := (G.mul_inv a).symm
    _ = G.mul a (G.mul G.one (G.inv a)) := by rw [G.one_mul]
    _ = G.mul a (G.mul (G.mul b (G.inv b)) (G.inv a)) := by rw [G.mul_inv]
    _ = G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) := by
        rw [G.mul_assoc b (G.inv b) (G.inv a), ← G.mul_assoc a b]

private theorem aut_map_one {Γ H : GroupObj.{u}} (ρ : GrpAutAction Γ H) (γ : Γ.Carrier) :
    ρ.act γ H.one = H.one := by
  apply grp_mul_left_cancel (a := ρ.act γ H.one)
  rw [← ρ.act_mul_elem, H.one_mul, H.mul_one]

private theorem aut_map_inv {Γ H : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (γ : Γ.Carrier) (h : H.Carrier) :
    ρ.act γ (H.inv h) = H.inv (ρ.act γ h) := by
  apply grp_mul_left_cancel (a := ρ.act γ h)
  rw [← ρ.act_mul_elem, H.mul_inv, aut_map_one, H.mul_inv]

/-! ### 2. Semidirect Product Group Laws and Conjugation -/

private theorem sdpMul_assoc {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x y z : SdpCarrier H Γ) :
    sdpMul ρ (sdpMul ρ x y) z = sdpMul ρ x (sdpMul ρ y z) := by
  apply Prod.ext
  · dsimp only [sdpMul]
    rw [H.mul_assoc, ρ.act_mul_elem, ρ.act_mul_grp]
  · dsimp only [sdpMul]
    exact Γ.mul_assoc x.2 y.2 z.2

private theorem sdpOne_mul {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x : SdpCarrier H Γ) :
    sdpMul ρ (sdpOne H Γ) x = x := by
  apply Prod.ext
  · dsimp only [sdpMul, sdpOne]
    rw [H.one_mul, ρ.act_one]
  · dsimp only [sdpMul, sdpOne]
    exact Γ.one_mul x.2

private theorem sdpMul_one {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x : SdpCarrier H Γ) :
    sdpMul ρ x (sdpOne H Γ) = x := by
  apply Prod.ext
  · dsimp only [sdpMul, sdpOne]
    rw [aut_map_one, H.mul_one]
  · dsimp only [sdpMul, sdpOne]
    exact Γ.mul_one x.2

private theorem sdpInv_mul {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x : SdpCarrier H Γ) :
    sdpMul ρ (sdpInv ρ x) x = sdpOne H Γ := by
  apply Prod.ext
  · dsimp only [sdpMul, sdpInv, sdpOne]
    rw [← ρ.act_mul_elem, H.inv_mul, aut_map_one]
  · dsimp only [sdpMul, sdpInv, sdpOne]
    exact Γ.inv_mul x.2

private theorem sdpMul_inv {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x : SdpCarrier H Γ) :
    sdpMul ρ x (sdpInv ρ x) = sdpOne H Γ := by
  apply Prod.ext
  · dsimp only [sdpMul, sdpInv, sdpOne]
    rw [← ρ.act_mul_grp, Γ.mul_inv, ρ.act_one, H.mul_inv]
  · dsimp only [sdpMul, sdpInv, sdpOne]
    exact Γ.mul_inv x.2

private theorem sdpConjLeft_eq {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (g : H.Carrier) (x : SdpCarrier H Γ) :
    sdpConjLeft ρ g x = sdpMul ρ (sdpMul ρ (g, Γ.one) x) (sdpInv ρ (g, Γ.one)) := by
  apply Prod.ext
  · dsimp only [sdpConjLeft, sdpMul, sdpInv]
    rw [ρ.act_one, Γ.one_mul, grp_inv_one, ρ.act_one]
  · dsimp only [sdpConjLeft, sdpMul, sdpInv]
    rw [Γ.one_mul, grp_inv_one, Γ.mul_one]

private theorem sdpConjLeft_one {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (x : SdpCarrier H Γ) :
    sdpConjLeft ρ H.one x = x := by
  apply Prod.ext
  · dsimp only [sdpConjLeft]
    rw [H.one_mul, grp_inv_one, aut_map_one, H.mul_one]
  · rfl

private theorem sdpConjLeft_comp {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (g₁ g₂ : H.Carrier) (x : SdpCarrier H Γ) :
    sdpConjLeft ρ g₁ (sdpConjLeft ρ g₂ x) = sdpConjLeft ρ (H.mul g₁ g₂) x := by
  apply Prod.ext
  · dsimp only [sdpConjLeft]
    rw [grp_inv_mul, ρ.act_mul_elem,
        H.mul_assoc (H.mul g₁ g₂) x.1,
        H.mul_assoc g₁ g₂ (H.mul x.1 _),
        ← H.mul_assoc g₁ (H.mul g₂ x.1),
        H.mul_assoc (H.mul g₁ (H.mul g₂ x.1)),
        H.mul_assoc g₁ (H.mul g₂ x.1),
        H.mul_assoc g₂ x.1]
  · rfl

private theorem sdpConjLeft_mul {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (g : H.Carrier) (x y : SdpCarrier H Γ) :
    sdpConjLeft ρ g (sdpMul ρ x y) = sdpMul ρ (sdpConjLeft ρ g x) (sdpConjLeft ρ g y) := by
  apply Prod.ext
  · dsimp only [sdpConjLeft, sdpMul]
    calc H.mul (H.mul g (H.mul x.1 (ρ.act x.2 y.1))) (ρ.act (Γ.mul x.2 y.2) (H.inv g))
      _ = H.mul (H.mul (H.mul g x.1) (ρ.act x.2 y.1)) (ρ.act x.2 (ρ.act y.2 (H.inv g))) := by
          rw [H.mul_assoc g x.1, ρ.act_mul_grp]
      _ = H.mul (H.mul g x.1) (H.mul (ρ.act x.2 y.1) (ρ.act x.2 (ρ.act y.2 (H.inv g)))) := by
          rw [H.mul_assoc]
      _ = H.mul (H.mul g x.1)
            (H.mul (H.mul (ρ.act x.2 (H.inv g)) (ρ.act x.2 g))
              (H.mul (ρ.act x.2 y.1) (ρ.act x.2 (ρ.act y.2 (H.inv g))))) := by
          rw [← ρ.act_mul_elem x.2 (H.inv g) g, H.inv_mul, aut_map_one, H.one_mul]
      _ = H.mul (H.mul (H.mul g x.1) (ρ.act x.2 (H.inv g)))
            (H.mul (ρ.act x.2 g) (H.mul (ρ.act x.2 y.1) (ρ.act x.2 (ρ.act y.2 (H.inv g))))) := by
          rw [H.mul_assoc (ρ.act x.2 (H.inv g)) (ρ.act x.2 g), ← H.mul_assoc (H.mul g x.1)]
      _ = H.mul (H.mul (H.mul g x.1) (ρ.act x.2 (H.inv g)))
            (ρ.act x.2 (H.mul (H.mul g y.1) (ρ.act y.2 (H.inv g)))) := by
          rw [← H.mul_assoc (ρ.act x.2 g) (ρ.act x.2 y.1),
              ← ρ.act_mul_elem x.2 g y.1,
              ← ρ.act_mul_elem x.2 (H.mul g y.1)]
  · rfl

/-! ### 3. Quasi-Split L-Parameter Weyl Action -/

private theorem mhatConj_refl {D : DualLeviData.{u}} {WD : GroupObj.{u}} {π : GrpHom WD D.Gamma}
    (φ : LParam D WD π) : MhatConjugate φ φ :=
  ⟨D.Ghat.one, D.Mhat.one_mem, fun x => (sdpConjLeft_one D.rho (φ.toFun x)).symm⟩

private theorem mhatConj_symm {D : DualLeviData.{u}} {WD : GroupObj.{u}} {π : GrpHom WD D.Gamma}
    {φ ψ : LParam D WD π} (h : MhatConjugate φ ψ) : MhatConjugate ψ φ := by
  rcases h with ⟨m, hm, hfun⟩
  refine ⟨D.Ghat.inv m, D.Mhat.inv_mem hm, fun x => ?_⟩
  rw [hfun x, sdpConjLeft_comp, D.Ghat.inv_mul, sdpConjLeft_one]

private theorem mhatConj_trans {D : DualLeviData.{u}} {WD : GroupObj.{u}} {π : GrpHom WD D.Gamma}
    {φ ψ χ : LParam D WD π} (h₁ : MhatConjugate φ ψ) (h₂ : MhatConjugate ψ χ) :
    MhatConjugate φ χ := by
  rcases h₁ with ⟨m₁, hm₁, hf₁⟩
  rcases h₂ with ⟨m₂, hm₂, hf₂⟩
  refine ⟨D.Ghat.mul m₂ m₁, D.Mhat.mul_mem hm₂ hm₁, fun x => ?_⟩
  rw [hf₂ x, hf₁ x, sdpConjLeft_comp]

private def weylActLParam {D : DualLeviData.{u}} {WD : GroupObj.{u}} {π : GrpHom WD D.Gamma}
    (w : D.Ghat.Carrier) (hw : IsGammaInvWeyl D w) (hM : NormalizesMhat D w)
    (φ : LParam D WD π) : LParam D WD π where
  toFun x := sdpConjLeft D.rho w (φ.toFun x)
  isHom x y := by
    dsimp only
    rw [φ.isHom x y, sdpConjLeft_mul]
  proj_eq x := φ.proj_eq x
  mem_Mhat x := by
    dsimp only [sdpConjLeft]
    have hrewrite :
        D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.rho.act (φ.toFun x).2 (D.Ghat.inv w)) =
        D.Ghat.mul (D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.Ghat.inv w))
          (D.Ghat.mul w (D.rho.act (φ.toFun x).2 (D.Ghat.inv w))) := by
      calc D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.rho.act (φ.toFun x).2 (D.Ghat.inv w))
        _ = D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1)
              (D.Ghat.mul (D.Ghat.mul (D.Ghat.inv w) w) (D.rho.act (φ.toFun x).2 (D.Ghat.inv w))) := by
            rw [D.Ghat.inv_mul, D.Ghat.one_mul]
        _ = D.Ghat.mul (D.Ghat.mul (D.Ghat.mul w (φ.toFun x).1) (D.Ghat.inv w))
              (D.Ghat.mul w (D.rho.act (φ.toFun x).2 (D.Ghat.inv w))) := by
            rw [D.Ghat.mul_assoc (D.Ghat.inv w) w, ← D.Ghat.mul_assoc (D.Ghat.mul w (φ.toFun x).1)]
    rw [hrewrite]
    exact D.Mhat.mul_mem (hM _ (φ.mem_Mhat x)).1 (D.That_sub_Mhat (hw.2 (φ.toFun x).2))

private theorem twistCocycle_isOneCocycle {H Γ : GroupObj.{u}} (ρ : GrpAutAction Γ H)
    (g : H.Carrier) : IsOneCocycle ρ (twistCocycle ρ g) := by
  intro γ₁ γ₂
  dsimp only [twistCocycle]
  calc H.mul g (ρ.act (Γ.mul γ₁ γ₂) (H.inv g))
    _ = H.mul g (ρ.act γ₁ (ρ.act γ₂ (H.inv g))) := by rw [ρ.act_mul_grp]
    _ = H.mul g (H.mul (H.mul (ρ.act γ₁ (H.inv g)) (ρ.act γ₁ g)) (ρ.act γ₁ (ρ.act γ₂ (H.inv g)))) := by
        rw [← ρ.act_mul_elem, H.inv_mul, aut_map_one, H.one_mul]
    _ = H.mul (H.mul g (ρ.act γ₁ (H.inv g)))
          (H.mul (ρ.act γ₁ g) (ρ.act γ₁ (ρ.act γ₂ (H.inv g)))) := by
        rw [H.mul_assoc (ρ.act γ₁ (H.inv g)) (ρ.act γ₁ g), ← H.mul_assoc g]
    _ = H.mul (H.mul g (ρ.act γ₁ (H.inv g))) (ρ.act γ₁ (H.mul g (ρ.act γ₂ (H.inv g)))) := by
        rw [ρ.act_mul_elem]

private theorem weylActLParam_indep_lift {D : DualLeviData.{u}} {WD : GroupObj.{u}}
    {π : GrpHom WD D.Gamma} {w₁ w₂ : D.Ghat.Carrier}
    (hw₁ : IsGammaInvWeyl D w₁) (hw₂ : IsGammaInvWeyl D w₂)
    (hM₁ : NormalizesMhat D w₁) (hM₂ : NormalizesMhat D w₂)
    (hsame : SameWeyl D w₁ w₂) (φ : LParam D WD π) :
    MhatConjugate (weylActLParam w₁ hw₁ hM₁ φ) (weylActLParam w₂ hw₂ hM₂ φ) := by
  refine ⟨D.Ghat.mul w₂ (D.Ghat.inv w₁), D.That_sub_Mhat hsame, fun x => ?_⟩
  dsimp only [weylActLParam]
  rw [sdpConjLeft_comp, D.Ghat.mul_assoc w₂ (D.Ghat.inv w₁) w₁, D.Ghat.inv_mul, D.Ghat.mul_one]

private theorem weylActLParam_respects_conj {D : DualLeviData.{u}} {WD : GroupObj.{u}}
    {π : GrpHom WD D.Gamma} (w : D.Ghat.Carrier) (hw : IsGammaInvWeyl D w)
    (hM : NormalizesMhat D w) {φ₁ φ₂ : LParam D WD π} (hconj : MhatConjugate φ₁ φ₂) :
    MhatConjugate (weylActLParam w hw hM φ₁) (weylActLParam w hw hM φ₂) := by
  rcases hconj with ⟨m, hm, hfun⟩
  refine ⟨D.Ghat.mul (D.Ghat.mul w m) (D.Ghat.inv w), (hM m hm).1, fun x => ?_⟩
  dsimp only [weylActLParam]
  rw [hfun x, sdpConjLeft_comp, sdpConjLeft_comp,
      D.Ghat.mul_assoc (D.Ghat.mul w m) (D.Ghat.inv w) w, D.Ghat.inv_mul, D.Ghat.mul_one]

private theorem weylActLParam_mul {D : DualLeviData.{u}} {WD : GroupObj.{u}}
    {π : GrpHom WD D.Gamma} (w₁ w₂ : D.Ghat.Carrier)
    (hw₁ : IsGammaInvWeyl D w₁) (hw₂ : IsGammaInvWeyl D w₂)
    (hM₁ : NormalizesMhat D w₁) (hM₂ : NormalizesMhat D w₂)
    (hw₁₂ : IsGammaInvWeyl D (D.Ghat.mul w₁ w₂)) (hM₁₂ : NormalizesMhat D (D.Ghat.mul w₁ w₂))
    (φ : LParam D WD π) :
    MhatConjugate (weylActLParam (D.Ghat.mul w₁ w₂) hw₁₂ hM₁₂ φ)
      (weylActLParam w₁ hw₁ hM₁ (weylActLParam w₂ hw₂ hM₂ φ)) := by
  refine ⟨D.Ghat.one, D.Mhat.one_mem, fun x => ?_⟩
  dsimp only [weylActLParam]
  rw [sdpConjLeft_one, sdpConjLeft_comp]

private theorem weylActLParam_fixed_eq_naive {D : DualLeviData.{u}} {WD : GroupObj.{u}}
    {π : GrpHom WD D.Gamma} (w : D.Ghat.Carrier) (hw : IsGammaInvWeyl D w)
    (hM : NormalizesMhat D w) (hfix : ∀ γ, D.rho.act γ w = w)
    (φ : LParam D WD π) (x : WD.Carrier) :
    (weylActLParam w hw hM φ).toFun x = naiveConj w (φ.toFun x) := by
  dsimp only [weylActLParam, sdpConjLeft, naiveConj]
  rw [aut_map_inv, hfix]

/-! ### 4. Obstruction (a): Finite Non-Split Example (`S_3 ⋊ Z/2Z`) -/

/-- The symmetric group `S_3` on 3 elements:
    `e = id`, `a = (1 2)`, `b = (1 3)`, `c = (2 3)`, `r = (1 2 3)`, `r2 = (1 3 2)`. -/
private inductive S3Elem : Type
  | e | a | b | c | r | r2
  deriving DecidableEq

private def s3Mul : S3Elem → S3Elem → S3Elem
  | .e, x => x
  | x, .e => x
  | .a, .a => .e
  | .a, .b => .r
  | .a, .c => .r2
  | .a, .r => .b
  | .a, .r2 => .c
  | .b, .a => .r2
  | .b, .b => .e
  | .b, .c => .r
  | .b, .r => .c
  | .b, .r2 => .a
  | .c, .a => .r
  | .c, .b => .r2
  | .c, .c => .e
  | .c, .r => .a
  | .c, .r2 => .b
  | .r, .a => .c
  | .r, .b => .a
  | .r, .c => .b
  | .r, .r => .r2
  | .r, .r2 => .e
  | .r2, .a => .b
  | .r2, .b => .c
  | .r2, .c => .a
  | .r2, .r => .e
  | .r2, .r2 => .r

private def s3Inv : S3Elem → S3Elem
  | .e => .e
  | .a => .a
  | .b => .b
  | .c => .c
  | .r => .r2
  | .r2 => .r

private abbrev s3Group : GroupObj.{0} where
  Carrier := S3Elem
  one := .e
  mul := s3Mul
  inv := s3Inv
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul x := by cases x <;> rfl
  mul_inv x := by cases x <;> rfl

private abbrev z2Group : GroupObj.{0} where
  Carrier := Bool
  one := false
  mul := xor
  inv x := x
  mul_assoc x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl
  inv_mul x := by cases x <;> rfl
  mul_inv x := by cases x <;> rfl

private def isA3 : S3Elem → Prop
  | .e => True
  | .r => True
  | .r2 => True
  | .a => False
  | .b => False
  | .c => False

private abbrev s3DualData : DualLeviData.{0} where
  Ghat := s3Group
  That :=
    { mem := isA3
      one_mem := trivial
      mul_mem := fun {x y} hx hy => by cases x <;> cases y <;> first | exact trivial | exact False.elim hx | exact False.elim hy
      inv_mem := fun {x} hx => by cases x <;> first | exact trivial | exact False.elim hx }
  Mhat :=
    { mem := fun _ => True
      one_mem := trivial
      mul_mem := fun _ _ => trivial
      inv_mem := fun _ => trivial }
  That_sub_Mhat := fun _ => trivial
  Gamma := z2Group
  rho :=
    { act := fun (γ : Bool) x => if γ then s3Mul (s3Mul .a x) .a else x
      act_one := fun _ => rfl
      act_mul_grp := fun γ₁ γ₂ x => by cases γ₁ <;> cases γ₂ <;> cases x <;> rfl
      act_mul_elem := fun γ x y => by cases γ <;> cases x <;> cases y <;> rfl }
  rho_pres_That := fun γ {t} ht => by cases γ <;> cases t <;> first | exact trivial | exact False.elim ht
  rho_pres_Mhat := fun _ {_} _ => trivial

private theorem obstruction_a :
    ∃ (D : DualLeviData.{0}) (WD : GroupObj.{0}) (π : GrpHom WD D.Gamma)
      (w : D.Ghat.Carrier) (_ : IsGammaInvWeyl D w) (_ : NormalizesMhat D w)
      (φ : LParam D WD π),
      IsSdpHom D (fun x => sdpConjLeft D.rho w (φ.toFun x)) ∧
      ¬ IsSdpHom D (fun x => naiveConj w (φ.toFun x)) := by
  let π : GrpHom z2Group s3DualData.Gamma :=
    { toFun := fun x => x, map_mul := fun _ _ => rfl }
  have hw : IsGammaInvWeyl s3DualData .b := by
    refine ⟨fun t ht => ?_, fun γ => ?_⟩
    · cases t <;> first | exact ⟨trivial, trivial⟩ | cases ht
    · cases γ <;> trivial
  have hM : NormalizesMhat s3DualData .b := fun _ _ => ⟨trivial, trivial⟩
  let φ : LParam s3DualData z2Group π :=
    { toFun := fun x => (if x then .a else .e, x)
      isHom := fun x y => by cases x <;> cases y <;> rfl
      proj_eq := fun _ => rfl
      mem_Mhat := fun _ => trivial }
  refine ⟨s3DualData, z2Group, π, S3Elem.b, hw, hM, φ, ?_, ?_⟩
  · exact (weylActLParam S3Elem.b hw hM φ).isHom
  · intro hnaive
    have h := hnaive true true
    have h1 := congrArg Prod.fst h
    dsimp only [naiveConj, sdpMul, φ, s3DualData, s3Group, z2Group] at h1
    cases h1

/-! ### 5. Obstruction (b): Non-`Γ`-Invariant Weyl Element (`(Z/2Z)³ ⋊ Z/2Z`) -/

private abbrev z2CubeGroup : GroupObj.{0} where
  Carrier := Bool × Bool × Bool
  one := (false, false, false)
  mul x y := (xor x.1 y.1, xor x.2.1 y.2.1, xor x.2.2 y.2.2)
  inv x := x
  mul_assoc x y z := by
    cases x with | mk x1 x2 => cases x2 with | mk x2 x3 =>
    cases y with | mk y1 y2 => cases y2 with | mk y2 y3 =>
    cases z with | mk z1 z2 => cases z2 with | mk z2 z3 =>
    cases x1 <;> cases x2 <;> cases x3 <;> cases y1 <;> cases y2 <;> cases y3 <;>
      cases z1 <;> cases z2 <;> cases z3 <;> rfl
  one_mul x := by
    cases x with | mk x1 x2 => cases x2 with | mk x2 x3 =>
    cases x1 <;> cases x2 <;> cases x3 <;> rfl
  mul_one x := by
    cases x with | mk x1 x2 => cases x2 with | mk x2 x3 =>
    cases x1 <;> cases x2 <;> cases x3 <;> rfl
  inv_mul x := by
    cases x with | mk x1 x2 => cases x2 with | mk x2 x3 =>
    cases x1 <;> cases x2 <;> cases x3 <;> rfl
  mul_inv x := by
    cases x with | mk x1 x2 => cases x2 with | mk x2 x3 =>
    cases x1 <;> cases x2 <;> cases x3 <;> rfl

private abbrev z2CubeDualData : DualLeviData.{0} where
  Ghat := z2CubeGroup
  That :=
    { mem := fun x => x = (false, false, false)
      one_mem := rfl
      mul_mem := fun {x y} hx hy => by subst hx; subst hy; rfl
      inv_mem := fun {x} hx => by subst hx; rfl }
  Mhat :=
    { mem := fun x => x.2.1 = false ∧ x.2.2 = false
      one_mem := ⟨rfl, rfl⟩
      mul_mem := fun {x y} hx hy => by
        dsimp only [z2CubeGroup]
        rw [hx.1, hy.1, hx.2, hy.2]; exact ⟨rfl, rfl⟩
      inv_mem := fun {x} hx => hx }
  That_sub_Mhat := fun {t} ht => by subst ht; exact ⟨rfl, rfl⟩
  Gamma := z2Group
  rho :=
    { act := fun (γ : Bool) x => if γ then (x.1, x.2.2, x.2.1) else x
      act_one := fun _ => rfl
      act_mul_grp := fun γ₁ γ₂ x => by
        cases γ₁ <;> cases γ₂ <;> cases x with | mk x1 x2 => cases x2 <;> rfl
      act_mul_elem := fun γ x y => by
        cases γ <;> rfl }
  rho_pres_That := fun γ {t} ht => by subst ht; cases γ <;> rfl
  rho_pres_Mhat := fun γ {m} hm => by
    cases γ
    · exact hm
    · exact ⟨hm.2, hm.1⟩

private theorem obstruction_b :
    ∃ (D : DualLeviData.{0}) (w : D.Ghat.Carrier),
      InNormT D w ∧ NormalizesMhat D w ∧ ¬ IsGammaInvWeyl D w ∧
      ∃ (m : D.Ghat.Carrier) (γ : D.Gamma.Carrier),
        D.Mhat.mem m ∧ ¬ D.Mhat.mem (sdpConjLeft D.rho w (m, γ)).1 := by
  let w : z2CubeDualData.Ghat.Carrier := (false, true, false)
  refine ⟨z2CubeDualData, w, ?_, ?_, ?_, (false, false, false), true, ⟨rfl, rfl⟩, ?_⟩
  · intro t ht
    change t = (false, false, false) at ht
    subst ht
    exact ⟨rfl, rfl⟩
  · intro m hm
    cases m with | mk m1 m2 => cases m2 with | mk m2 m3 =>
    change m2 = false ∧ m3 = false at hm
    rcases hm with ⟨hm2, hm3⟩
    subst hm2; subst hm3
    cases m1 <;> exact ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  · intro hinv
    have h := hinv.2 (true : z2CubeDualData.Gamma.Carrier)
    change (false, true, true) = (false, false, false) at h
    cases h
  · intro hmem
    change true = false ∧ true = false at hmem
    exact Bool.noConfusion hmem.1

/-! ### 6. Representation-Side Weyl Action and Ramification Criterion -/

private def twistRep_indep_mod_M (L : LeviNormalizerData.{u})
    (n₁ n₂ : L.GF.Carrier) (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
    (hm : L.MF.mem (L.GF.mul n₂ (L.GF.inv n₁)))
    (σ : RepObj (leviGroup L)) :
    RepIso (twistRep L n₁ hn₁ σ) (twistRep L n₂ hn₂ σ) :=
  let m₀ : L.GF.Carrier := L.GF.mul n₂ (L.GF.inv n₁)
  let cInv : (leviGroup L).Carrier :=
    ⟨L.GF.mul (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀)) n₁,
     (L.NF_norm_MF hn₁ (L.MF.inv_mem hm)).1⟩
  let cFwd : (leviGroup L).Carrier :=
    ⟨L.GF.mul (L.GF.mul (L.GF.inv n₁) m₀) n₁,
     (L.NF_norm_MF hn₁ hm).1⟩
  { toFun := fun v => σ.act cInv v
    invFun := fun v => σ.act cFwd v
    left_inv := fun v => by
      have h1 : L.GF.mul cFwd.1 cInv.1 = L.GF.one := by
        dsimp only [cFwd, cInv]
        calc L.GF.mul (L.GF.mul (L.GF.mul (L.GF.inv n₁) m₀) n₁)
              (L.GF.mul (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀)) n₁)
          _ = L.GF.mul (L.GF.mul (L.GF.inv n₁) m₀)
                (L.GF.mul n₁ (L.GF.mul (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀)) n₁)) := by
              rw [L.GF.mul_assoc]
          _ = L.GF.mul (L.GF.mul (L.GF.inv n₁) m₀)
                (L.GF.mul (L.GF.mul (L.GF.mul n₁ (L.GF.inv n₁)) (L.GF.inv m₀)) n₁) := by
              rw [← L.GF.mul_assoc n₁ (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀)) n₁,
                  ← L.GF.mul_assoc n₁ (L.GF.inv n₁) (L.GF.inv m₀)]
          _ = L.GF.mul (L.GF.mul (L.GF.inv n₁) m₀) (L.GF.mul (L.GF.inv m₀) n₁) := by
              rw [L.GF.mul_inv, L.GF.one_mul]
          _ = L.GF.mul (L.GF.inv n₁) (L.GF.mul (L.GF.mul m₀ (L.GF.inv m₀)) n₁) := by
              rw [L.GF.mul_assoc (L.GF.inv n₁) m₀, ← L.GF.mul_assoc m₀ (L.GF.inv m₀) n₁]
          _ = L.GF.one := by rw [L.GF.mul_inv, L.GF.one_mul, L.GF.inv_mul]
      have hsub : (leviGroup L).mul cFwd cInv = (leviGroup L).one := Subtype.ext h1
      exact (σ.act_mul cFwd cInv v).symm.trans ((congrArg (fun g => σ.act g v) hsub).trans (σ.act_one v))
    right_inv := fun v => by
      have h1 : L.GF.mul cInv.1 cFwd.1 = L.GF.one := by
        dsimp only [cFwd, cInv]
        calc L.GF.mul (L.GF.mul (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀)) n₁)
              (L.GF.mul (L.GF.mul (L.GF.inv n₁) m₀) n₁)
          _ = L.GF.mul (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀))
                (L.GF.mul n₁ (L.GF.mul (L.GF.mul (L.GF.inv n₁) m₀) n₁)) := by
              rw [L.GF.mul_assoc]
          _ = L.GF.mul (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀))
                (L.GF.mul (L.GF.mul (L.GF.mul n₁ (L.GF.inv n₁)) m₀) n₁) := by
              rw [← L.GF.mul_assoc n₁ (L.GF.mul (L.GF.inv n₁) m₀) n₁,
                  ← L.GF.mul_assoc n₁ (L.GF.inv n₁) m₀]
          _ = L.GF.mul (L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀)) (L.GF.mul m₀ n₁) := by
              rw [L.GF.mul_inv, L.GF.one_mul]
          _ = L.GF.mul (L.GF.inv n₁) (L.GF.mul (L.GF.mul (L.GF.inv m₀) m₀) n₁) := by
              rw [L.GF.mul_assoc (L.GF.inv n₁) (L.GF.inv m₀), ← L.GF.mul_assoc (L.GF.inv m₀) m₀ n₁]
          _ = L.GF.one := by rw [L.GF.inv_mul, L.GF.one_mul, L.GF.inv_mul]
      have hsub : (leviGroup L).mul cInv cFwd = (leviGroup L).one := Subtype.ext h1
      exact (σ.act_mul cInv cFwd v).symm.trans ((congrArg (fun g => σ.act g v) hsub).trans (σ.act_one v))
    equivar := fun m v => by
      have hm0 : L.GF.mul m₀ n₁ = n₂ := by
        dsimp only [m₀]
        rw [L.GF.mul_assoc, L.GF.inv_mul, L.GF.mul_one]
      have hm0inv : L.GF.mul (L.GF.inv n₁) (L.GF.inv m₀) = L.GF.inv n₂ := by
        rw [← grp_inv_mul, hm0]
      let e1 : (leviGroup L).Carrier :=
        ⟨L.GF.mul (L.GF.mul (L.GF.inv n₁) m.1) n₁, (L.NF_norm_MF hn₁ m.2).1⟩
      let e2 : (leviGroup L).Carrier :=
        ⟨L.GF.mul (L.GF.mul (L.GF.inv n₂) m.1) n₂, (L.NF_norm_MF hn₂ m.2).1⟩
      have h1 : L.GF.mul cInv.1 e1.1 = L.GF.mul e2.1 cInv.1 := by
        dsimp only [cInv, e1, e2]
        rw [hm0inv]
        calc L.GF.mul (L.GF.mul (L.GF.inv n₂) n₁) (L.GF.mul (L.GF.mul (L.GF.inv n₁) m.1) n₁)
          _ = L.GF.mul (L.GF.inv n₂)
                (L.GF.mul n₁ (L.GF.mul (L.GF.mul (L.GF.inv n₁) m.1) n₁)) := by
              rw [L.GF.mul_assoc]
          _ = L.GF.mul (L.GF.inv n₂)
                (L.GF.mul (L.GF.mul (L.GF.mul n₁ (L.GF.inv n₁)) m.1) n₁) := by
              rw [← L.GF.mul_assoc n₁ (L.GF.mul (L.GF.inv n₁) m.1) n₁,
                  ← L.GF.mul_assoc n₁ (L.GF.inv n₁) m.1]
          _ = L.GF.mul (L.GF.inv n₂) (L.GF.mul m.1 n₁) := by
              rw [L.GF.mul_inv, L.GF.one_mul]
          _ = L.GF.mul (L.GF.mul (L.GF.inv n₂) m.1) (L.GF.mul (L.GF.mul n₂ (L.GF.inv n₂)) n₁) := by
              rw [L.GF.mul_inv, L.GF.one_mul, L.GF.mul_assoc]
          _ = L.GF.mul (L.GF.mul (L.GF.mul (L.GF.inv n₂) m.1) n₂) (L.GF.mul (L.GF.inv n₂) n₁) := by
              rw [L.GF.mul_assoc n₂ (L.GF.inv n₂) n₁, ← L.GF.mul_assoc (L.GF.mul (L.GF.inv n₂) m.1) n₂]
      have hsub : (leviGroup L).mul cInv e1 = (leviGroup L).mul e2 cInv := Subtype.ext h1
      exact (σ.act_mul cInv e1 v).symm.trans
        ((congrArg (fun g => σ.act g v) hsub).trans (σ.act_mul e2 cInv v)) }

private def twistRep_trivial_on_M (L : LeviNormalizerData.{u})
    (n : L.GF.Carrier) (hn : L.NF.mem n) (hm : L.MF.mem n)
    (σ : RepObj (leviGroup L)) :
    RepIso (twistRep L n hn σ) σ :=
  let elN : (leviGroup L).Carrier := ⟨n, hm⟩
  let elNInv : (leviGroup L).Carrier := ⟨L.GF.inv n, L.MF.inv_mem hm⟩
  { toFun := fun v => σ.act elN v
    invFun := fun v => σ.act elNInv v
    left_inv := fun v => by
      have hsub : (leviGroup L).mul elNInv elN = (leviGroup L).one :=
        Subtype.ext (L.GF.inv_mul n)
      exact (σ.act_mul elNInv elN v).symm.trans ((congrArg (fun g => σ.act g v) hsub).trans (σ.act_one v))
    right_inv := fun v => by
      have hsub : (leviGroup L).mul elN elNInv = (leviGroup L).one :=
        Subtype.ext (L.GF.mul_inv n)
      exact (σ.act_mul elN elNInv v).symm.trans ((congrArg (fun g => σ.act g v) hsub).trans (σ.act_one v))
    equivar := fun m v => by
      let elConj : (leviGroup L).Carrier :=
        ⟨L.GF.mul (L.GF.mul (L.GF.inv n) m.1) n, (L.NF_norm_MF hn m.2).1⟩
      have h1 : L.GF.mul n (L.GF.mul (L.GF.mul (L.GF.inv n) m.1) n) = L.GF.mul m.1 n := by
        rw [← L.GF.mul_assoc n (L.GF.mul (L.GF.inv n) m.1) n, ← L.GF.mul_assoc n (L.GF.inv n) m.1,
            L.GF.mul_inv, L.GF.one_mul]
      have hsub : (leviGroup L).mul elN elConj = (leviGroup L).mul m elN :=
        Subtype.ext h1
      exact (σ.act_mul elN elConj v).symm.trans
        ((congrArg (fun g => σ.act g v) hsub).trans (σ.act_mul m elN v)) }

private def twistRep_mul (L : LeviNormalizerData.{u})
    (n₁ n₂ : L.GF.Carrier) (hn₁ : L.NF.mem n₁) (hn₂ : L.NF.mem n₂)
    (hn₁₂ : L.NF.mem (L.GF.mul n₁ n₂)) (σ : RepObj (leviGroup L)) :
    RepIso (twistRep L (L.GF.mul n₁ n₂) hn₁₂ σ)
      (twistRep L n₁ hn₁ (twistRep L n₂ hn₂ σ)) where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  equivar m v := by
    dsimp only [twistRep]
    have h1 :
        L.GF.mul (L.GF.mul (L.GF.inv (L.GF.mul n₁ n₂)) m.1) (L.GF.mul n₁ n₂) =
        L.GF.mul (L.GF.mul (L.GF.inv n₂) (L.GF.mul (L.GF.mul (L.GF.inv n₁) m.1) n₁)) n₂ := by
      rw [grp_inv_mul, L.GF.mul_assoc (L.GF.inv n₂) (L.GF.inv n₁) m.1,
          ← L.GF.mul_assoc (L.GF.mul (L.GF.inv n₂) (L.GF.mul (L.GF.inv n₁) m.1)) n₁ n₂,
          L.GF.mul_assoc (L.GF.inv n₂) (L.GF.mul (L.GF.inv n₁) m.1) n₁]
    have hsub :
        (⟨L.GF.mul (L.GF.mul (L.GF.inv (L.GF.mul n₁ n₂)) m.1) (L.GF.mul n₁ n₂),
          (L.NF_norm_MF hn₁₂ m.2).1⟩ : (leviGroup L).Carrier) =
        ⟨L.GF.mul (L.GF.mul (L.GF.inv n₂) (L.GF.mul (L.GF.mul (L.GF.inv n₁) m.1) n₁)) n₂,
          (L.NF_norm_MF hn₂ (L.NF_norm_MF hn₁ m.2).1).1⟩ :=
      Subtype.ext h1
    rw [hsub]

end OMA.P_mo_453475

open OMA.S_mo_453475 OMA.P_mo_453475 in
theorem OMA.solution : type_of% @OMA.S_mo_453475.main :=
  ⟨fun _ _ ρ =>
    ⟨sdpMul_assoc ρ, sdpOne_mul ρ, sdpMul_one ρ, sdpInv_mul ρ, sdpMul_inv ρ, sdpConjLeft_eq ρ⟩,
   fun D _ _ =>
    ⟨mhatConj_refl, fun _ _ => mhatConj_symm, fun _ _ _ => mhatConj_trans,
     ⟨weylActLParam,
      fun _ _ _ _ _ => rfl,
      fun w hw => ⟨hw.2, twistCocycle_isOneCocycle D.rho w⟩,
      fun _ _ hw₁ hw₂ hM₁ hM₂ hsame φ => weylActLParam_indep_lift hw₁ hw₂ hM₁ hM₂ hsame φ,
      fun w hw hM _ _ hconj => weylActLParam_respects_conj w hw hM hconj,
      fun w₁ w₂ hw₁ hw₂ hM₁ hM₂ hw₁₂ hM₁₂ φ =>
        weylActLParam_mul w₁ w₂ hw₁ hw₂ hM₁ hM₂ hw₁₂ hM₁₂ φ,
      fun w _ _ hwM _ => ⟨w, hwM, fun _ => rfl⟩,
      fun w hw hM hfix φ x => weylActLParam_fixed_eq_naive w hw hM hfix φ x⟩⟩,
   obstruction_a,
   obstruction_b,
   fun L =>
    ⟨fun n₁ n₂ hn₁ hn₂ hm σ => ⟨twistRep_indep_mod_M L n₁ n₂ hn₁ hn₂ hm σ⟩,
     fun n hn hm σ => ⟨twistRep_trivial_on_M L n hn hm σ⟩,
     fun n₁ n₂ hn₁ hn₂ hn₁₂ σ => ⟨twistRep_mul L n₁ n₂ hn₁ hn₂ hn₁₂ σ⟩,
     fun D _ _ _ w₁ w₂ n₁ n₂ hn₁ hn₂ σ _ _ hLLC hsame hmN hψ₁ hψ₂ hEq1 =>
       let h12 := hLLC _ _ ⟨twistRep_indep_mod_M L n₁ n₂ hn₁ hn₂ hmN σ⟩
       let hψ12 : MhatConjugate _ _ :=
         ⟨D.Ghat.mul w₂ (D.Ghat.inv w₁), D.That_sub_Mhat hsame, fun x => by
           rw [hψ₂ x, hψ₁ x, sdpConjLeft_comp, D.Ghat.mul_assoc w₂ (D.Ghat.inv w₁) w₁,
               D.Ghat.inv_mul, D.Ghat.mul_one]⟩
       let hEq2 := mhatConj_trans (mhatConj_symm h12) (mhatConj_trans hEq1 hψ12)
       ⟨hEq2,
        fun hRam => mhatConj_trans (mhatConj_symm (hLLC _ _ hRam)) hEq2,
        fun hRefl hFix => hRefl _ _ (mhatConj_trans hEq2 (mhatConj_symm hFix))⟩⟩⟩
