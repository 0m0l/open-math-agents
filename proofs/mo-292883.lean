import OMAStatements.S_mo_292883

namespace OMA.P_mo_292883
open OMA.S_mo_292883

/-!
# Proof of mo-292883 (Godbillon's proof of strong excision in de Rham cohomology with compact support)

Constructive proof with zero `Classical.choice` (`[propext, Quot.sound]` only).
-/

section AbGroupHelpers

private lemma ab_add_zero (A : AbGroup) (a : A.carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_neg_cancel (A : AbGroup) (a : A.carrier) : A.add a (A.neg a) = A.zero := by
  rw [A.add_comm, A.neg_add_cancel]

private lemma ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.neg_add_cancel A.zero
  rw [ab_add_zero] at h
  exact h

private lemma ab_sub_zero (A : AbGroup) (a : A.carrier) : A.sub a A.zero = a := by
  unfold AbGroup.sub
  rw [ab_neg_zero, ab_add_zero]

private lemma ab_sub_self (A : AbGroup) (a : A.carrier) : A.sub a a = A.zero := by
  unfold AbGroup.sub
  exact ab_add_neg_cancel A a

private lemma ab_neg_neg (A : AbGroup) (a : A.carrier) : A.neg (A.neg a) = a := by
  have h : A.add (A.add (A.neg (A.neg a)) (A.neg a)) a = A.add A.zero a :=
    congrArg (fun z => A.add z a) (A.neg_add_cancel (A.neg a))
  rw [A.add_assoc, A.neg_add_cancel, ab_add_zero, A.zero_add] at h
  exact h

private lemma ab_neg_add (A : AbGroup) (a b : A.carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add (A.neg a) (A.neg b)) (A.add a b) = A.zero := by
    rw [A.add_assoc, ← A.add_assoc (A.neg b) a b, A.add_comm (A.neg b) a,
      A.add_assoc a (A.neg b) b, A.neg_add_cancel, ab_add_zero, A.neg_add_cancel]
  have h2 : A.add (A.add (A.add (A.neg a) (A.neg b)) (A.add a b)) (A.neg (A.add a b)) =
      A.add A.zero (A.neg (A.add a b)) :=
    congrArg (fun z => A.add z (A.neg (A.add a b))) h1
  rw [A.add_assoc, ab_add_neg_cancel, ab_add_zero, A.zero_add] at h2
  exact h2.symm

private lemma ab_neg_sub (A : AbGroup) (a b : A.carrier) :
    A.neg (A.sub a b) = A.sub b a := by
  unfold AbGroup.sub
  rw [ab_neg_add, ab_neg_neg, A.add_comm]

private lemma ab_sub_add_sub (A : AbGroup) (a b c : A.carrier) :
    A.add (A.sub a b) (A.sub b c) = A.sub a c := by
  unfold AbGroup.sub
  rw [A.add_assoc, ← A.add_assoc (A.neg b) b (A.neg c), A.neg_add_cancel, A.zero_add]

private lemma ab_sub_sub_eq_neg (A : AbGroup) (a b : A.carrier) :
    A.sub (A.sub a b) a = A.neg b := by
  unfold AbGroup.sub
  rw [A.add_comm a (A.neg b), A.add_assoc, ab_add_neg_cancel, ab_add_zero]

private lemma hom_map_sub {A B : AbGroup} (f : AbHom A B) (x y : A.carrier) :
    f.toFun (A.sub x y) = B.sub (f.toFun x) (f.toFun y) := by
  unfold AbGroup.sub
  rw [f.map_add, f.map_neg]

end AbGroupHelpers

section RelCohomologyEquiv

private lemma relCohomologous_refl {M N : CochainComplex} {ρ : CochainMap M N} {k : Nat}
    (x : RelCocycle M N ρ k) : RelCohomologous M N ρ k x x := by
  unfold RelCohomologous
  rw [ab_sub_self]
  cases k with
  | zero => rfl
  | succ k => exact ⟨(M.obj k).zero, (ρ.f k).map_zero, (M.d k).map_zero⟩

private lemma relCohomologous_symm {M N : CochainComplex} {ρ : CochainMap M N} {k : Nat}
    {x y : RelCocycle M N ρ k} (h : RelCohomologous M N ρ k x y) :
    RelCohomologous M N ρ k y x := by
  unfold RelCohomologous at h ⊢
  rw [← ab_neg_sub]
  cases k with
  | zero =>
    change (M.obj 0).neg ((M.obj 0).sub x.val y.val) = (M.obj 0).zero
    rw [h, ab_neg_zero]
  | succ k =>
    rcases h with ⟨z, hρz, hdz⟩
    refine ⟨(M.obj k).neg z, ?_, ?_⟩
    · rw [(ρ.f k).map_neg, hρz, ab_neg_zero]
    · rw [(M.d k).map_neg, hdz]

private lemma relCohomologous_trans {M N : CochainComplex} {ρ : CochainMap M N} {k : Nat}
    {x y z : RelCocycle M N ρ k}
    (hxy : RelCohomologous M N ρ k x y) (hyz : RelCohomologous M N ρ k y z) :
    RelCohomologous M N ρ k x z := by
  unfold RelCohomologous at hxy hyz ⊢
  rw [← ab_sub_add_sub (M.obj k) x.val y.val z.val]
  cases k with
  | zero =>
    change (M.obj 0).add ((M.obj 0).sub x.val y.val) ((M.obj 0).sub y.val z.val) = (M.obj 0).zero
    rw [hxy, hyz, (M.obj 0).zero_add]
  | succ k =>
    rcases hxy with ⟨u, hρu, hdu⟩
    rcases hyz with ⟨v, hρv, hdv⟩
    refine ⟨(M.obj k).add u v, ?_, ?_⟩
    · rw [(ρ.f k).map_add, hρu, hρv, (N.obj k).zero_add]
    · rw [(M.d k).map_add, hdu, hdv]

private theorem relCohomology_exact {M N : CochainComplex} {ρ : CochainMap M N} {k : Nat}
    {x y : RelCocycle M N ρ k}
    (h : Quot.mk (RelCohomologous M N ρ k) x = Quot.mk (RelCohomologous M N ρ k) y) :
    RelCohomologous M N ρ k x y := by
  let P : RelCohomology M N ρ k → Prop :=
    Quot.lift (fun z => RelCohomologous M N ρ k x z)
      (fun a b hab => propext
        ⟨fun hxa => relCohomologous_trans hxa hab,
         fun hxb => relCohomologous_trans hxb (relCohomologous_symm hab)⟩)
  have hp : P (Quot.mk (RelCohomologous M N ρ k) x) =
      P (Quot.mk (RelCohomologous M N ρ k) y) := congrArg P h
  exact hp.mp (relCohomologous_refl x)

end RelCohomologyEquiv

section Part1_RelativePrimitive

theorem relative_primitive_strong
    (T N : CochainComplex) (kMap : CochainMap T N) (rMap : CochainMap N T)
    (H : RetractHomotopy T N kMap rMap) (hStrong : IsStrongHomotopy H) :
    (∀ ω : RelCocycle T N kMap 0, ω.val = (T.obj 0).zero) ∧
    (∀ (k : Nat) (ω : RelCocycle T N kMap (k + 1)),
      (T.d k).toFun ((H.L k).toFun ω.val) = ω.val ∧
      (kMap.f k).toFun ((H.L k).toFun ω.val) = (N.obj k).zero) := by
  constructor
  · intro ω
    have h0 := H.homotopy_zero ω.val
    rw [ω.property.2, (rMap.f 0).map_zero, ab_sub_zero, ω.property.1, (H.L 0).map_zero] at h0
    exact h0
  · intro k ω
    constructor
    · have hk := H.homotopy_succ k ω.val
      rw [ω.property.2, (rMap.f (k + 1)).map_zero, ab_sub_zero, ω.property.1,
        (H.L (k + 1)).map_zero, ab_add_zero] at hk
      exact hk.symm
    · exact hStrong k ω.val ω.property.2

end Part1_RelativePrimitive

section Part2_StrongExcision

private theorem strong_excision_injective (S : ExcisionSystem) (k : Nat) :
    Function.Injective (inducedExcisionMap S k) := by
  intro u v
  induction u using Quot.ind with
  | _ η₁ =>
    induction v using Quot.ind with
    | _ η₂ =>
      intro h
      have hrel : RelCohomologous S.M S.N S.ρ k
          (inducedCocycleMap S k η₁) (inducedCocycleMap S k η₂) :=
        relCohomology_exact h
      let η : Cocycle S.U k :=
        ⟨(S.U.obj k).sub η₁.val η₂.val, by
          rw [hom_map_sub, η₁.property, η₂.property, ab_sub_self]⟩
      cases k with
      | zero =>
        apply Quot.sound
        change (S.U.obj 0).sub η₁.val η₂.val = (S.U.obj 0).zero
        apply S.iMap_inj 0
        rw [hom_map_sub, (S.iMap.f 0).map_zero]
        exact hrel
      | succ k =>
        rcases hrel with ⟨γ, hργ, hdγ⟩
        have hdγ' : (S.M.d k).toFun γ = (S.iMap.f (k + 1)).toFun η.val := by
          change (S.M.d k).toFun γ =
            (S.iMap.f (k + 1)).toFun ((S.U.obj (k + 1)).sub η₁.val η₂.val)
          rw [hom_map_sub]
          exact hdγ
        rcases S.shrinkingTubular (k + 1) η with ⟨T, hTη⟩
        let ω : RelCocycle T.T S.N T.kMap k :=
          ⟨(T.lMap.f k).toFun γ,
            ⟨by rw [← T.lMap.comm_d, hdγ', hTη],
             by rw [T.factor_ρ, hργ]⟩⟩
        have hPrim := relative_primitive_strong T.T S.N T.kMap T.rMap T.H T.strong
        cases k with
        | zero =>
          have hlγ : (T.lMap.f 0).toFun γ = (T.T.obj 0).zero := hPrim.1 ω
          rcases T.lift_zero_on_T 0 γ hlγ with ⟨ξ, hξ⟩
          apply Quot.sound
          refine ⟨ξ, ?_⟩
          apply S.iMap_inj 1
          rw [S.iMap.comm_d, hξ]
          exact hdγ'
        | succ m =>
          have hδ := (hPrim.2 m ω).1
          rcases T.lMap_surj m ((T.H.L m).toFun ω.val) with ⟨γ₀, hγ₀⟩
          let γ' := (S.M.obj (m + 1)).sub γ ((S.M.d m).toFun γ₀)
          have hlγ' : (T.lMap.f (m + 1)).toFun γ' = (T.T.obj (m + 1)).zero := by
            change (T.lMap.f (m + 1)).toFun ((S.M.obj (m + 1)).sub γ ((S.M.d m).toFun γ₀)) =
              (T.T.obj (m + 1)).zero
            rw [hom_map_sub, T.lMap.comm_d, hγ₀, hδ, ab_sub_self]
          rcases T.lift_zero_on_T (m + 1) γ' hlγ' with ⟨ξ, hξ⟩
          apply Quot.sound
          refine ⟨ξ, ?_⟩
          apply S.iMap_inj (m + 2)
          rw [S.iMap.comm_d, hξ]
          change (S.M.d (m + 1)).toFun ((S.M.obj (m + 1)).sub γ ((S.M.d m).toFun γ₀)) =
            (S.iMap.f (m + 2)).toFun η.val
          rw [hom_map_sub, S.M.d_comp_d, ab_sub_zero]
          exact hdγ'

private theorem strong_excision_surjective (S : ExcisionSystem) (k : Nat) :
    Function.Surjective (inducedExcisionMap S k) := by
  intro c
  induction c using Quot.ind with
  | _ α =>
    let T := S.baseTubular
    let ω : RelCocycle T.T S.N T.kMap k :=
      ⟨(T.lMap.f k).toFun α.val,
        ⟨by rw [← T.lMap.comm_d, α.property.1, (T.lMap.f (k + 1)).map_zero],
         by rw [T.factor_ρ, α.property.2]⟩⟩
    have hPrim := relative_primitive_strong T.T S.N T.kMap T.rMap T.H T.strong
    cases k with
    | zero =>
      have hlα : (T.lMap.f 0).toFun α.val = (T.T.obj 0).zero := hPrim.1 ω
      rcases T.lift_zero_on_T 0 α.val hlα with ⟨η0, hη0⟩
      let η : Cocycle S.U 0 :=
        ⟨η0, by
          apply S.iMap_inj 1
          rw [S.iMap.comm_d, hη0, α.property.1, (S.iMap.f 1).map_zero]⟩
      refine ⟨Quot.mk (Cohomologous S.U 0) η, ?_⟩
      apply Quot.sound
      change (S.M.obj 0).sub ((S.iMap.f 0).toFun η0) α.val = (S.M.obj 0).zero
      rw [hη0, ab_sub_self]
    | succ k =>
      have hβ := hPrim.2 k ω
      let β := (T.H.L k).toFun ω.val
      rcases T.lMap_surj k β with ⟨γ, hγ⟩
      have hργ : (S.ρ.f k).toFun γ = (S.N.obj k).zero := by
        rw [← T.factor_ρ, hγ]
        exact hβ.2
      let α' := (S.M.obj (k + 1)).sub α.val ((S.M.d k).toFun γ)
      have hlα' : (T.lMap.f (k + 1)).toFun α' = (T.T.obj (k + 1)).zero := by
        change (T.lMap.f (k + 1)).toFun ((S.M.obj (k + 1)).sub α.val ((S.M.d k).toFun γ)) =
          (T.T.obj (k + 1)).zero
        rw [hom_map_sub, T.lMap.comm_d, hγ, hβ.1, ab_sub_self]
      rcases T.lift_zero_on_T (k + 1) α' hlα' with ⟨η0, hη0⟩
      let η : Cocycle S.U (k + 1) :=
        ⟨η0, by
          apply S.iMap_inj (k + 2)
          rw [S.iMap.comm_d, hη0]
          change (S.M.d (k + 1)).toFun ((S.M.obj (k + 1)).sub α.val ((S.M.d k).toFun γ)) =
            (S.iMap.f (k + 2)).toFun (S.U.obj (k + 2)).zero
          rw [hom_map_sub, α.property.1, S.M.d_comp_d, ab_sub_self, (S.iMap.f (k + 2)).map_zero]⟩
      refine ⟨Quot.mk (Cohomologous S.U (k + 1)) η, ?_⟩
      apply Quot.sound
      refine ⟨(S.M.obj k).neg γ, ?_, ?_⟩
      · rw [(S.ρ.f k).map_neg, hργ, ab_neg_zero]
      · change (S.M.d k).toFun ((S.M.obj k).neg γ) =
          (S.M.obj (k + 1)).sub ((S.iMap.f (k + 1)).toFun η0) α.val
        rw [(S.M.d k).map_neg, hη0]
        exact (ab_sub_sub_eq_neg (S.M.obj (k + 1)) α.val ((S.M.d k).toFun γ)).symm

theorem strong_excision_bijective (S : ExcisionSystem) (k : Nat) :
    Function.Bijective (inducedExcisionMap S k) :=
  ⟨strong_excision_injective S k, strong_excision_surjective S k⟩

end Part2_StrongExcision

section BasicAbGroups

private def unitAb : AbGroup where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_comm := fun _ _ => rfl
  neg_add_cancel := fun _ => rfl

private def zAb : AbGroup where
  carrier := Int
  zero := 0
  add := fun a b => a + b
  neg := fun a => -a
  add_assoc := Int.add_assoc
  zero_add := Int.zero_add
  add_comm := Int.add_comm
  neg_add_cancel := Int.add_left_neg

private def z2Ab : AbGroup where
  carrier := Int × Int
  zero := (0, 0)
  add := fun p q => (p.1 + q.1, p.2 + q.2)
  neg := fun p => (-p.1, -p.2)
  add_assoc := fun p q r => Prod.ext (Int.add_assoc p.1 q.1 r.1) (Int.add_assoc p.2 q.2 r.2)
  zero_add := fun p => Prod.ext (Int.zero_add p.1) (Int.zero_add p.2)
  add_comm := fun p q => Prod.ext (Int.add_comm p.1 q.1) (Int.add_comm p.2 q.2)
  neg_add_cancel := fun p => Prod.ext (Int.add_left_neg p.1) (Int.add_left_neg p.2)

private def zeroHom (A B : AbGroup) : AbHom A B where
  toFun := fun _ => B.zero
  map_zero := rfl
  map_add := fun _ _ => (B.zero_add B.zero).symm
  map_neg := fun _ => (ab_neg_zero B).symm

private def idHom (A : AbGroup) : AbHom A A where
  toFun := fun x => x
  map_zero := rfl
  map_add := fun _ _ => rfl
  map_neg := fun _ => rfl

private lemma int_sub_add (a b c d : Int) :
    (b + d) + -(a + c) = (b + -a) + (d + -c) := by
  have h := ab_neg_add zAb a c
  change -(a + c) = -a + -c at h
  rw [h, Int.add_assoc, ← Int.add_assoc d (-a) (-c),
    Int.add_comm d (-a), Int.add_assoc (-a) d (-c), ← Int.add_assoc]

private lemma int_sub_neg (a b : Int) :
    -b + -(-a) = -(b + -a) :=
  (ab_neg_add zAb b (-a)).symm

end BasicAbGroups

section Part3_PositiveWitness

private def posU : CochainComplex where
  obj := fun k => match k with
    | 1 => zAb
    | _ => unitAb
  d := fun k => match k with
    | 0 => zeroHom unitAb zAb
    | 1 => zeroHom zAb unitAb
    | _ + 2 => zeroHom unitAb unitAb
  d_comp_d := fun k _ => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def posN : CochainComplex where
  obj := fun k => match k with
    | 0 => zAb
    | _ => unitAb
  d := fun k => match k with
    | 0 => zeroHom zAb unitAb
    | _ + 1 => zeroHom unitAb unitAb
  d_comp_d := fun k _ => by
    cases k <;> rfl

private def diffZ2toZ : AbHom z2Ab zAb where
  toFun := fun p => p.2 + -p.1
  map_zero := rfl
  map_add := fun p q => int_sub_add p.1 p.2 q.1 q.2
  map_neg := fun p => int_sub_neg p.1 p.2

private def posT : CochainComplex where
  obj := fun k => match k with
    | 0 => z2Ab
    | 1 => zAb
    | _ => unitAb
  d := fun k => match k with
    | 0 => diffZ2toZ
    | 1 => zeroHom zAb unitAb
    | _ + 2 => zeroHom unitAb unitAb
  d_comp_d := fun k _ => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def diffZ2toZ2 : AbHom z2Ab z2Ab where
  toFun := fun p => (p.2 + -p.1, 0)
  map_zero := rfl
  map_add := fun p q => Prod.ext (int_sub_add p.1 p.2 q.1 q.2) rfl
  map_neg := fun p => Prod.ext (int_sub_neg p.1 p.2) rfl

private def posM : CochainComplex where
  obj := fun k => match k with
    | 0 => z2Ab
    | 1 => z2Ab
    | _ => unitAb
  d := fun k => match k with
    | 0 => diffZ2toZ2
    | 1 => zeroHom z2Ab unitAb
    | _ + 2 => zeroHom unitAb unitAb
  d_comp_d := fun k _ => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def posI : CochainMap posU posM where
  f := fun k => match k with
    | 0 => zeroHom unitAb z2Ab
    | 1 =>
      { toFun := fun v => (0, v)
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | _ + 2 => zeroHom unitAb unitAb
  comm_d := fun k x => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def posL : CochainMap posM posT where
  f := fun k => match k with
    | 0 => idHom z2Ab
    | 1 =>
      { toFun := fun p => p.1
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | _ + 2 => zeroHom unitAb unitAb
  comm_d := fun k x => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def posK : CochainMap posT posN where
  f := fun k => match k with
    | 0 =>
      { toFun := fun p => p.1
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 1 => zeroHom zAb unitAb
    | _ + 2 => zeroHom unitAb unitAb
  comm_d := fun k x => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def posR : CochainMap posN posT where
  f := fun k => match k with
    | 0 =>
      { toFun := fun a => (a, a)
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 1 => zeroHom unitAb zAb
    | _ + 2 => zeroHom unitAb unitAb
  comm_d := fun k => match k with
    | 0 => fun (x : Int) => (Int.add_right_neg x).symm
    | 1 => fun _ => rfl
    | _ + 2 => fun _ => rfl

private def posRho : CochainMap posM posN where
  f := fun k => match k with
    | 0 =>
      { toFun := fun p => p.1
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 1 => zeroHom z2Ab unitAb
    | _ + 2 => zeroHom unitAb unitAb
  comm_d := fun k x => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def posH : RetractHomotopy posT posN posK posR where
  retract := fun k x => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl
  L := fun k => match k with
    | 0 =>
      { toFun := fun u => (0, u)
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 1 => zeroHom unitAb zAb
    | _ + 2 => zeroHom unitAb unitAb
  homotopy_zero := fun (p : Int × Int) =>
    Prod.ext (Int.add_right_neg p.1) rfl
  homotopy_succ := fun k => match k with
    | 0 => fun (ω : Int) => (Int.add_zero (ω + -(0 : Int))).symm
    | 1 => fun _ => rfl
    | _ + 2 => fun _ => rfl

private lemma posStrong : IsStrongHomotopy posH := by
  intro k ω _
  cases k with
  | zero => rfl
  | succ m => cases m <;> rfl

private def posTubular : TubularNeighborhood posU posM posN posI posRho where
  T := posT
  lMap := posL
  kMap := posK
  rMap := posR
  factor_ρ := fun k x => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl
  lMap_surj := fun k β => by
    cases k with
    | zero => exact ⟨β, rfl⟩
    | succ m =>
      cases m with
      | zero => exact ⟨(β, 0), rfl⟩
      | succ _ => exact ⟨(), rfl⟩
  lift_zero_on_T := fun k ω hω => by
    cases k with
    | zero => exact ⟨(), hω.symm⟩
    | succ m =>
      cases m with
      | zero =>
        refine ⟨ω.2, ?_⟩
        exact Prod.ext hω.symm rfl
      | succ _ => exact ⟨(), rfl⟩
  H := posH
  strong := posStrong

private def posExcisionSystem : ExcisionSystem where
  U := posU
  M := posM
  N := posN
  iMap := posI
  ρ := posRho
  iMap_inj := fun k x y hxy => by
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => exact congrArg Prod.snd hxy
      | succ _ => rfl
  ρ_comp_iMap := fun k η => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl
  baseTubular := posTubular
  shrinkingTubular := fun k η => by
    refine ⟨posTubular, ?_⟩
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

theorem positive_witness :
    ∃ (S : ExcisionSystem) (η : Cocycle S.U 1) (α : RelCocycle S.M S.N S.ρ 1),
      inducedExcisionMap S 1 (Quot.mk (Cohomologous S.U 1) η) ≠
        zeroRelClass S.M S.N S.ρ 1 ∧
      ∀ ξ : (S.U.obj 1).carrier, (S.iMap.f 1).toFun ξ ≠ α.val := by
  let η : Cocycle posExcisionSystem.U 1 := ⟨(1 : Int), rfl⟩
  let α : RelCocycle posExcisionSystem.M posExcisionSystem.N posExcisionSystem.ρ 1 :=
    ⟨((1 : Int), (1 : Int)), ⟨rfl, rfl⟩⟩
  refine ⟨posExcisionSystem, η, α, ?_, ?_⟩
  · intro hEq
    have hRel := relCohomology_exact hEq
    rcases hRel with ⟨y, _, hdy⟩
    have h2 : (0 : Int) = (1 : Int) := congrArg Prod.snd hdy
    exact absurd h2 (by decide)
  · intro ξ hξ
    have h1 : (0 : Int) = (1 : Int) := congrArg Prod.fst hξ
    exact absurd h1 (by decide)

end Part3_PositiveWitness

section Part4_NegativeWitness

private def badN : CochainComplex where
  obj := fun k => match k with
    | 0 => zAb
    | 1 => zAb
    | _ => unitAb
  d := fun k => match k with
    | 0 => idHom zAb
    | 1 => zeroHom zAb unitAb
    | _ + 2 => zeroHom unitAb unitAb
  d_comp_d := fun k _ => by
    cases k with
    | zero => rfl
    | succ m => cases m <;> rfl

private def badT : CochainComplex where
  obj := fun k => match k with
    | 0 => zAb
    | 1 => z2Ab
    | 2 => zAb
    | _ => unitAb
  d := fun k => match k with
    | 0 =>
      { toFun := fun a => (a, 0)
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 1 =>
      { toFun := fun p => p.2
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 2 => zeroHom zAb unitAb
    | _ + 3 => zeroHom unitAb unitAb
  d_comp_d := fun k _ => by
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ n => cases n <;> rfl

private def badK : CochainMap badT badN where
  f := fun k => match k with
    | 0 => idHom zAb
    | 1 =>
      { toFun := fun p => p.1
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 2 => zeroHom zAb unitAb
    | _ + 3 => zeroHom unitAb unitAb
  comm_d := fun k x => by
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ n => cases n <;> rfl

private def badR : CochainMap badN badT where
  f := fun k => match k with
    | 0 => idHom zAb
    | 1 =>
      { toFun := fun a => (a, 0)
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 2 => zeroHom unitAb zAb
    | _ + 3 => zeroHom unitAb unitAb
  comm_d := fun k x => by
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ n => cases n <;> rfl

private def badH : RetractHomotopy badT badN badK badR where
  retract := fun k x => by
    cases k with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => rfl
      | succ n => cases n <;> rfl
  L := fun k => match k with
    | 0 =>
      { toFun := fun p => p.2
        map_zero := rfl
        map_add := fun _ _ => rfl
        map_neg := fun _ => rfl }
    | 1 =>
      { toFun := fun (c : Int) => (-c, c)
        map_zero := rfl
        map_add := fun x y => Prod.ext (ab_neg_add zAb x y) rfl
        map_neg := fun x => Prod.ext rfl rfl }
    | 2 => zeroHom unitAb zAb
    | _ + 3 => zeroHom unitAb unitAb
  homotopy_zero := fun (a : Int) => Int.add_right_neg a
  homotopy_succ := fun k => match k with
    | 0 => fun (ω : Int × Int) =>
      Prod.ext
        (by
          change ω.1 + -ω.1 = ω.2 + -ω.2
          rw [Int.add_right_neg, Int.add_right_neg])
        (by
          change ω.2 + -(0 : Int) = 0 + ω.2
          rw [Int.zero_add]
          exact Int.add_zero ω.2)
    | 1 => fun (ω : Int) => by
      change ω + -(0 : Int) = ω + 0
      rfl
    | _ + 2 => fun _ => rfl

theorem negative_witness :
    ∃ (T N : CochainComplex) (kMap : CochainMap T N) (rMap : CochainMap N T)
      (H : RetractHomotopy T N kMap rMap) (ω : RelCocycle T N kMap 2),
      (T.d 1).toFun ((H.L 1).toFun ω.val) = ω.val ∧
      (kMap.f 1).toFun ((H.L 1).toFun ω.val) ≠ (N.obj 1).zero ∧
      ¬ IsStrongHomotopy H := by
  let ω : RelCocycle badT badN badK 2 := ⟨(1 : Int), ⟨rfl, rfl⟩⟩
  refine ⟨badT, badN, badK, badR, badH, ω, rfl, ?_, ?_⟩
  · change (-1 : Int) ≠ 0
    decide
  · intro hStrong
    have h0 := hStrong 1 (1 : Int) rfl
    change (-1 : Int) = 0 at h0
    exact absurd h0 (by decide)

end Part4_NegativeWitness

end OMA.P_mo_292883

theorem OMA.solution : type_of% @OMA.S_mo_292883.main :=
  ⟨OMA.P_mo_292883.relative_primitive_strong,
   OMA.P_mo_292883.strong_excision_bijective,
   OMA.P_mo_292883.positive_witness,
   OMA.P_mo_292883.negative_witness⟩
