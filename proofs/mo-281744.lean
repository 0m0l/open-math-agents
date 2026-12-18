import OMAStatements.S_mo_281744

namespace OMA.P_mo_281744

open OMA.S_mo_281744

noncomputable section

/-! ### 1. Basic Abelian Group, Homomorphism, Isomorphism, and Complex Lemmas -/

private theorem ab_add_zero (A : AbGroup) (a : A.Carrier) : A.add a A.zero = a := by
  rw [A.add_comm, A.zero_add]

private theorem ab_neg_add (A : AbGroup) (a : A.Carrier) : A.add (A.neg a) a = A.zero := by
  rw [A.add_comm, A.add_neg]

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h := A.add_neg A.zero
  rw [A.zero_add] at h
  exact h

private theorem ab_neg_neg (A : AbGroup) (a : A.Carrier) : A.neg (A.neg a) = a := by
  have h1 : A.add (A.neg (A.neg a)) (A.neg a) = A.zero := ab_neg_add A (A.neg a)
  have h2 := congrArg (fun z => A.add z a) h1
  rw [A.add_assoc, ab_neg_add, ab_add_zero, A.zero_add] at h2
  exact h2

private theorem ab_neg_add_dist (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h1 : A.add (A.add a b) (A.add (A.neg a) (A.neg b)) = A.zero := by
    rw [A.add_assoc a b, ← A.add_assoc b (A.neg a), A.add_comm b (A.neg a),
      A.add_assoc (A.neg a), A.add_neg, ab_add_zero, A.add_neg]
  have h2 := congrArg (fun z => A.add (A.neg (A.add a b)) z) h1
  rw [← A.add_assoc, ab_neg_add, A.zero_add, ab_add_zero] at h2
  exact h2.symm

private theorem ab_add_right_cancel (A : AbGroup) {a b c : A.Carrier}
    (h : A.add a c = A.add b c) : a = b := by
  have h2 := congrArg (fun z => A.add z (A.neg c)) h
  rw [A.add_assoc, A.add_assoc, A.add_neg, ab_add_zero, ab_add_zero] at h2
  exact h2

private theorem abHom_ext {A B : AbGroup} {f g : AbHom A B}
    (h : ∀ x, f.toFun x = g.toFun x) : f = g :=
  AbHom.mk.injEq .. |>.mpr (funext h)

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h1 : B.add (f.toFun A.zero) (f.toFun A.zero) = B.add B.zero (f.toFun A.zero) := by
    rw [← f.map_add, A.zero_add, B.zero_add]
  exact ab_add_right_cancel B h1

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h1 : B.add (f.toFun x) (f.toFun (A.neg x)) = B.zero := by
    rw [← f.map_add, A.add_neg, abHom_map_zero]
  have h2 := congrArg (fun z => B.add (B.neg (f.toFun x)) z) h1
  rw [← B.add_assoc, ab_neg_add, B.zero_add, ab_add_zero] at h2
  exact h2

private theorem abHom_map_nsmul {A B : AbGroup} (f : AbHom A B) (n : Nat) (x : A.Carrier) :
    f.toFun (abNsmul A n x) = abNsmul B n (f.toFun x) := by
  induction n with
  | zero => exact abHom_map_zero f
  | succ k ih => simp only [abNsmul, f.map_add, ih]

private theorem sheafHom_ext {X : TopSpace} {F G : Sheaf X} {f g : SheafHom F G}
    (h : ∀ U x, (f.app U).toFun x = (g.app U).toFun x) : f = g :=
  PresheafHom.mk.injEq .. |>.mpr (funext fun U => abHom_ext (h U))

private theorem stalkAb_res_eq {X : TopSpace} (P : Presheaf X) {U V : OpenSet X}
    (x : X.Pt) (hVU : OpenLe V U) (hxV : V.1 x) (s : (P.sec U).Carrier) :
    (germ P x (hVU x hxV)).toFun s = (germ P x hxV).toFun ((P.res hVU).toFun s) :=
  Quot.sound ⟨V, hxV, hVU, fun _ h => h,
    (congrArg (fun m => m.toFun ((P.res hVU).toFun s)) (P.res_id V)).symm⟩

private theorem stalkRel_symm {X : TopSpace} (P : Presheaf X) (x : X.Pt)
    {a b : GermRep P x} (h : StalkRel P x a b) : StalkRel P x b a := by
  rcases h with ⟨W, hxW, h1, h2, heq⟩
  exact ⟨W, hxW, h2, h1, heq.symm⟩

private theorem stalkRel_trans {X : TopSpace} (P : Presheaf X) (x : X.Pt)
    {a b c : GermRep P x} (h1 : StalkRel P x a b) (h2 : StalkRel P x b c) : StalkRel P x a c := by
  rcases h1 with ⟨W₁, hx1, ha1, hb1, heq1⟩
  rcases h2 with ⟨W₂, hx2, hb2, hc2, heq2⟩
  let W := openInter W₁ W₂
  have hW1 : OpenLe W W₁ := fun _ h => h.1
  have hW2 : OpenLe W W₂ := fun _ h => h.2
  refine ⟨W, ⟨hx1, hx2⟩, fun y hy => ha1 y (hW1 y hy), fun y hy => hc2 y (hW2 y hy), ?_⟩
  have e1 := congrArg (fun m => m.toFun a.s) (P.res_comp ha1 hW1)
  have e2 := congrArg (fun m => m.toFun b.s) (P.res_comp hb1 hW1)
  have e3 := congrArg (fun m => m.toFun b.s) (P.res_comp hb2 hW2)
  have e4 := congrArg (fun m => m.toFun c.s) (P.res_comp hc2 hW2)
  dsimp only [abComp] at e1 e2 e3 e4
  have hmid : (P.res hW1).toFun ((P.res hb1).toFun b.s) =
      (P.res hW2).toFun ((P.res hb2).toFun b.s) := e2.trans e3.symm
  exact e1.symm.trans ((congrArg (P.res hW1).toFun heq1).trans (hmid.trans
    ((congrArg (P.res hW2).toFun heq2).trans e4)))

private theorem stalkAb_eq_iff {X : TopSpace} (P : Presheaf X) (x : X.Pt)
    (a b : GermRep P x) :
    Quot.mk (StalkRel P x) a = Quot.mk (StalkRel P x) b ↔ StalkRel P x a b := by
  constructor
  · intro h
    have hEqv : Equivalence (StalkRel P x) :=
      ⟨fun z => ⟨z.U, z.hx, fun _ h => h, fun _ h => h, rfl⟩,
       fun h => stalkRel_symm P x h,
       fun h1 h2 => stalkRel_trans P x h1 h2⟩
    exact Quotient.exact (s := ⟨StalkRel P x, hEqv⟩) h
  · exact Quot.sound

private theorem stalkAb_eq_zero_iff {X : TopSpace} (P : Presheaf X) (x : X.Pt)
    (a : GermRep P x) :
    Quot.mk (StalkRel P x) a = (stalkAb P x).zero ↔
    ∃ (W : OpenSet X) (_ : W.1 x) (hW : OpenLe W a.U), (P.res hW).toFun a.s = (P.sec W).zero := by
  change Quot.mk (StalkRel P x) a = Quot.mk (StalkRel P x) ⟨⟨fun _ => True, X.isOpen_univ⟩, trivial, (P.sec _).zero⟩ ↔ _
  rw [stalkAb_eq_iff]
  constructor
  · rintro ⟨W, hxW, h1, h2, heq⟩
    refine ⟨W, hxW, h1, heq.trans (abHom_map_zero (P.res h2))⟩
  · rintro ⟨W, hxW, hW, hz⟩
    exact ⟨W, hxW, hW, fun _ _ => trivial, hz.trans (abHom_map_zero (P.res _)).symm⟩

/-- Isomorphism of abelian groups. -/
private structure AbIso (A B : AbGroup) where
  toHom : AbHom A B
  invHom : AbHom B A
  left_inv : ∀ a, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b, toHom.toFun (invHom.toFun b) = b

/-- Isomorphism of abelian group complexes. -/
private structure AbComplexIso (K L : AbComplex) where
  toMor : AbComplexMor K L
  invMor : AbComplexMor L K
  left_inv : ∀ n a, (invMor.f n).toFun ((toMor.f n).toFun a) = a
  right_inv : ∀ n b, (toMor.f n).toFun ((invMor.f n).toFun b) = b

private theorem abComplexAcyclic_of_iso {K L : AbComplex} (e : AbComplexIso K L)
    (hK : AbComplexAcyclic K) : AbComplexAcyclic L := by
  intro n z hz
  have hz' : (K.d n).toFun ((e.invMor.f n).toFun z) = (K.obj (n + 1)).zero := by
    have hc := congrArg (fun m => m.toFun z) (e.invMor.comm n)
    dsimp only [abComp] at hc
    rw [hc, hz, abHom_map_zero]
  rcases hK n ((e.invMor.f n).toFun z) hz' with ⟨y, hy⟩
  refine ⟨(e.toMor.f (n - 1)).toFun y, ?_⟩
  have hc := congrArg (fun m => m.toFun y) (e.toMor.comm (n - 1))
  dsimp only [abComp] at hc
  rw [hc, hy]
  have hcast : ∀ {a b : Int} (hab : a = b) (u : (K.obj b).Carrier),
      (e.toMor.f a).toFun (hab.symm ▸ u) = hab.symm ▸ (e.toMor.f b).toFun u := by
    intro _ _ hab _; cases hab; rfl
  rw [hcast (Int.sub_add_cancel n 1), e.right_inv n z]

private theorem abComplexAcyclic_of_quasiIso_left {K L : AbComplex}
    (φ : AbComplexMor K L) (hφ : AbComplexQuasiIso φ) (hK : AbComplexAcyclic K) :
    AbComplexAcyclic L := by
  intro n w hw
  rcases hφ.2 n w hw with ⟨z, y, hz, hzy⟩
  rcases hK n z hz with ⟨x, hx⟩
  refine ⟨(L.obj (n - 1)).add ((φ.f (n - 1)).toFun x) y, ?_⟩
  rw [(L.d (n - 1)).map_add]
  have hc := congrArg (fun m => m.toFun x) (φ.comm (n - 1))
  dsimp only [abComp] at hc
  rw [hc, hx]
  have hcast_f : ∀ {a b : Int} (hab : a = b) (u : (K.obj b).Carrier),
      (φ.f a).toFun (hab.symm ▸ u) = hab.symm ▸ (φ.f b).toFun u := by
    intro _ _ hab _; cases hab; rfl
  rw [hcast_f (Int.sub_add_cancel n 1)]
  have hcast_add : ∀ {a b : Int} (hab : a = b) (u : (L.obj b).Carrier) (v : (L.obj a).Carrier),
      (L.obj a).add (hab.symm ▸ u) v = hab.symm ▸ (L.obj b).add u (hab ▸ v) := by
    intro _ _ hab _ _; cases hab; rfl
  rw [hcast_add (Int.sub_add_cancel n 1), hzy]

/-- Direct product of two abelian groups. -/
private def abProd (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc a b c := Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add a := Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_comm a b := Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)
  add_neg a := Prod.ext (A.add_neg a.1) (B.add_neg a.2)

/-- Mapping cone of a cochain map `φ : K → L` of abelian group complexes. -/
private def abCone {K L : AbComplex} (φ : AbComplexMor K L) : AbComplex where
  obj n := abProd (K.obj (n + 1)) (L.obj n)
  d n := {
    toFun p := ((K.obj (n + 1 + 1)).neg ((K.d (n + 1)).toFun p.1),
      (L.obj (n + 1)).add ((φ.f (n + 1)).toFun p.1) ((L.d n).toFun p.2))
    map_add p q := Prod.ext
      (by dsimp only [abProd]; rw [(K.d (n + 1)).map_add, ab_neg_add_dist])
      (by
        dsimp only [abProd]
        rw [(φ.f (n + 1)).map_add, (L.d n).map_add]
        let G := L.obj (n + 1)
        have h4 : ∀ a b c d : G.Carrier,
            G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
          intro a b c d
          rw [G.add_assoc a b, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc a c]
        exact h4 _ _ _ _)
  }
  d_comp n := abHom_ext fun p => Prod.ext
    (by
      dsimp only [abComp, abZero, abProd]
      rw [abHom_map_neg, ab_neg_neg]
      exact congrArg (fun m => m.toFun p.1) (K.d_comp (n + 1)))
    (by
      dsimp only [abComp, abZero, abProd]
      rw [abHom_map_neg, (L.d (n + 1)).map_add]
      have hdd := congrArg (fun m => m.toFun p.2) (L.d_comp n)
      dsimp only [abComp, abZero] at hdd
      rw [hdd, ab_add_zero]
      have hc := congrArg (fun m => m.toFun p.1) (φ.comm (n + 1))
      dsimp only [abComp] at hc
      rw [hc, ab_neg_add])

private theorem abComplexQuasiIso_iff_cone_acyclic {K L : AbComplex} (φ : AbComplexMor K L) :
    AbComplexQuasiIso φ ↔ AbComplexAcyclic (abCone φ) := by
  have hcast_prod : ∀ {a b : Int} (hab : a = b) (p : ((abCone φ).obj b).Carrier),
      (hab.symm ▸ p : ((abCone φ).obj a).Carrier) =
      ((congrArg (· + 1) hab).symm ▸ p.1, hab.symm ▸ p.2) := by
    intro _ _ hab _; cases hab; rfl
  constructor
  · intro hφ n p hp
    have hp1 : (K.d (n + 1)).toFun p.1 = (K.obj (n + 1 + 1)).zero := by
      have h1 := congrArg Prod.fst hp
      dsimp only [abCone, abProd] at h1
      have h2 := congrArg (K.obj (n + 1 + 1)).neg h1
      rw [ab_neg_neg, ab_neg_zero] at h2
      exact h2
    have hp2 : (L.obj (n + 1)).add ((φ.f (n + 1)).toFun p.1) ((L.d n).toFun p.2) =
        (L.obj (n + 1)).zero := congrArg Prod.snd hp
    have hneg_phi : (L.d n).toFun ((L.obj n).neg p.2) = (φ.f (n + 1)).toFun p.1 := by
      rw [abHom_map_neg]
      have h3 := congrArg (fun z => (L.obj (n + 1)).add z ((L.obj (n + 1)).neg ((L.d n).toFun p.2))) hp2
      rw [(L.obj (n + 1)).add_assoc, (L.obj (n + 1)).add_neg, ab_add_zero,
        (L.obj (n + 1)).zero_add] at h3
      exact h3.symm
    have hex_y : ∃ y : (L.obj (n + 1 - 1)).Carrier,
        (L.d (n + 1 - 1)).toFun y = (Int.sub_add_cancel (n + 1) 1).symm ▸ (φ.f (n + 1)).toFun p.1 := by
      have hsub : n + 1 - 1 = n := Int.add_sub_cancel n 1
      refine ⟨hsub.symm ▸ (L.obj n).neg p.2, ?_⟩
      have hgen : ∀ (a b : Int) (hab : a = b) (u : (L.obj b).Carrier),
          (L.d a).toFun (hab.symm ▸ u) = (congrArg (· + 1) hab).symm ▸ (L.d b).toFun u := by
        intro _ _ hab _; cases hab; rfl
      rw [hgen (n + 1 - 1) n hsub, hneg_phi]
    rcases hφ.1 (n + 1) p.1 hp1 hex_y with ⟨x, hx⟩
    have hsub : n + 1 - 1 = n := Int.add_sub_cancel n 1
    let x' : (K.obj n).Carrier := hsub ▸ x
    have hx' : (K.d n).toFun x' = p.1 := by
      have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj a).Carrier) (v : (K.obj (b + 1)).Carrier),
          (K.d a).toFun u = (congrArg (· + 1) hab).symm ▸ v → (K.d b).toFun (hab ▸ u) = v := by
        intro _ _ hab _ _ hu; cases hab; exact hu
      exact hgen (n + 1 - 1) n hsub x p.1 hx
    let w : (L.obj n).Carrier := (L.obj n).add p.2 ((φ.f n).toFun x')
    have hw : (L.d n).toFun w = (L.obj (n + 1)).zero := by
      rw [(L.d n).map_add]
      have hc := congrArg (fun m => m.toFun x') (φ.comm n)
      dsimp only [abComp] at hc
      rw [hc, hx', (L.obj (n + 1)).add_comm, hp2]
    rcases hφ.2 n w hw with ⟨z, y, hz, hzy⟩
    let k0 : (K.obj (n - 1 + 1)).Carrier := (Int.sub_add_cancel n 1).symm ▸ (K.obj n).add ((K.obj n).neg x') z
    refine ⟨(k0, y), ?_⟩
    rw [hcast_prod (Int.sub_add_cancel n 1) p]
    refine Prod.ext ?_ ?_
    · dsimp only [abCone, k0]
      have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj b).Carrier),
          (K.obj (a + 1)).neg ((K.d a).toFun (hab.symm ▸ u)) =
          (congrArg (· + 1) hab).symm ▸ (K.obj (b + 1)).neg ((K.d b).toFun u) := by
        intro _ _ hab _; cases hab; rfl
      rw [hgen (n - 1 + 1) n (Int.sub_add_cancel n 1), (K.d n).map_add, abHom_map_neg, hz,
        ab_add_zero, ab_neg_neg, hx']
    · dsimp only [abCone, k0]
      have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj b).Carrier) (v : (L.obj a).Carrier),
          (L.obj a).add ((φ.f a).toFun (hab.symm ▸ u)) v =
          hab.symm ▸ (L.obj b).add ((φ.f b).toFun u) (hab ▸ v) := by
        intro _ _ hab _ _; cases hab; rfl
      rw [hgen (n - 1 + 1) n (Int.sub_add_cancel n 1), (φ.f n).map_add, abHom_map_neg,
        (L.obj n).add_assoc, hzy]
      dsimp only [w]
      rw [(L.obj n).add_comm p.2, ← (L.obj n).add_assoc, ab_neg_add, (L.obj n).zero_add]
  · intro hC
    constructor
    · intro n z hz ⟨y, hy⟩
      have hsub : n - 1 + 1 = n := Int.sub_add_cancel n 1
      let p₀ : ((abCone φ).obj (n - 1)).Carrier := (hsub.symm ▸ z, (L.obj (n - 1)).neg y)
      have hp : ((abCone φ).d (n - 1)).toFun p₀ =
          ((abCone φ).obj (n - 1 + 1)).zero := by
        refine Prod.ext ?_ ?_
        · dsimp only [abCone, abProd]
          have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj b).Carrier),
              (K.d b).toFun u = (K.obj (b + 1)).zero →
              (K.obj (a + 1)).neg ((K.d a).toFun (hab.symm ▸ u)) = (K.obj (a + 1)).zero := by
            intro _ _ hab _ hu; cases hab; rw [hu, ab_neg_zero]
          exact hgen (n - 1 + 1) n hsub z hz
        · dsimp only [abCone, abProd]
          rw [abHom_map_neg, hy]
          have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj b).Carrier),
              (L.obj a).add ((φ.f a).toFun (hab.symm ▸ u)) ((L.obj a).neg (hab.symm ▸ (φ.f b).toFun u)) =
              (L.obj a).zero := by
            intro a _ hab _; cases hab; exact (L.obj a).add_neg _
          exact hgen (n - 1 + 1) n hsub z
      rcases hC (n - 1) p₀ hp with ⟨q, hq⟩
      rw [hcast_prod (Int.sub_add_cancel (n - 1) 1) p₀] at hq
      have hq1 := congrArg Prod.fst hq
      dsimp only [abCone, p₀] at hq1
      have hq1' := congrArg (K.obj (n - 1 - 1 + 1 + 1)).neg hq1
      rw [ab_neg_neg] at hq1'
      have hq1'' : (K.d (n - 1)).toFun ((Int.sub_add_cancel (n - 1) 1) ▸ ((K.obj (n - 1 - 1 + 1)).neg q.1)) =
          hsub.symm ▸ z := by
        have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj a).Carrier) (v : (K.obj (b + 1)).Carrier),
            (K.d a).toFun u = (K.obj (a + 1)).neg ((congrArg (· + 1) hab).symm ▸ v) →
            (K.d b).toFun (hab ▸ ((K.obj a).neg u)) = v := by
          intro _ _ hab _ _ hu; cases hab; rw [abHom_map_neg, hu, ab_neg_neg]
        exact hgen (n - 1 - 1 + 1) (n - 1) (Int.sub_add_cancel (n - 1) 1) q.1 (hsub.symm ▸ z) hq1'
      exact ⟨_, hq1''⟩
    · intro n w hw
      let p₀ : ((abCone φ).obj n).Carrier := ((K.obj (n + 1)).zero, w)
      have hp : ((abCone φ).d n).toFun p₀ = ((abCone φ).obj (n + 1)).zero := by
        refine Prod.ext ?_ ?_
        · dsimp only [abCone, abProd, p₀]; rw [abHom_map_zero, ab_neg_zero]
        · dsimp only [abCone, abProd, p₀]; rw [abHom_map_zero, hw, (L.obj (n + 1)).zero_add]
      rcases hC n p₀ hp with ⟨q, hq⟩
      rw [hcast_prod (Int.sub_add_cancel n 1) p₀] at hq
      have hq1 := congrArg Prod.fst hq
      have hq2 := congrArg Prod.snd hq
      dsimp only [abCone, p₀] at hq1 hq2
      refine ⟨(Int.sub_add_cancel n 1) ▸ q.1, q.2, ?_, ?_⟩
      · have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj a).Carrier),
            (K.obj (a + 1)).neg ((K.d a).toFun u) = (congrArg (· + 1) hab).symm ▸ (K.obj (b + 1)).zero →
            (K.d b).toFun (hab ▸ u) = (K.obj (b + 1)).zero := by
          intro a _ hab _ hu; cases hab
          have hu' := congrArg (K.obj (a + 1)).neg hu
          rw [ab_neg_neg, ab_neg_zero] at hu'; exact hu'
        exact hgen (n - 1 + 1) n (Int.sub_add_cancel n 1) q.1 hq1
      · have hgen : ∀ (a b : Int) (hab : a = b) (u : (K.obj a).Carrier) (v : (L.obj a).Carrier)
            (w0 : (L.obj b).Carrier),
            (L.obj a).add ((φ.f a).toFun u) v = hab.symm ▸ w0 →
            (L.obj b).add ((φ.f b).toFun (hab ▸ u)) (hab ▸ v) = w0 := by
          intro _ _ hab _ _ _ hu; cases hab; exact hu
        exact hgen (n - 1 + 1) n (Int.sub_add_cancel n 1) q.1 ((L.d (n - 1)).toFun q.2) w hq2

/-! ### 2. Finite Products and Finite-Width Double Complex Acyclicity -/

/-- Finite product `∏_{q : Fin m} G q` of abelian groups. -/
private def finProdAb (m : Nat) (G : Fin m → AbGroup) : AbGroup where
  Carrier := ∀ q : Fin m, (G q).Carrier
  zero := fun q => (G q).zero
  add f g := fun q => (G q).add (f q) (g q)
  neg f := fun q => (G q).neg (f q)
  add_assoc a b c := funext fun q => (G q).add_assoc (a q) (b q) (c q)
  zero_add a := funext fun q => (G q).zero_add (a q)
  add_comm a b := funext fun q => (G q).add_comm (a q) (b q)
  add_neg a := funext fun q => (G q).add_neg (a q)

/-- Finite-width double complex of abelian groups with rows `0 .. N`. -/
private structure FinDoubleComplex (N : Nat) where
  obj : Int → Fin (N + 1) → AbGroup
  dh : ∀ p q, AbHom (obj p q) (obj (p + 1) q)
  dv : ∀ p (q : Fin N), AbHom (obj p q.castSucc) (obj p q.succ)
  dh_comp : ∀ p q, abComp (dh (p + 1) q) (dh p q) = abZero (obj p q) (obj (p + 1 + 1) q)
  dv_comp : ∀ p (q : Nat) (hq : q + 1 < N),
    abComp (dv p ⟨q + 1, hq⟩) (dv p ⟨q, Nat.lt_of_succ_lt hq⟩) =
    abZero (obj p ⟨q, Nat.lt_trans (Nat.lt_of_succ_lt hq) (Nat.lt_succ_self N)⟩)
      (obj p ⟨q + 2, Nat.succ_lt_succ hq⟩)
  comm : ∀ p (q : Fin N),
    abComp (dv (p + 1) q) (dh p q.castSucc) = abComp (dh p q.succ) (dv p q)

/-- Parity sign `(-1)^k` on an abelian group for `k : Nat`. -/
private def natSign (A : AbGroup) (k : Nat) (x : A.Carrier) : A.Carrier :=
  if k % 2 = 0 then x else A.neg x

private theorem natSign_add (A : AbGroup) (k : Nat) (x y : A.Carrier) :
    natSign A k (A.add x y) = A.add (natSign A k x) (natSign A k y) := by
  dsimp only [natSign]
  by_cases h : k % 2 = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact ab_neg_add_dist A x y

private theorem natSign_zero (A : AbGroup) (k : Nat) : natSign A k A.zero = A.zero := by
  dsimp only [natSign]
  by_cases h : k % 2 = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact ab_neg_zero A

private theorem natSign_hom {A B : AbGroup} (u : AbHom A B) (k : Nat) (x : A.Carrier) :
    u.toFun (natSign A k x) = natSign B k (u.toFun x) := by
  dsimp only [natSign]
  by_cases h : k % 2 = 0
  · simp only [h, ↓reduceIte]
  · simp only [h, ↓reduceIte]; exact abHom_map_neg u x

private theorem natSign_succ_cancel (A : AbGroup) (k : Nat) (x : A.Carrier) :
    A.add (natSign A k x) (natSign A (k + 1) x) = A.zero := by
  dsimp only [natSign]
  by_cases h : k % 2 = 0
  · have h' : ¬ ((k + 1) % 2 = 0) := by omega
    simp only [h, h', ↓reduceIte]; exact A.add_neg x
  · have h' : (k + 1) % 2 = 0 := by omega
    simp only [h, h', ↓reduceIte]; exact ab_neg_add A x

/-- Safe dependent cast between bidegrees of a finite-width double complex. -/
private def castObj {N : Nat} (D : FinDoubleComplex N) {p₁ p₂ : Int} {q₁ q₂ : Fin (N + 1)}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (x : (D.obj p₁ q₁).Carrier) : (D.obj p₂ q₂).Carrier :=
  hq ▸ (hp ▸ x)

private theorem castObj_zero {N : Nat} (D : FinDoubleComplex N) {p₁ p₂ : Int} {q₁ q₂ : Fin (N + 1)}
    (hp : p₁ = p₂) (hq : q₁ = q₂) :
    castObj D hp hq (D.obj p₁ q₁).zero = (D.obj p₂ q₂).zero := by
  cases hp; cases hq; rfl

private theorem castObj_add {N : Nat} (D : FinDoubleComplex N) {p₁ p₂ : Int} {q₁ q₂ : Fin (N + 1)}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (x y : (D.obj p₁ q₁).Carrier) :
    castObj D hp hq ((D.obj p₁ q₁).add x y) =
    (D.obj p₂ q₂).add (castObj D hp hq x) (castObj D hp hq y) := by
  cases hp; cases hq; rfl

private theorem castObj_natSign {N : Nat} (D : FinDoubleComplex N) {p₁ p₂ : Int} {q₁ q₂ : Fin (N + 1)}
    (hp : p₁ = p₂) (hq : q₁ = q₂) (k : Nat) (x : (D.obj p₁ q₁).Carrier) :
    castObj D hp hq (natSign (D.obj p₁ q₁) k x) = natSign (D.obj p₂ q₂) k (castObj D hp hq x) := by
  cases hp; cases hq; rfl

/-- Total complex of a finite-width double complex `D` (`d_tot = (-1)^q dh + dv`). -/
private def totComplex {N : Nat} (D : FinDoubleComplex N) : AbComplex where
  obj n := finProdAb (N + 1) (fun q => D.obj (n - (q.val : Int)) q)
  d n := {
    toFun f q :=
      let hterm : (D.obj (n + 1 - (q.val : Int)) q).Carrier :=
        natSign (D.obj (n + 1 - (q.val : Int)) q) q.val
          (castObj D (by omega) rfl ((D.dh (n - (q.val : Int)) q).toFun (f q)))
      if hq : q.val = 0 then hterm
      else
        let q' : Fin N := ⟨q.val - 1, by omega⟩
        let vterm : (D.obj (n + 1 - (q.val : Int)) q).Carrier :=
          castObj D rfl (Fin.ext (by simp only [Fin.val_succ, q']; omega))
            ((D.dv (n + 1 - (q.val : Int)) q').toFun
              (castObj D (by simp only [Fin.val_castSucc, q']; omega) rfl (f q'.castSucc)))
        (D.obj (n + 1 - (q.val : Int)) q).add hterm vterm
    map_add f g := funext fun q => by
      dsimp only [finProdAb]
      by_cases hq : q.val = 0
      · rw [dif_pos hq, dif_pos hq, dif_pos hq]
        rw [(D.dh _ q).map_add, castObj_add, natSign_add]
      · rw [dif_neg hq, dif_neg hq, dif_neg hq]
        rw [(D.dh _ q).map_add, castObj_add, natSign_add,
          castObj_add, (D.dv _ _).map_add, castObj_add]
        let G := D.obj (n + 1 - (q.val : Int)) q
        have h4 : ∀ a b c d : G.Carrier,
            G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
          intro a b c d
          rw [G.add_assoc a b, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc a c]
        exact h4 _ _ _ _
  }
  d_comp n := abHom_ext fun f => funext fun q => by
    dsimp only [abComp, abZero, finProdAb]
    let G := D.obj (n + 1 + 1 - (q.val : Int)) q
    have hddh : ∀ (u : (D.obj (n - (q.val : Int)) q).Carrier),
        natSign G q.val
          (castObj D (by omega) rfl
            ((D.dh (n + 1 - (q.val : Int)) q).toFun
              (natSign (D.obj (n + 1 - (q.val : Int)) q) q.val
                (castObj D (by omega) rfl ((D.dh (n - (q.val : Int)) q).toFun u))))) = G.zero := by
      intro u
      rw [natSign_hom, castObj_natSign]
      have hgen : ∀ (p₁ p₂ p₃ : Int) (e1 : p₁ + 1 = p₂) (e2 : p₂ + 1 = p₃)
          (v : (D.obj p₁ q).Carrier),
          castObj D e2 rfl ((D.dh p₂ q).toFun (castObj D e1 rfl ((D.dh p₁ q).toFun v))) =
          (D.obj p₃ q).zero := by
        intro p₁ p₂ p₃ e1 e2 v; cases e1; cases e2
        exact congrArg (fun m => m.toFun v) (D.dh_comp p₁ q)
      rw [hgen (n - (q.val : Int)) (n + 1 - (q.val : Int)) (n + 1 + 1 - (q.val : Int))
        (by omega) (by omega) u, natSign_zero, natSign_zero]
    by_cases hq0 : q.val = 0
    · rw [dif_pos hq0, dif_pos hq0]
      exact hddh (f q)
    · rw [dif_neg hq0, dif_neg hq0]
      let q1 : Fin N := ⟨q.val - 1, by omega⟩
      have hq1_succ : q1.succ = q := Fin.ext (by simp only [Fin.val_succ, q1]; omega)
      have hcomm_hv : ∀ (u : (D.obj (n - (q1.castSucc.val : Int)) q1.castSucc).Carrier),
          G.add
            (natSign G q.val
              (castObj D (by omega) rfl
                ((D.dh (n + 1 - (q.val : Int)) q).toFun
                  (castObj D rfl hq1_succ
                    ((D.dv (n + 1 - (q.val : Int)) q1).toFun
                      (castObj D (by simp only [Fin.val_castSucc, q1]; omega) rfl u))))))
            (castObj D rfl hq1_succ
              ((D.dv (n + 1 + 1 - (q.val : Int)) q1).toFun
                (castObj D (by simp only [Fin.val_castSucc, q1]; omega) rfl
                  (natSign (D.obj (n + 1 - (q1.castSucc.val : Int)) q1.castSucc) q1.castSucc.val
                    (castObj D (by omega) rfl ((D.dh (n - (q1.castSucc.val : Int)) q1.castSucc).toFun u)))))) =
          G.zero := by
        intro u
        rw [castObj_natSign, natSign_hom, castObj_natSign]
        have hsq : ∀ (r : Fin N) (hr : r.succ = q) (p₁ p₂ p₃ p₄ : Int)
            (e1 : p₁ = p₂) (e2 : p₂ + 1 = p₄) (e3 : p₁ + 1 = p₃) (e4 : p₃ = p₄)
            (v : (D.obj p₁ r.castSucc).Carrier),
            castObj D e2 rfl ((D.dh p₂ q).toFun (castObj D rfl hr ((D.dv p₂ r).toFun (castObj D e1 rfl v)))) =
            castObj D rfl hr ((D.dv p₄ r).toFun (castObj D e4 rfl (castObj D e3 rfl ((D.dh p₁ r.castSucc).toFun v)))) := by
          intro r hr p₁ p₂ p₃ p₄ e1 e2 e3 e4 v
          cases hr; cases e1; cases e3; cases e4
          exact (congrArg (fun m => m.toFun v) (D.comm p₁ r)).symm
        rw [hsq q1 hq1_succ
          (n - (q1.castSucc.val : Int)) (n + 1 - (q.val : Int))
          (n + 1 - (q1.castSucc.val : Int)) (n + 1 + 1 - (q.val : Int))
          (by simp only [Fin.val_castSucc, q1]; omega) (by omega)
          (by omega) (by simp only [Fin.val_castSucc, q1]; omega) u]
        have hval : q.val = q1.castSucc.val + 1 := by simp only [Fin.val_castSucc, q1]; omega
        have hns : ∀ v : G.Carrier, natSign G q.val v = natSign G (q1.castSucc.val + 1) v :=
          fun v => congrArg (fun k => natSign G k v) hval
        rw [hns, G.add_comm]
        exact natSign_succ_cancel G q1.castSucc.val _
      have hq1_val : q1.castSucc.val = q.val - 1 := by simp only [Fin.val_castSucc, q1]
      by_cases hq1 : q1.castSucc.val = 0
      · rw [dif_pos hq1]
        rw [(D.dh _ q).map_add, castObj_add, natSign_add, G.add_assoc,
          hddh (f q), G.zero_add]
        exact hcomm_hv (f q1.castSucc)
      · rw [dif_neg hq1]
        let q2 : Fin N := ⟨q1.castSucc.val - 1, by omega⟩
        have hq2_val : q2.castSucc.val = q1.castSucc.val - 1 := by simp only [Fin.val_castSucc, q2]
        have hq2_succ : q2.succ = q1.castSucc := Fin.ext (by simp only [Fin.val_succ, q2]; omega)
        rw [(D.dh _ q).map_add, castObj_add, natSign_add,
          castObj_add, (D.dv _ q1).map_add, castObj_add]
        have hddv : castObj D rfl hq1_succ
            ((D.dv (n + 1 + 1 - (q.val : Int)) q1).toFun
              (castObj D (by omega) rfl
                (castObj D rfl hq2_succ
                  ((D.dv (n + 1 - (q1.castSucc.val : Int)) q2).toFun
                    (castObj D (by omega) rfl (f q2.castSucc)))))) = G.zero := by
          have hlt : q2.val + 1 < N := by simp only [q2]; omega
          have hgen : ∀ (k : Nat) (hk : k + 1 < N)
              (r₁ : Fin N) (hr1 : r₁ = ⟨k, Nat.lt_of_succ_lt hk⟩)
              (r₂ : Fin N) (hr2 : r₂ = ⟨k + 1, hk⟩)
              (hs1 : r₁.succ = r₂.castSucc) (hs2 : r₂.succ = q)
              (p₁ p₂ p₃ : Int) (e1 : p₁ = p₂) (e2 : p₂ = p₃)
              (u : (D.obj p₁ r₁.castSucc).Carrier),
              castObj D rfl hs2
                ((D.dv p₃ r₂).toFun (castObj D e2 rfl (castObj D rfl hs1 ((D.dv p₂ r₁).toFun (castObj D e1 rfl u))))) =
              (D.obj p₃ q).zero := by
            intro k hk r₁ hr1 r₂ hr2 hs1 hs2 p₁ p₂ p₃ e1 e2 u
            cases e1; cases e2; cases hr1; cases hr2; cases hs2
            exact congrArg (fun m => m.toFun u) (D.dv_comp p₁ k hk)
          exact hgen q2.val hlt q2 (Fin.ext rfl) q1
            (Fin.ext (by have : q1.val = q1.castSucc.val := rfl; simp only [q2]; omega))
            hq2_succ hq1_succ
            (n - (q2.castSucc.val : Int)) (n + 1 - (q1.castSucc.val : Int)) (n + 1 + 1 - (q.val : Int))
            (by omega) (by omega)
            (f q2.castSucc)
        change G.add (G.add _ _) (G.add _ _) = G.zero
        rw [hddh (f q), G.zero_add, hddv, ab_add_zero]
        exact hcomm_hv (f q1.castSucc)

/-- If every column `0 → D^{p,0} → D^{p,1} → ⋯ → D^{p,N} → 0` of a finite-width
    double complex is exact, then its total complex is acyclic. -/
private theorem totComplex_acyclic_of_exact_cols {N : Nat} (D : FinDoubleComplex N)
    (hinj : ∀ p (x : (D.obj p ⟨0, Nat.zero_lt_succ N⟩).Carrier),
      (∀ (hN : 0 < N), (D.dv p ⟨0, hN⟩).toFun x = (D.obj p ⟨1, Nat.succ_lt_succ hN⟩).zero) →
      x = (D.obj p ⟨0, Nat.zero_lt_succ N⟩).zero)
    (hexact : ∀ p (q : Fin N) (y : (D.obj p q.succ).Carrier),
      (∀ (hq' : q.val + 1 < N),
        (D.dv p ⟨q.val + 1, hq'⟩).toFun
          (castObj D rfl (Fin.ext rfl) y) =
        (D.obj p ⟨q.val + 2, Nat.succ_lt_succ hq'⟩).zero) →
      ∃ x : (D.obj p q.castSucc).Carrier, (D.dv p q).toFun x = y) :
    AbComplexAcyclic (totComplex D) := by
  intro n z hz
  have hind : ∀ m : Nat, m ≤ N + 1 →
      ∃ y : ((totComplex D).obj (n - 1)).Carrier,
        ∀ q : Fin (N + 1), N + 1 - m ≤ q.val →
          (((totComplex D).obj n).add z (((totComplex D).obj n).neg
            ((Int.sub_add_cancel n 1) ▸ ((totComplex D).d (n - 1)).toFun y))) q =
            (D.obj (n - (q.val : Int)) q).zero := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨((totComplex D).obj (n - 1)).zero, fun q hq => ?_⟩
      omega
    | succ k ih =>
      intro hk
      rcases ih (Nat.le_of_succ_le hk) with ⟨y₀, hy₀⟩
      let w : ((totComplex D).obj n).Carrier :=
        ((totComplex D).obj n).add z
          (((totComplex D).obj n).neg ((Int.sub_add_cancel n 1) ▸ ((totComplex D).d (n - 1)).toFun y₀))
      have hw_vanish : ∀ q : Fin (N + 1), N + 1 - k ≤ q.val →
          w q = (D.obj (n - (q.val : Int)) q).zero := hy₀
      have hdw : ((totComplex D).d n).toFun w = ((totComplex D).obj (n + 1)).zero := by
        dsimp only [w]
        rw [((totComplex D).d n).map_add, hz, ((totComplex D).obj (n + 1)).zero_add,
          abHom_map_neg]
        have hdd : ((totComplex D).d n).toFun
            ((Int.sub_add_cancel n 1) ▸ ((totComplex D).d (n - 1)).toFun y₀) =
            ((totComplex D).obj (n + 1)).zero := by
          have hgen : ∀ (a b : Int) (hab : a + 1 = b) (u : ((totComplex D).obj a).Carrier),
              ((totComplex D).d b).toFun (hab ▸ ((totComplex D).d a).toFun u) =
              ((totComplex D).obj (b + 1)).zero := by
            intro a b hab u; cases hab
            exact congrArg (fun m => m.toFun u) ((totComplex D).d_comp a)
          exact hgen (n - 1) n (Int.sub_add_cancel n 1) y₀
        rw [hdd, ab_neg_zero]
      let q₀ : Fin (N + 1) := ⟨N - k, by omega⟩
      by_cases hq0_zero : q₀.val = 0
      · have hw0 : w q₀ = (D.obj (n - (q₀.val : Int)) q₀).zero := by
          have hq0_eq : q₀ = ⟨0, Nat.zero_lt_succ N⟩ := Fin.ext hq0_zero
          have hinj_app : ∀ (r : Fin (N + 1)) (hr : r = ⟨0, Nat.zero_lt_succ N⟩),
              w r = (D.obj (n - (r.val : Int)) r).zero := by
            intro r hr; subst hr
            apply hinj (n - ((0 : Nat) : Int)) (w ⟨0, Nat.zero_lt_succ N⟩)
            intro hN
            let q1 : Fin (N + 1) := ⟨1, Nat.succ_lt_succ hN⟩
            have hdw1 := congrFun hdw q1
            dsimp only [totComplex, finProdAb] at hdw1
            have hq1_ne : q1.val ≠ 0 := by simp only [q1]; omega
            rw [dif_neg hq1_ne] at hdw1
            have hw1 : w q1 = (D.obj (n - (q1.val : Int)) q1).zero :=
              hw_vanish q1 (by simp only [q1, q₀] at hq0_zero ⊢; omega)
            rw [hw1, abHom_map_zero, castObj_zero, natSign_zero, (D.obj _ q1).zero_add] at hdw1
            have hgen : ∀ (r' : Fin N) (hr' : r' = ⟨0, hN⟩) (hr'_s : r'.succ = q1)
                (p₁ p₂ : Int) (hp : p₁ = p₂) (u : (D.obj p₁ r'.castSucc).Carrier),
                castObj D rfl hr'_s ((D.dv p₂ r').toFun (castObj D hp rfl u)) = (D.obj p₂ q1).zero →
                (D.dv p₁ ⟨0, hN⟩).toFun (hr' ▸ u) = (D.obj p₁ ⟨1, Nat.succ_lt_succ hN⟩).zero := by
              intro r' hr' hr'_s p₁ p₂ hp u hu
              cases hp; cases hr'; exact hu
            exact hgen ⟨q1.val - 1, by simp only [q1]; omega⟩
              (Fin.ext (by simp only [q1]))
              (Fin.ext (by simp only [Fin.val_succ, q1]))
              (n - ((0 : Nat) : Int)) (n + 1 - (q1.val : Int))
              (by simp only [q1]; omega) (w ⟨0, Nat.zero_lt_succ N⟩) hdw1
          exact hinj_app q₀ hq0_eq
        refine ⟨y₀, fun q hq => ?_⟩
        by_cases hgt : N + 1 - k ≤ q.val
        · exact hw_vanish q hgt
        · have heq : q = q₀ := Fin.ext (by simp only [q₀]; omega)
          rw [heq]; exact hw0
      · let q' : Fin N := ⟨q₀.val - 1, by simp only [q₀]; omega⟩
        have hq'_succ : q'.succ = q₀ := Fin.ext (by simp only [Fin.val_succ, q']; omega)
        have hdv_w : ∀ (hq' : q'.val + 1 < N),
            (D.dv (n - (q₀.val : Int)) ⟨q'.val + 1, hq'⟩).toFun
              (castObj D rfl (Fin.ext rfl) (castObj D rfl hq'_succ.symm (w q₀))) =
            (D.obj (n - (q₀.val : Int)) ⟨q'.val + 2, Nat.succ_lt_succ hq'⟩).zero := by
          intro hq'
          let q2 : Fin (N + 1) := ⟨q'.val + 2, Nat.succ_lt_succ hq'⟩
          have hdw2 := congrFun hdw q2
          dsimp only [totComplex, finProdAb] at hdw2
          have hq2_ne : q2.val ≠ 0 := by simp only [q2]; omega
          rw [dif_neg hq2_ne] at hdw2
          have hw2 : w q2 = (D.obj (n - (q2.val : Int)) q2).zero :=
            hw_vanish q2 (by simp only [q2, q', q₀] at hq0_zero ⊢; omega)
          rw [hw2, abHom_map_zero, castObj_zero, natSign_zero, (D.obj _ q2).zero_add] at hdw2
          have hq0_cast : q₀ = (⟨q2.val - 1, by simp only [q2]; omega⟩ : Fin N).castSucc :=
            Fin.ext (by simp only [Fin.val_castSucc, q2, q', q₀] at hq0_zero ⊢; omega)
          have hgen : ∀ (r : Fin N) (hr : r = ⟨q'.val + 1, hq'⟩) (hrs : r.succ = q2)
              (q₀' : Fin (N + 1)) (hq0' : q₀' = r.castSucc) (e1 : q'.succ = q₀')
              (p₁ p₂ : Int) (hp : p₁ = p₂)
              (u : (D.obj p₁ q₀').Carrier),
              castObj D rfl hrs ((D.dv p₂ r).toFun (castObj D hp hq0' u)) = (D.obj p₂ q2).zero →
              (D.dv p₁ ⟨q'.val + 1, hq'⟩).toFun
                (castObj D rfl (Fin.ext rfl) (castObj D rfl e1.symm u)) =
              (D.obj p₁ ⟨q'.val + 2, Nat.succ_lt_succ hq'⟩).zero := by
            intro r hr hrs q₀' hq0' e1 p₁ p₂ hp u hu
            cases hp; cases hr; cases hq0'; exact hu
          apply hgen ⟨q2.val - 1, by simp only [q2]; omega⟩
            (Fin.ext (by simp only [q2]; omega))
            (Fin.ext (by simp only [Fin.val_succ, q2]; omega))
            q₀ hq0_cast hq'_succ
            (n - (q₀.val : Int)) (n + 1 - (q2.val : Int))
            (by simp only [q2, q', q₀] at hq0_zero ⊢; omega)
            (w q₀)
          have hgen2 : ∀ (q₀' r₀ : Fin (N + 1)) (hr₀ : q₀' = r₀)
              (e : n - (q₀'.val : Int) = n + 1 - (q2.val : Int))
              (e' : n - (r₀.val : Int) = n + 1 - (q2.val : Int)),
              castObj D e hr₀ (w q₀') = castObj D e' rfl (w r₀) := by
            intro q₀' r₀ hr₀ e e'; cases hr₀; rfl
          rw [hgen2 q₀ (⟨q2.val - 1, by simp only [q2]; omega⟩ : Fin N).castSucc hq0_cast
            (by simp only [q2, q', q₀] at hq0_zero ⊢; omega) (by simp only [Fin.val_castSucc, q2]; omega)]
          exact hdw2
        rcases hexact (n - (q₀.val : Int)) q' (castObj D rfl hq'_succ.symm (w q₀)) hdv_w with ⟨x, hx⟩
        have hq'_val : q'.castSucc.val = q₀.val - 1 := by simp only [Fin.val_castSucc, q']
        let δ : ((totComplex D).obj (n - 1)).Carrier := fun q =>
          if hq : q = q'.castSucc then
            castObj D (by omega) hq.symm x
          else (D.obj (n - 1 - (q.val : Int)) q).zero
        refine ⟨((totComplex D).obj (n - 1)).add y₀ δ, fun q hq => ?_⟩
        have hw_new : ((totComplex D).obj n).add z
            (((totComplex D).obj n).neg
              ((Int.sub_add_cancel n 1) ▸ ((totComplex D).d (n - 1)).toFun
                (((totComplex D).obj (n - 1)).add y₀ δ))) =
            ((totComplex D).obj n).add w
              (((totComplex D).obj n).neg
                ((Int.sub_add_cancel n 1) ▸ ((totComplex D).d (n - 1)).toFun δ)) := by
          rw [((totComplex D).d (n - 1)).map_add]
          have hcast_a : ∀ {a b : Int} (hab : a = b) (u v : ((totComplex D).obj a).Carrier),
              hab ▸ ((totComplex D).obj a).add u v = ((totComplex D).obj b).add (hab ▸ u) (hab ▸ v) := by
            intro _ _ hab _ _; cases hab; rfl
          rw [hcast_a, ab_neg_add_dist, ← ((totComplex D).obj n).add_assoc]
        dsimp only
        rw [hw_new]
        dsimp only [totComplex, finProdAb]
        have hcast_fn : ∀ {a b : Int} (hab : a = b)
            (u : ∀ r : Fin (N + 1), (D.obj (a - (r.val : Int)) r).Carrier),
            ((hab ▸ u : ∀ r : Fin (N + 1), (D.obj (b - (r.val : Int)) r).Carrier) q) =
            castObj D (congrArg (fun t => t - (q.val : Int)) hab) rfl (u q) := by
          intro _ _ hab _; cases hab; rfl
        rw [hcast_fn (Int.sub_add_cancel n 1)]
        have hq_ne_q' : q ≠ q'.castSucc := by
          intro heq; have hv := congrArg Fin.val heq
          simp only [Fin.val_castSucc, q', q₀] at hv hq0_zero; omega
        have hq_ne_zero : q.val ≠ 0 := by simp only [q₀] at hq0_zero; omega
        rw [dif_neg hq_ne_zero]
        dsimp only [δ]
        rw [dif_neg hq_ne_q']
        rw [abHom_map_zero, castObj_zero, natSign_zero, (D.obj _ q).zero_add]
        by_cases hgt : N + 1 - k ≤ q.val
        · have hq_pred_ne : (⟨q.val - 1, by omega⟩ : Fin N).castSucc ≠ q'.castSucc := by
            intro heq; have hv := congrArg Fin.val heq
            simp only [Fin.val_castSucc, q', q₀] at hv hq0_zero; omega
          rw [dif_neg hq_pred_ne]
          rw [castObj_zero, abHom_map_zero, castObj_zero, castObj_zero, ab_neg_zero,
            hw_vanish q hgt, (D.obj _ q).zero_add]
        · have heq : q = q₀ := Fin.ext (by simp only [q₀]; omega)
          have hq_pred_eq : (⟨q.val - 1, by omega⟩ : Fin N).castSucc = q'.castSucc :=
            Fin.ext (by
              have hv : q.val = q₀.val := congrArg Fin.val heq
              simp only [Fin.val_castSucc, q']; omega)
          rw [dif_pos hq_pred_eq]
          have hq_val : q.val = q₀.val := congrArg Fin.val heq
          have hcancel :
              castObj D (congrArg (fun t => t - (q.val : Int)) (Int.sub_add_cancel n 1)) rfl
                (castObj D rfl (Fin.ext (by simp only [Fin.val_succ]; omega))
                  ((D.dv (n - 1 + 1 - (q.val : Int)) ⟨q.val - 1, by omega⟩).toFun
                    (castObj D (p₁ := n - 1 - ((⟨q.val - 1, by omega⟩ : Fin N).castSucc.val : Int)) (by have hpred : (⟨q.val - 1, by omega⟩ : Fin N).castSucc.val = q.val - 1 := rfl; omega) rfl
                      (castObj D (by have hpred : (⟨q.val - 1, by omega⟩ : Fin N).castSucc.val = q.val - 1 := rfl; omega) hq_pred_eq.symm x)))) = w q := by
            have hgen : ∀ (q_ : Fin (N + 1)) (r : Fin N) (hr : r = q') (hrs : r.succ = q_)
                (hrc : r.castSucc = q'.castSucc)
                (p₁ p₂ p₃ p₄ : Int) (e1 : p₁ = p₂) (e2 : p₂ = p₃) (e3 : p₃ = p₄) (e4 : p₁ = p₄)
                (x_ : (D.obj p₁ q'.castSucc).Carrier)
                (w_ : (D.obj p₄ q_).Carrier)
                (hw_eq : (D.dv p₁ q').toFun x_ = castObj D e4.symm (hr ▸ hrs.symm) w_),
                castObj D e3 rfl (castObj D rfl hrs
                  ((D.dv p₃ r).toFun (castObj D e2 rfl (castObj D e1 hrc.symm x_)))) = w_ := by
              intro q_ r hr hrs hrc p₁ p₂ p₃ p₄ e1 e2 e3 e4 x_ w_ hw_eq
              cases e1; cases e2; cases e3; cases hr; cases hrs
              exact hw_eq
            exact hgen q ⟨q.val - 1, by omega⟩
              (Fin.ext (by simp only [q']; omega))
              (Fin.ext (by simp only [Fin.val_succ]; omega))
              hq_pred_eq
              (n - (q₀.val : Int)) (n - 1 - ((⟨q.val - 1, by omega⟩ : Fin N).castSucc.val : Int))
              (n - 1 + 1 - (q.val : Int)) (n - (q.val : Int))
              (by omega) (by omega) (by omega) (by omega)
              x (w q)
              (by cases heq; exact hx)
          exact (congrArg (fun t => (D.obj (n - (q.val : Int)) q).add (w q) ((D.obj (n - (q.val : Int)) q).neg t)) hcancel).trans
            ((D.obj (n - (q.val : Int)) q).add_neg (w q))
  rcases hind (N + 1) (Nat.le_refl (N + 1)) with ⟨y, hy⟩
  refine ⟨y, ?_⟩
  have heq_zero : ((totComplex D).obj n).add z (((totComplex D).obj n).neg
      ((Int.sub_add_cancel n 1) ▸ ((totComplex D).d (n - 1)).toFun y)) = ((totComplex D).obj n).zero :=
    funext fun q => hy q (by omega)
  have h1 := congrArg (fun u => ((totComplex D).obj n).add u
      ((Int.sub_add_cancel n 1) ▸ ((totComplex D).d (n - 1)).toFun y)) heq_zero
  rw [((totComplex D).obj n).add_assoc, ab_neg_add, ab_add_zero,
    ((totComplex D).obj n).zero_add] at h1
  have hcast : ∀ {a b : Int} (hab : a = b) (u : ((totComplex D).obj a).Carrier) (v : ((totComplex D).obj b).Carrier),
      v = hab ▸ u → u = hab.symm ▸ v := by
    intro _ _ hab _ _ h; cases hab; exact h.symm
  exact hcast (Int.sub_add_cancel n 1) (((totComplex D).d (n - 1)).toFun y) z h1

/-! ### 3. Stalk Commutation Isomorphisms (Sheafification, Tensor, Direct Sum) -/

/-- Stalk of `sheafify P` at `x` is naturally isomorphic to `stalkAb P x`. -/
private def sheafifyStalkIso {X : TopSpace} (P : Presheaf X) (x : X.Pt) :
    AbIso (stalkAb (sheafify P).toPresheaf x) (stalkAb P x) where
  toHom := {
    toFun := Quot.lift (fun a => a.s.1 x a.hx) (by
      intro a b h
      rcases h with ⟨W, hxW, h1, h2, heq⟩
      exact congrArg (fun m => m.1 x hxW) heq)
    map_add a b := by
      induction a using Quot.ind with
      | _ pa => induction b using Quot.ind with
        | _ pb => rfl
  }
  invHom := {
    toFun := Quot.lift
      (fun a => (germ (sheafify P).toPresheaf x a.hx).toFun
        ⟨fun y hy => (germ P y hy).toFun a.s, fun y hy => ⟨a.U, hy, fun _ h => h, a.s, fun _ _ => rfl⟩⟩)
      (by
        intro a b h
        rcases h with ⟨W, hxW, h1, h2, heq⟩
        apply Quot.sound
        refine ⟨W, hxW, h1, h2, Subtype.ext (funext fun y => funext fun hy => ?_)⟩
        dsimp only [sheafify]
        exact (stalkAb_res_eq P y h1 hy a.s).trans
          ((congrArg (germ P y hy).toFun heq).trans (stalkAb_res_eq P y h2 hy b.s).symm))
    map_add a b := by
      induction a using Quot.ind with
      | _ pa => induction b using Quot.ind with
        | _ pb =>
          let W := openInter pa.U pb.U
          apply Quot.sound
          refine ⟨W, ⟨pa.hx, pb.hx⟩, fun _ h => h, fun _ h => h,
            Subtype.ext (funext fun y => funext fun hy => ?_)⟩
          dsimp only [sheafify, sheafifySec]
          rw [(germ P y hy).map_add,
            ← stalkAb_res_eq P y (show OpenLe W pa.U from fun _ h => h.1) hy pa.s,
            ← stalkAb_res_eq P y (show OpenLe W pb.U from fun _ h => h.2) hy pb.s]
  }
  left_inv a := by
    induction a using Quot.ind with
    | _ pa =>
      rcases pa.s.2 x pa.hx with ⟨V, hxV, hVU, t, ht⟩
      have hstep : (Quot.mk (StalkRel P x) ⟨V, hxV, t⟩ : (stalkAb P x).Carrier) = pa.s.1 x pa.hx :=
        (ht x hxV).symm
      change Quot.lift _ _ (pa.s.1 x pa.hx) = _
      rw [← hstep]
      apply Quot.sound
      refine ⟨V, hxV, fun _ h => h, hVU, Subtype.ext (funext fun y => funext fun hy => ?_)⟩
      dsimp only [sheafify]
      exact (ht y hy).symm
  right_inv b := by
    induction b using Quot.ind with
    | _ pb => rfl

private theorem sheafifyStalkIso_nat {X : TopSpace} {P Q : Presheaf X}
    (f : PresheafHom P Q) (x : X.Pt) (a : (stalkAb (sheafify P).toPresheaf x).Carrier) :
    (sheafifyStalkIso Q x).toHom.toFun ((stalkMap (sheafifyMap f) x).toFun a) =
    (stalkMap f x).toFun ((sheafifyStalkIso P x).toHom.toFun a) := by
  induction a using Quot.ind with
  | _ pa => rfl

private def tensorPresheafStalkToHom {X : TopSpace} (F G : Sheaf X) (x : X.Pt) :
    AbHom (stalkAb (tensorPresheaf F G) x)
      (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) where
    toFun := Quot.lift
      (fun a => (tensorAbMap (germ F.toPresheaf x a.hx) (germ G.toPresheaf x a.hx)).toFun a.s)
      (by
        intro a b h
        rcases h with ⟨W, hxW, h1, h2, heq⟩
        have hgerm : ∀ {H : Sheaf X} {U : OpenSet X} (hWU : OpenLe W U) (t : (H.sec U).Carrier),
            (germ H.toPresheaf x (hWU x hxW)).toFun t =
            (germ H.toPresheaf x hxW).toFun ((H.res hWU).toFun t) :=
          fun {H} _ hWU t => stalkAb_res_eq H.toPresheaf x hWU hxW t
        have hside : ∀ {U : OpenSet X} (hWU : OpenLe W U)
            (z : (tensorAb (F.sec U) (G.sec U)).Carrier),
            (tensorAbMap (germ F.toPresheaf x (hWU x hxW)) (germ G.toPresheaf x (hWU x hxW))).toFun z =
            (tensorAbMap (germ F.toPresheaf x hxW) (germ G.toPresheaf x hxW)).toFun
              ((tensorAbMap (F.res hWU) (G.res hWU)).toFun z) := by
          intro U hWU z
          induction z using Quot.ind with
          | _ l =>
            change Quot.mk (TensorRel _ _) (l.map _) = Quot.mk (TensorRel _ _) ((l.map _).map _)
            rw [List.map_map]
            congr 1
            apply List.map_congr_left
            intro p _
            dsimp only [Function.comp_apply]
            rw [hgerm hWU p.2.1, hgerm hWU p.2.2]
        exact (hside h1 a.s).trans ((congrArg _ heq).trans (hside h2 b.s).symm))
    map_add a b := by
      induction a using Quot.ind with
      | _ pa => induction b using Quot.ind with
        | _ pb =>
          let W := openInter pa.U pb.U
          have hxW : W.1 x := ⟨pa.hx, pb.hx⟩
          have hma := (tensorAbMap (germ F.toPresheaf x hxW) (germ G.toPresheaf x hxW)).map_add
            (((tensorPresheaf F G).res (show OpenLe W pa.U from fun _ h => h.1)).toFun pa.s)
            (((tensorPresheaf F G).res (show OpenLe W pb.U from fun _ h => h.2)).toFun pb.s)
          refine hma.trans ?_
          have hside : ∀ {U : OpenSet X} (hWU : OpenLe W U) (hxU : U.1 x)
              (z : ((tensorPresheaf F G).sec U).Carrier),
              (tensorAbMap (germ F.toPresheaf x hxW) (germ G.toPresheaf x hxW)).toFun
                (((tensorPresheaf F G).res hWU).toFun z) =
              (tensorAbMap (germ F.toPresheaf x hxU) (germ G.toPresheaf x hxU)).toFun z := by
            intro U hWU hxU z
            induction z using Quot.ind with
            | _ l =>
              change Quot.mk (TensorRel _ _) ((l.map _).map _) = Quot.mk (TensorRel _ _) (l.map _)
              rw [List.map_map]
              congr 1
              apply List.map_congr_left
              intro p _
              dsimp only [Function.comp_apply]
              rw [← stalkAb_res_eq F.toPresheaf x hWU hxW p.2.1,
                ← stalkAb_res_eq G.toPresheaf x hWU hxW p.2.2]
          have h1 : OpenLe W pa.U := fun _ h => h.1
          have h2 : OpenLe W pb.U := fun _ h => h.2
          rw [hside h1 pa.hx pa.s, hside h2 pb.hx pb.s]
private def tensorPresheafStalkInvHom {X : TopSpace} (F G : Sheaf X) (x : X.Pt) :
    AbHom (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x))
      (stalkAb (tensorPresheaf F G) x) :=
  let pureMap : Bool × (stalkAb F.toPresheaf x).Carrier × (stalkAb G.toPresheaf x).Carrier →
        (stalkAb (tensorPresheaf F G) x).Carrier := fun p =>
      Quot.lift (fun a =>
        Quot.lift (fun b =>
          let W := openInter a.U b.U
          Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨W, ⟨a.hx, b.hx⟩,
            Quot.mk (TensorRel (F.sec W) (G.sec W))
              [(p.1, (F.res (show OpenLe W a.U from fun _ h => h.1)).toFun a.s,
                (G.res (show OpenLe W b.U from fun _ h => h.2)).toFun b.s)]⟩)
          (by
            intro b₁ b₂ hb
            rcases hb with ⟨W₀, hx0, h1, h2, heq⟩
            let W := openInter a.U W₀
            apply Quot.sound
            refine ⟨W, ⟨a.hx, hx0⟩, fun y hy => ⟨hy.1, h1 y hy.2⟩, fun y hy => ⟨hy.1, h2 y hy.2⟩, ?_⟩
            dsimp only [tensorPresheaf, tensorAbMap]
            congr 1
            have ea1 := congrArg (fun m => m.toFun a.s)
              (F.res_comp (show OpenLe (openInter a.U b₁.U) a.U from fun _ h => h.1)
                (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩))
            have ea2 := congrArg (fun m => m.toFun a.s)
              (F.res_comp (show OpenLe (openInter a.U b₂.U) a.U from fun _ h => h.1)
                (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩))
            have eb1 := congrArg (fun m => m.toFun b₁.s)
              (G.res_comp (show OpenLe (openInter a.U b₁.U) b₁.U from fun _ h => h.2)
                (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩))
            have eb2 := congrArg (fun m => m.toFun b₂.s)
              (G.res_comp (show OpenLe (openInter a.U b₂.U) b₂.U from fun _ h => h.2)
                (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩))
            have eb1' := congrArg (fun m => m.toFun b₁.s)
              (G.res_comp h1 (show OpenLe W W₀ from fun _ h => h.2))
            have eb2' := congrArg (fun m => m.toFun b₂.s)
              (G.res_comp h2 (show OpenLe W W₀ from fun _ h => h.2))
            dsimp only [abComp] at ea1 ea2 eb1 eb2 eb1' eb2'
            have hA := ea1.trans ea2.symm
            have hB := eb1.trans (eb1'.symm.trans ((congrArg (G.res (show OpenLe W W₀ from fun _ h => h.2)).toFun heq).trans
              (eb2'.trans eb2.symm)))
            simp only [List.map_cons, List.map_nil, hA, hB])
          p.2.2)
        (by
          intro a₁ a₂ ha
          generalize p.2.2 = b_q
          induction b_q using Quot.ind with
          | _ b =>
            rcases ha with ⟨W₀, hx0, h1, h2, heq⟩
            let W := openInter W₀ b.U
            apply Quot.sound
            refine ⟨W, ⟨hx0, b.hx⟩, fun y hy => ⟨h1 y hy.1, hy.2⟩, fun y hy => ⟨h2 y hy.1, hy.2⟩, ?_⟩
            dsimp only [tensorPresheaf, tensorAbMap]
            congr 1
            have ea1 := congrArg (fun m => m.toFun a₁.s)
              (F.res_comp (show OpenLe (openInter a₁.U b.U) a₁.U from fun _ h => h.1)
                (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩))
            have ea2 := congrArg (fun m => m.toFun a₂.s)
              (F.res_comp (show OpenLe (openInter a₂.U b.U) a₂.U from fun _ h => h.1)
                (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩))
            have ea1' := congrArg (fun m => m.toFun a₁.s)
              (F.res_comp h1 (show OpenLe W W₀ from fun _ h => h.1))
            have ea2' := congrArg (fun m => m.toFun a₂.s)
              (F.res_comp h2 (show OpenLe W W₀ from fun _ h => h.1))
            have eb1 := congrArg (fun m => m.toFun b.s)
              (G.res_comp (show OpenLe (openInter a₁.U b.U) b.U from fun _ h => h.2)
                (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩))
            have eb2 := congrArg (fun m => m.toFun b.s)
              (G.res_comp (show OpenLe (openInter a₂.U b.U) b.U from fun _ h => h.2)
                (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩))
            dsimp only [abComp] at ea1 ea2 ea1' ea2' eb1 eb2
            have hA := ea1.trans (ea1'.symm.trans ((congrArg (F.res (show OpenLe W W₀ from fun _ h => h.1)).toFun heq).trans
              (ea2'.trans ea2.symm)))
            have hB := eb1.trans eb2.symm
            simp only [List.map_cons, List.map_nil, hA, hB])
        p.2.1
  let sumList : List (Bool × (stalkAb F.toPresheaf x).Carrier × (stalkAb G.toPresheaf x).Carrier) →
      (stalkAb (tensorPresheaf F G) x).Carrier :=
    fun l => l.foldr (fun p acc => (stalkAb (tensorPresheaf F G) x).add (pureMap p) acc)
      (stalkAb (tensorPresheaf F G) x).zero
  {
    toFun := Quot.lift sumList (by
      have hsum_app : ∀ l₁ l₂, sumList (l₁ ++ l₂) =
          (stalkAb (tensorPresheaf F G) x).add (sumList l₁) (sumList l₂) := by
        intro l₁ l₂
        induction l₁ with
        | nil => exact ((stalkAb (tensorPresheaf F G) x).zero_add _).symm
        | cons p xs ih =>
          change (stalkAb (tensorPresheaf F G) x).add (pureMap p) (sumList (xs ++ l₂)) =
            (stalkAb (tensorPresheaf F G) x).add
              ((stalkAb (tensorPresheaf F G) x).add (pureMap p) (sumList xs)) (sumList l₂)
          rw [ih, (stalkAb (tensorPresheaf F G) x).add_assoc]
      intro l₁ l₂ h
      induction h with
      | refl _ => rfl
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ih1.trans ih2
      | app _ _ ih1 ih2 => rw [hsum_app, hsum_app, ih1, ih2]
      | comm xs ys => rw [hsum_app, hsum_app, (stalkAb (tensorPresheaf F G) x).add_comm]
      | cancel s a b =>
        dsimp only [sumList, List.foldr_cons, List.foldr_nil]
        rw [ab_add_zero]
        induction a using Quot.ind with
        | _ pa => induction b using Quot.ind with
          | _ pb =>
            let W := openInter pa.U pb.U
            apply Quot.sound
            refine ⟨W, ⟨pa.hx, pb.hx⟩, fun _ h => ⟨h, h⟩, fun _ _ => trivial, ?_⟩
            change Quot.mk (TensorRel (F.sec W) (G.sec W)) _ = Quot.mk (TensorRel (F.sec W) (G.sec W)) _
            apply Quot.sound
            simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append]
            exact TensorRel.cancel s _ _
      | add_left s a₁ a₂ b =>
        dsimp only [sumList, List.foldr_cons, List.foldr_nil]
        rw [ab_add_zero, ab_add_zero]
        induction a₁ using Quot.ind with
        | _ pa₁ => induction a₂ using Quot.ind with
          | _ pa₂ => induction b using Quot.ind with
            | _ pb =>
              let W := openInter (openInter pa₁.U pa₂.U) pb.U
              apply Quot.sound
              refine ⟨W, ⟨⟨pa₁.hx, pa₂.hx⟩, pb.hx⟩,
                fun _ h => h,
                fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩, ?_⟩
              dsimp only [tensorPresheaf, tensorAbMap, tensorAb]
              have hF1 : (F.res (show OpenLe W W from fun _ h => h)).toFun
                  ((F.res (show OpenLe W (openInter pa₁.U pa₂.U) from fun _ h => h.1)).toFun
                    ((F.res (show OpenLe (openInter pa₁.U pa₂.U) pa₁.U from fun _ h => h.1)).toFun pa₁.s)) =
                  (F.res (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                    from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩)).toFun
                    ((F.res (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₁.U pb.U)
                      from fun _ h => h.1)).toFun
                      ((F.res (show OpenLe (openInter pa₁.U pb.U) pa₁.U from fun _ h => h.1)).toFun pa₁.s)) := by
                have e1 : ∀ t, (F.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (F.res_id W)
                have e2 := congrArg (fun m => m.toFun pa₁.s)
                  (F.res_comp (show OpenLe (openInter pa₁.U pa₂.U) pa₁.U from fun _ h => h.1)
                    (show OpenLe W (openInter pa₁.U pa₂.U) from fun _ h => h.1))
                have e3 := congrArg (fun m => m.toFun pa₁.s)
                  (F.res_comp (show OpenLe (openInter pa₁.U pb.U) pa₁.U from fun _ h => h.1)
                    (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₁.U pb.U) from fun _ h => h.1))
                have e4 := congrArg (fun m => m.toFun pa₁.s)
                  (F.res_comp (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) pa₁.U from fun _ h => h.1.1)
                    (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                      from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩))
                dsimp only [abComp, abId] at e1 e2 e3 e4
                rw [e1, e2, e3, e4]
              have hF2 : (F.res (show OpenLe W W from fun _ h => h)).toFun
                  ((F.res (show OpenLe W (openInter pa₁.U pa₂.U) from fun _ h => h.1)).toFun
                    ((F.res (show OpenLe (openInter pa₁.U pa₂.U) pa₂.U from fun _ h => h.2)).toFun pa₂.s)) =
                  (F.res (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                    from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩)).toFun
                    ((F.res (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₂.U pb.U)
                      from fun _ h => h.2)).toFun
                      ((F.res (show OpenLe (openInter pa₂.U pb.U) pa₂.U from fun _ h => h.1)).toFun pa₂.s)) := by
                have e1 : ∀ t, (F.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (F.res_id W)
                have e2 := congrArg (fun m => m.toFun pa₂.s)
                  (F.res_comp (show OpenLe (openInter pa₁.U pa₂.U) pa₂.U from fun _ h => h.2)
                    (show OpenLe W (openInter pa₁.U pa₂.U) from fun _ h => h.1))
                have e3 := congrArg (fun m => m.toFun pa₂.s)
                  (F.res_comp (show OpenLe (openInter pa₂.U pb.U) pa₂.U from fun _ h => h.1)
                    (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₂.U pb.U) from fun _ h => h.2))
                have e4 := congrArg (fun m => m.toFun pa₂.s)
                  (F.res_comp (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) pa₂.U from fun _ h => h.2.1)
                    (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                      from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩))
                dsimp only [abComp, abId] at e1 e2 e3 e4
                rw [e1, e2, e3, e4]
              have hG1 : (G.res (show OpenLe W W from fun _ h => h)).toFun
                  ((G.res (show OpenLe W pb.U from fun _ h => h.2)).toFun pb.s) =
                  (G.res (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                    from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩)).toFun
                    ((G.res (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₁.U pb.U)
                      from fun _ h => h.1)).toFun
                      ((G.res (show OpenLe (openInter pa₁.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s)) := by
                have e1 : ∀ t, (G.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (G.res_id W)
                have e3 := congrArg (fun m => m.toFun pb.s)
                  (G.res_comp (show OpenLe (openInter pa₁.U pb.U) pb.U from fun _ h => h.2)
                    (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₁.U pb.U) from fun _ h => h.1))
                have e4 := congrArg (fun m => m.toFun pb.s)
                  (G.res_comp (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) pb.U from fun _ h => h.1.2)
                    (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                      from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩))
                dsimp only [abComp, abId] at e1 e3 e4
                rw [e1, e3, e4]
              have hG2 : (G.res (show OpenLe W W from fun _ h => h)).toFun
                  ((G.res (show OpenLe W pb.U from fun _ h => h.2)).toFun pb.s) =
                  (G.res (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                    from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩)).toFun
                    ((G.res (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₂.U pb.U)
                      from fun _ h => h.2)).toFun
                      ((G.res (show OpenLe (openInter pa₂.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s)) := by
                have e1 : ∀ t, (G.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (G.res_id W)
                have e3 := congrArg (fun m => m.toFun pb.s)
                  (G.res_comp (show OpenLe (openInter pa₂.U pb.U) pb.U from fun _ h => h.2)
                    (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₂.U pb.U) from fun _ h => h.2))
                have e4 := congrArg (fun m => m.toFun pb.s)
                  (G.res_comp (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) pb.U from fun _ h => h.2.2)
                    (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                      from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩))
                dsimp only [abComp, abId] at e1 e3 e4
                rw [e1, e3, e4]
              change Quot.mk (TensorRel (F.sec W) (G.sec W)) _ = Quot.mk (TensorRel (F.sec W) (G.sec W)) _
              apply Quot.sound
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                AbHom.map_add, hF1, hF2]
              rw [hG1]
              have hG12 : (G.res (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                  from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩)).toFun
                  ((G.res (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₂.U pb.U)
                    from fun _ h => h.2)).toFun
                    ((G.res (show OpenLe (openInter pa₂.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s)) =
                  (G.res (show OpenLe W (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U))
                    from fun _ h => ⟨⟨h.1.1, h.2⟩, ⟨h.1.2, h.2⟩⟩)).toFun
                  ((G.res (show OpenLe (openInter (openInter pa₁.U pb.U) (openInter pa₂.U pb.U)) (openInter pa₁.U pb.U)
                    from fun _ h => h.1)).toFun
                    ((G.res (show OpenLe (openInter pa₁.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s)) :=
                hG2.symm.trans hG1
              rw [hG12]
              exact TensorRel.add_left s _ _ _
      | add_right s a b₁ b₂ =>
        dsimp only [sumList, List.foldr_cons, List.foldr_nil]
        rw [ab_add_zero, ab_add_zero]
        induction a using Quot.ind with
        | _ pa => induction b₁ using Quot.ind with
          | _ pb₁ => induction b₂ using Quot.ind with
            | _ pb₂ =>
              let W := openInter pa.U (openInter pb₁.U pb₂.U)
              apply Quot.sound
              refine ⟨W, ⟨pa.hx, ⟨pb₁.hx, pb₂.hx⟩⟩,
                fun _ h => h,
                fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩, ?_⟩
              dsimp only [tensorPresheaf, tensorAbMap, tensorAb]
              have hF1 : (F.res (show OpenLe W W from fun _ h => h)).toFun
                  ((F.res (show OpenLe W pa.U from fun _ h => h.1)).toFun pa.s) =
                  (F.res (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                    from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩)).toFun
                    ((F.res (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₁.U)
                      from fun _ h => h.1)).toFun
                      ((F.res (show OpenLe (openInter pa.U pb₁.U) pa.U from fun _ h => h.1)).toFun pa.s)) := by
                have e1 : ∀ t, (F.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (F.res_id W)
                have e3 := congrArg (fun m => m.toFun pa.s)
                  (F.res_comp (show OpenLe (openInter pa.U pb₁.U) pa.U from fun _ h => h.1)
                    (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₁.U) from fun _ h => h.1))
                have e4 := congrArg (fun m => m.toFun pa.s)
                  (F.res_comp (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) pa.U from fun _ h => h.1.1)
                    (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                      from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩))
                dsimp only [abComp, abId] at e1 e3 e4
                rw [e1, e3, e4]
              have hF2 : (F.res (show OpenLe W W from fun _ h => h)).toFun
                  ((F.res (show OpenLe W pa.U from fun _ h => h.1)).toFun pa.s) =
                  (F.res (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                    from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩)).toFun
                    ((F.res (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₂.U)
                      from fun _ h => h.2)).toFun
                      ((F.res (show OpenLe (openInter pa.U pb₂.U) pa.U from fun _ h => h.1)).toFun pa.s)) := by
                have e1 : ∀ t, (F.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (F.res_id W)
                have e3 := congrArg (fun m => m.toFun pa.s)
                  (F.res_comp (show OpenLe (openInter pa.U pb₂.U) pa.U from fun _ h => h.1)
                    (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₂.U) from fun _ h => h.2))
                have e4 := congrArg (fun m => m.toFun pa.s)
                  (F.res_comp (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) pa.U from fun _ h => h.2.1)
                    (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                      from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩))
                dsimp only [abComp, abId] at e1 e3 e4
                rw [e1, e3, e4]
              have hG1 : (G.res (show OpenLe W W from fun _ h => h)).toFun
                  ((G.res (show OpenLe W (openInter pb₁.U pb₂.U) from fun _ h => h.2)).toFun
                    ((G.res (show OpenLe (openInter pb₁.U pb₂.U) pb₁.U from fun _ h => h.1)).toFun pb₁.s)) =
                  (G.res (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                    from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩)).toFun
                    ((G.res (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₁.U)
                      from fun _ h => h.1)).toFun
                      ((G.res (show OpenLe (openInter pa.U pb₁.U) pb₁.U from fun _ h => h.2)).toFun pb₁.s)) := by
                have e1 : ∀ t, (G.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (G.res_id W)
                have e2 := congrArg (fun m => m.toFun pb₁.s)
                  (G.res_comp (show OpenLe (openInter pb₁.U pb₂.U) pb₁.U from fun _ h => h.1)
                    (show OpenLe W (openInter pb₁.U pb₂.U) from fun _ h => h.2))
                have e3 := congrArg (fun m => m.toFun pb₁.s)
                  (G.res_comp (show OpenLe (openInter pa.U pb₁.U) pb₁.U from fun _ h => h.2)
                    (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₁.U) from fun _ h => h.1))
                have e4 := congrArg (fun m => m.toFun pb₁.s)
                  (G.res_comp (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) pb₁.U from fun _ h => h.1.2)
                    (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                      from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩))
                dsimp only [abComp, abId] at e1 e2 e3 e4
                rw [e1, e2, e3, e4]
              have hG2 : (G.res (show OpenLe W W from fun _ h => h)).toFun
                  ((G.res (show OpenLe W (openInter pb₁.U pb₂.U) from fun _ h => h.2)).toFun
                    ((G.res (show OpenLe (openInter pb₁.U pb₂.U) pb₂.U from fun _ h => h.2)).toFun pb₂.s)) =
                  (G.res (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                    from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩)).toFun
                    ((G.res (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₂.U)
                      from fun _ h => h.2)).toFun
                      ((G.res (show OpenLe (openInter pa.U pb₂.U) pb₂.U from fun _ h => h.2)).toFun pb₂.s)) := by
                have e1 : ∀ t, (G.res (show OpenLe W W from fun _ h => h)).toFun t = t := fun t => congrArg (fun m => m.toFun t) (G.res_id W)
                have e2 := congrArg (fun m => m.toFun pb₂.s)
                  (G.res_comp (show OpenLe (openInter pb₁.U pb₂.U) pb₂.U from fun _ h => h.2)
                    (show OpenLe W (openInter pb₁.U pb₂.U) from fun _ h => h.2))
                have e3 := congrArg (fun m => m.toFun pb₂.s)
                  (G.res_comp (show OpenLe (openInter pa.U pb₂.U) pb₂.U from fun _ h => h.2)
                    (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₂.U) from fun _ h => h.2))
                have e4 := congrArg (fun m => m.toFun pb₂.s)
                  (G.res_comp (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) pb₂.U from fun _ h => h.2.2)
                    (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                      from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩))
                dsimp only [abComp, abId] at e1 e2 e3 e4
                rw [e1, e2, e3, e4]
              change Quot.mk (TensorRel (F.sec W) (G.sec W)) _ = Quot.mk (TensorRel (F.sec W) (G.sec W)) _
              apply Quot.sound
              simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                AbHom.map_add, hG1, hG2]
              rw [hF1]
              have hF12 : (F.res (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                  from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩)).toFun
                  ((F.res (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₂.U)
                    from fun _ h => h.2)).toFun
                    ((F.res (show OpenLe (openInter pa.U pb₂.U) pa.U from fun _ h => h.1)).toFun pa.s)) =
                  (F.res (show OpenLe W (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U))
                    from fun _ h => ⟨⟨h.1, h.2.1⟩, ⟨h.1, h.2.2⟩⟩)).toFun
                  ((F.res (show OpenLe (openInter (openInter pa.U pb₁.U) (openInter pa.U pb₂.U)) (openInter pa.U pb₁.U)
                    from fun _ h => h.1)).toFun
                    ((F.res (show OpenLe (openInter pa.U pb₁.U) pa.U from fun _ h => h.1)).toFun pa.s)) :=
                hF2.symm.trans hF1
              rw [hF12]
              exact TensorRel.add_right s _ _ _
      | neg_left s a b =>
        dsimp only [sumList, List.foldr_cons, List.foldr_nil]
        rw [ab_add_zero, ab_add_zero]
        induction a using Quot.ind with
        | _ pa => induction b using Quot.ind with
          | _ pb =>
            let W := openInter pa.U pb.U
            apply Quot.sound
            refine ⟨W, ⟨pa.hx, pb.hx⟩, fun _ h => h, fun _ h => h, ?_⟩
            dsimp only [tensorPresheaf, tensorAbMap]
            simp only [List.map_cons, List.map_nil, abHom_map_neg]
            exact Quot.sound (TensorRel.neg_left s _ _)
      | neg_right s a b =>
        dsimp only [sumList, List.foldr_cons, List.foldr_nil]
        rw [ab_add_zero, ab_add_zero]
        induction a using Quot.ind with
        | _ pa => induction b using Quot.ind with
          | _ pb =>
            let W := openInter pa.U pb.U
            apply Quot.sound
            refine ⟨W, ⟨pa.hx, pb.hx⟩, fun _ h => h, fun _ h => h, ?_⟩
            dsimp only [tensorPresheaf, tensorAbMap]
            simp only [List.map_cons, List.map_nil, abHom_map_neg]
            exact Quot.sound (TensorRel.neg_right s _ _)
      | zero_left s b =>
        dsimp only [sumList, List.foldr_cons, List.foldr_nil]
        rw [ab_add_zero]
        induction b using Quot.ind with
        | _ pb =>
          let W := openInter ⟨fun _ => True, X.isOpen_univ⟩ pb.U
          apply Quot.sound
          refine ⟨W, ⟨trivial, pb.hx⟩, fun _ h => h, fun _ _ => trivial, ?_⟩
          dsimp only [tensorPresheaf, tensorAbMap]
          simp only [List.map_cons, List.map_nil, abHom_map_zero]
          exact Quot.sound (TensorRel.zero_left s _)
      | zero_right s a =>
        dsimp only [sumList, List.foldr_cons, List.foldr_nil]
        rw [ab_add_zero]
        induction a using Quot.ind with
        | _ pa =>
          let W := openInter pa.U ⟨fun _ => True, X.isOpen_univ⟩
          apply Quot.sound
          refine ⟨W, ⟨pa.hx, trivial⟩, fun _ h => h, fun _ _ => trivial, ?_⟩
          dsimp only [tensorPresheaf, tensorAbMap]
          simp only [List.map_cons, List.map_nil, abHom_map_zero]
          exact Quot.sound (TensorRel.zero_right s _)
    )
    map_add a b := by
      have hsum_app : ∀ l₁ l₂, sumList (l₁ ++ l₂) =
          (stalkAb (tensorPresheaf F G) x).add (sumList l₁) (sumList l₂) := by
        intro l₁ l₂
        induction l₁ with
        | nil => exact ((stalkAb (tensorPresheaf F G) x).zero_add _).symm
        | cons p xs ih =>
          change (stalkAb (tensorPresheaf F G) x).add (pureMap p) (sumList (xs ++ l₂)) =
            (stalkAb (tensorPresheaf F G) x).add
              ((stalkAb (tensorPresheaf F G) x).add (pureMap p) (sumList xs)) (sumList l₂)
          rw [ih, (stalkAb (tensorPresheaf F G) x).add_assoc]
      induction a using Quot.ind with
      | _ l₁ => induction b using Quot.ind with
        | _ l₂ => exact hsum_app l₁ l₂
  }
private theorem tensorPresheafStalkInvHom_singleton {X : TopSpace} (F G : Sheaf X) (x : X.Pt)
    (s : Bool) (pa : GermRep F.toPresheaf x) (pb : GermRep G.toPresheaf x) :
    (tensorPresheafStalkInvHom F G x).toFun
      (Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x))
        [(s, Quot.mk (StalkRel F.toPresheaf x) pa, Quot.mk (StalkRel G.toPresheaf x) pb)]) =
    Quot.mk (StalkRel (tensorPresheaf F G) x)
      ⟨openInter pa.U pb.U, ⟨pa.hx, pb.hx⟩,
        Quot.mk (TensorRel (F.sec (openInter pa.U pb.U)) (G.sec (openInter pa.U pb.U)))
          [(s, (F.res (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1)).toFun pa.s,
            (G.res (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s)]⟩ := by
  unfold tensorPresheafStalkInvHom
  dsimp only [List.foldr_cons, List.foldr_nil]
  exact ab_add_zero (stalkAb (tensorPresheaf F G) x) _

/-- Stalk of `tensorPresheaf F G` at `x` is naturally isomorphic to `F_x ⊗_ℤ G_x`. -/
private def tensorPresheafStalkIso {X : TopSpace} (F G : Sheaf X) (x : X.Pt) :
    AbIso (stalkAb (tensorPresheaf F G) x)
      (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) where
  toHom := tensorPresheafStalkToHom F G x
  invHom := tensorPresheafStalkInvHom F G x
  left_inv a := by
    induction a using Quot.ind with
    | _ pa =>
      rcases pa with ⟨U, hx, z⟩
      induction z using Quot.ind with
      | _ l =>
        induction l with
        | nil =>
          have h0 : (tensorPresheafStalkToHom F G x).toFun
              (Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) []⟩) =
              (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)).zero := rfl
          change (tensorPresheafStalkInvHom F G x).toFun _ = _
          rw [h0, abHom_map_zero]
          apply Quot.sound
          refine ⟨U, hx, fun _ _ => trivial, fun _ h => h, rfl⟩
        | cons p xs ih =>
          rcases p with ⟨s, a0, b0⟩
          have hcons : Quot.mk (StalkRel (tensorPresheaf F G) x)
                ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) ((s, a0, b0) :: xs)⟩ =
              (stalkAb (tensorPresheaf F G) x).add
                (Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) [(s, a0, b0)]⟩)
                (Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) xs⟩) :=
            (germ (tensorPresheaf F G) x hx).map_add
              (Quot.mk (TensorRel (F.sec U) (G.sec U)) [(s, a0, b0)])
              (Quot.mk (TensorRel (F.sec U) (G.sec U)) xs)
          change (tensorPresheafStalkInvHom F G x).toFun
              ((tensorPresheafStalkToHom F G x).toFun
                (Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) ((s, a0, b0) :: xs)⟩)) =
            Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) ((s, a0, b0) :: xs)⟩
          rw [hcons]
          have h1 := (tensorPresheafStalkToHom F G x).map_add
            (Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) [(s, a0, b0)]⟩)
            (Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) xs⟩)
          rw [h1, (tensorPresheafStalkInvHom F G x).map_add, ih]
          apply congrArg (fun t => (stalkAb (tensorPresheaf F G) x).add t _)
          have hto1 : (tensorPresheafStalkToHom F G x).toFun
              (Quot.mk (StalkRel (tensorPresheaf F G) x) ⟨U, hx, Quot.mk (TensorRel (F.sec U) (G.sec U)) [(s, a0, b0)]⟩) =
              Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x))
                [(s, Quot.mk (StalkRel F.toPresheaf x) ⟨U, hx, a0⟩, Quot.mk (StalkRel G.toPresheaf x) ⟨U, hx, b0⟩)] := rfl
          rw [hto1, tensorPresheafStalkInvHom_singleton]
          apply Quot.sound
          refine ⟨U, hx, fun _ h => ⟨h, h⟩, fun _ h => h, ?_⟩
          dsimp only [tensorPresheaf, tensorAbMap]
          have eF := congrArg (fun m => m.toFun a0)
            (F.res_comp (show OpenLe (openInter U U) U from fun _ h => h.1)
              (show OpenLe U (openInter U U) from fun _ h => ⟨h, h⟩))
          have eG := congrArg (fun m => m.toFun b0)
            (G.res_comp (show OpenLe (openInter U U) U from fun _ h => h.2)
              (show OpenLe U (openInter U U) from fun _ h => ⟨h, h⟩))
          dsimp only [abComp] at eF eG
          have eFid := congrArg (fun m => m.toFun a0) (F.res_id U)
          have eGid := congrArg (fun m => m.toFun b0) (G.res_id U)
          dsimp only [abId] at eFid eGid
          simp only [List.map_cons, List.map_nil, eF, eG, eFid, eGid]; rfl
  right_inv b := by
    induction b using Quot.ind with
    | _ l =>
      induction l with
      | nil =>
        change (tensorPresheafStalkToHom F G x).toFun ((tensorPresheafStalkInvHom F G x).toFun
          (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)).zero) = _
        rw [abHom_map_zero, abHom_map_zero]; rfl
      | cons p xs ih =>
        rcases p with ⟨s, a, b⟩
        have hcons : Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) ((s, a, b) :: xs) =
            (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)).add
              (Quot.mk (TensorRel _ _) [(s, a, b)])
              (Quot.mk (TensorRel _ _) xs) := rfl
        change (tensorPresheafStalkToHom F G x).toFun
            ((tensorPresheafStalkInvHom F G x).toFun
              (Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) ((s, a, b) :: xs))) =
          Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) ((s, a, b) :: xs)
        rw [hcons]
        have h1 := (tensorPresheafStalkInvHom F G x).map_add
          (Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) [(s, a, b)])
          (Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) xs)
        rw [h1, (tensorPresheafStalkToHom F G x).map_add, ih]
        apply congrArg (fun t => (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)).add t _)
        induction a using Quot.ind with
        | _ pa => induction b using Quot.ind with
          | _ pb =>
            rw [tensorPresheafStalkInvHom_singleton]
            have hxW : (openInter pa.U pb.U).1 x := ⟨pa.hx, pb.hx⟩
            have h1 : OpenLe (openInter pa.U pb.U) pa.U := fun _ h => h.1
            have h2 : OpenLe (openInter pa.U pb.U) pb.U := fun _ h => h.2
            change Quot.mk (TensorRel (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x))
              [(s, (germ F.toPresheaf x hxW).toFun ((F.res h1).toFun pa.s),
                (germ G.toPresheaf x hxW).toFun ((G.res h2).toFun pb.s))] = _
            rw [← stalkAb_res_eq F.toPresheaf x h1 hxW pa.s,
              ← stalkAb_res_eq G.toPresheaf x h2 hxW pb.s]
            rfl

/-- Composed isomorphism `stalkAb (sheafTensor F G) x ≅ F_x ⊗_ℤ G_x`. -/
private def stalkTensorIso {X : TopSpace} (F G : Sheaf X) (x : X.Pt) :
    AbIso (stalkAb (sheafTensor F G).toPresheaf x)
      (tensorAb (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) where
  toHom := abComp (tensorPresheafStalkIso F G x).toHom (sheafifyStalkIso (tensorPresheaf F G) x).toHom
  invHom := abComp (sheafifyStalkIso (tensorPresheaf F G) x).invHom (tensorPresheafStalkIso F G x).invHom
  left_inv a := by
    dsimp only [abComp]
    rw [(tensorPresheafStalkIso F G x).left_inv]
    exact (sheafifyStalkIso (tensorPresheaf F G) x).left_inv a
  right_inv b := by
    dsimp only [abComp]
    rw [(sheafifyStalkIso (tensorPresheaf F G) x).right_inv, (tensorPresheafStalkIso F G x).right_inv]

private theorem stalkTensorIso_nat {X : TopSpace} {F₁ F₂ G₁ G₂ : Sheaf X}
    (f : SheafHom F₁ F₂) (g : SheafHom G₁ G₂) (x : X.Pt)
    (a : (stalkAb (sheafTensor F₁ G₁).toPresheaf x).Carrier) :
    (stalkTensorIso F₂ G₂ x).toHom.toFun ((stalkMap (sheafTensorMap f g) x).toFun a) =
    (tensorAbMap (stalkMap f x) (stalkMap g x)).toFun ((stalkTensorIso F₁ G₁ x).toHom.toFun a) := by
  dsimp only [stalkTensorIso, abComp, sheafTensorMap]
  have h1 := sheafifyStalkIso_nat
    (⟨fun U => tensorAbMap (f.app U) (g.app U), fun h => by
      apply abHom_ext; intro z
      induction z using Quot.ind with
      | _ l =>
        change Quot.mk (TensorRel _ _) ((l.map _).map _) = Quot.mk (TensorRel _ _) ((l.map _).map _)
        rw [List.map_map, List.map_map]; congr 1; apply List.map_congr_left; intro p _
        dsimp only [Function.comp_apply]
        have hf := congrArg (fun m => m.toFun p.2.1) (f.nat h)
        have hg := congrArg (fun m => m.toFun p.2.2) (g.nat h)
        dsimp only [abComp] at hf hg; rw [hf, hg]⟩ :
      PresheafHom (tensorPresheaf F₁ G₁) (tensorPresheaf F₂ G₂)) x a
  refine (congrArg (tensorPresheafStalkIso F₂ G₂ x).toHom.toFun h1).trans ?_
  generalize (sheafifyStalkIso (tensorPresheaf F₁ G₁) x).toHom.toFun a = u
  induction u using Quot.ind with
  | _ pu =>
    rcases pu with ⟨U, hx, z⟩
    induction z using Quot.ind with
    | _ l =>
      change Quot.mk (TensorRel _ _) ((l.map _).map _) = Quot.mk (TensorRel _ _) ((l.map _).map _)
      rw [List.map_map, List.map_map]
      rfl

/-- Finite intersection of open neighborhoods containing `x`. -/
private def openFinInter {X : TopSpace} (x : X.Pt) :
    (l : List (Σ U : OpenSet X, PLift (U.1 x))) → Σ W : OpenSet X, PLift (W.1 x)
  | [] => ⟨⟨fun _ => True, X.isOpen_univ⟩, ⟨trivial⟩⟩
  | p :: xs =>
    let r := openFinInter x xs
    ⟨openInter p.1 r.1, ⟨⟨p.2.1, r.2.1⟩⟩⟩

private theorem openFinInter_le {X : TopSpace} (x : X.Pt)
    (l : List (Σ U : OpenSet X, PLift (U.1 x)))
    (p : Σ U : OpenSet X, PLift (U.1 x)) (hp : p ∈ l) :
    OpenLe (openFinInter x l).1 p.1 := by
  induction l with
  | nil => cases hp
  | cons q xs ih =>
    cases hp with
    | head => exact fun _ h => h.1
    | tail _ hmem => exact fun y hy => ih hmem y hy.2

private def directSumPresheafStalkToHom {X : TopSpace} (I : Type) (F : I → Sheaf X) (x : X.Pt) :
    AbHom (stalkAb (directSumPresheaf I F) x)
      (directSumAb I fun i => stalkAb (F i).toPresheaf x) where
  toFun := Quot.lift
    (fun a => ⟨fun i => (germ (F i).toPresheaf x a.hx).toFun (a.s.1 i), by
      rcases a.s.2 with ⟨l, hl⟩
      refine ⟨l, fun i hi => ?_⟩
      dsimp only
      rw [hl i hi, abHom_map_zero]⟩)
    (by
      intro a b h
      rcases h with ⟨W, hxW, h1, h2, heq⟩
      apply Subtype.ext; funext i
      dsimp only
      have hi := congrArg (fun m => m.1 i) heq
      dsimp only [directSumPresheaf] at hi
      exact (stalkAb_res_eq (F i).toPresheaf x h1 hxW (a.s.1 i)).trans
        ((congrArg (germ (F i).toPresheaf x hxW).toFun hi).trans
          (stalkAb_res_eq (F i).toPresheaf x h2 hxW (b.s.1 i)).symm))
  map_add a b := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb =>
        apply Subtype.ext; funext i
        change (germ (F i).toPresheaf x (show (openInter pa.U pb.U).1 x from ⟨pa.hx, pb.hx⟩)).toFun
          (((F i).sec (openInter pa.U pb.U)).add
            (((F i).res (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1)).toFun (pa.s.1 i))
            (((F i).res (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2)).toFun (pb.s.1 i))) = _
        rw [(germ (F i).toPresheaf x (show (openInter pa.U pb.U).1 x from ⟨pa.hx, pb.hx⟩)).map_add,
          ← stalkAb_res_eq (F i).toPresheaf x (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1) ⟨pa.hx, pb.hx⟩ (pa.s.1 i),
          ← stalkAb_res_eq (F i).toPresheaf x (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2) ⟨pa.hx, pb.hx⟩ (pb.s.1 i)]
        rfl

private theorem directSumPresheafStalkToHom_inj {X : TopSpace} (I : Type) (F : I → Sheaf X) (x : X.Pt)
    (a b : (stalkAb (directSumPresheaf I F) x).Carrier)
    (hab : (directSumPresheafStalkToHom I F x).toFun a = (directSumPresheafStalkToHom I F x).toFun b) :
    a = b := by
  induction a using Quot.ind with
  | _ pa => induction b using Quot.ind with
    | _ pb =>
      rcases pa.s.2 with ⟨l₁, hl₁⟩
      rcases pb.s.2 with ⟨l₂, hl₂⟩
      have hstalk : ∀ i : I, StalkRel (F i).toPresheaf x ⟨pa.U, pa.hx, pa.s.1 i⟩ ⟨pb.U, pb.hx, pb.s.1 i⟩ :=
        fun i => (stalkAb_eq_iff (F i).toPresheaf x _ _).mp (congrArg (fun m => m.1 i) hab)
      let l := l₁ ++ l₂
      let W_i : ∀ i : I, Σ W : OpenSet X, PLift (W.1 x) := fun i =>
        ⟨Classical.choose (hstalk i), ⟨Classical.choose (Classical.choose_spec (hstalk i))⟩⟩
      let opens : List (Σ U : OpenSet X, PLift (U.1 x)) :=
        ⟨pa.U, ⟨pa.hx⟩⟩ :: ⟨pb.U, ⟨pb.hx⟩⟩ :: l.map W_i
      let Wpair := openFinInter x opens
      apply Quot.sound
      refine ⟨Wpair.1, Wpair.2.1,
        openFinInter_le x opens ⟨pa.U, ⟨pa.hx⟩⟩ (List.mem_cons_self ..),
        openFinInter_le x opens ⟨pb.U, ⟨pb.hx⟩⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        Subtype.ext (funext fun i => ?_)⟩
      dsimp only [directSumPresheaf]
      by_cases hi : i ∈ l
      · have hWi : OpenLe Wpair.1 (W_i i).1 :=
          openFinInter_le x opens (W_i i)
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨i, hi, rfl⟩)))
        rcases Classical.choose_spec (Classical.choose_spec (hstalk i)) with ⟨h1i, h2i, heqi⟩
        have e1 := congrArg (fun m => m.toFun (pa.s.1 i)) ((F i).res_comp h1i hWi)
        have e2 := congrArg (fun m => m.toFun (pb.s.1 i)) ((F i).res_comp h2i hWi)
        dsimp only [abComp] at e1 e2
        exact e1.symm.trans ((congrArg ((F i).res hWi).toFun heqi).trans e2)
      · have hi1 : i ∉ l₁ := fun h => hi (List.mem_append_left l₂ h)
        have hi2 : i ∉ l₂ := fun h => hi (List.mem_append_right l₁ h)
        rw [hl₁ i hi1, hl₂ i hi2, abHom_map_zero, abHom_map_zero]

private def directSumPresheafStalkInvFun {X : TopSpace} (I : Type) (F : I → Sheaf X) (x : X.Pt)
    (g : (directSumAb I fun i => stalkAb (F i).toPresheaf x).Carrier) :
    (stalkAb (directSumPresheaf I F) x).Carrier :=
  let l : List I := Classical.choose g.2
  let rep : ∀ i : I, GermRep (F i).toPresheaf x := fun i =>
    Classical.choose (Quot.exists_rep (g.1 i))
  let opens : List (Σ U : OpenSet X, PLift (U.1 x)) :=
    l.map (fun i => ⟨(rep i).U, ⟨(rep i).hx⟩⟩)
  let Wpair := openFinInter x opens
  let W := Wpair.1
  let hxW : W.1 x := Wpair.2.1
  let secW : ((directSumPresheaf I F).sec W).Carrier :=
    ⟨fun i =>
      haveI := Classical.propDecidable (i ∈ l)
      if hi : i ∈ l then
        have hle : OpenLe W (rep i).U :=
          openFinInter_le x opens ⟨(rep i).U, ⟨(rep i).hx⟩⟩
            (List.mem_map.mpr ⟨i, hi, rfl⟩)
        ((F i).res hle).toFun (rep i).s
      else ((F i).sec W).zero,
     ⟨l, fun i hi => by
       have := Classical.propDecidable (i ∈ l)
       dsimp only; rw [dif_neg hi]⟩⟩
  Quot.mk (StalkRel (directSumPresheaf I F) x) ⟨W, hxW, secW⟩

private theorem directSumPresheafStalk_right_inv {X : TopSpace} (I : Type) (F : I → Sheaf X) (x : X.Pt)
    (g : (directSumAb I fun i => stalkAb (F i).toPresheaf x).Carrier) :
    (directSumPresheafStalkToHom I F x).toFun (directSumPresheafStalkInvFun I F x g) = g := by
  apply Subtype.ext; funext i
  dsimp only [directSumPresheafStalkToHom, directSumPresheafStalkInvFun]
  have := Classical.propDecidable (i ∈ Classical.choose g.2)
  by_cases hi : i ∈ Classical.choose g.2
  · rw [dif_pos hi, ← stalkAb_res_eq (F i).toPresheaf x _ _ _]
    exact Classical.choose_spec (Quot.exists_rep (g.1 i))
  · rw [dif_neg hi, abHom_map_zero]
    exact (Classical.choose_spec g.2 i hi).symm

/-- Stalk of `directSumPresheaf I F` at `x` is naturally isomorphic to `⨁_i F_{i,x}`. -/
private def directSumPresheafStalkIso {X : TopSpace} (I : Type) (F : I → Sheaf X) (x : X.Pt) :
    AbIso (stalkAb (directSumPresheaf I F) x)
      (directSumAb I fun i => stalkAb (F i).toPresheaf x) where
  toHom := directSumPresheafStalkToHom I F x
  invHom := {
    toFun := directSumPresheafStalkInvFun I F x
    map_add g₁ g₂ := directSumPresheafStalkToHom_inj I F x _ _ (by
      rw [directSumPresheafStalk_right_inv, (directSumPresheafStalkToHom I F x).map_add,
        directSumPresheafStalk_right_inv, directSumPresheafStalk_right_inv])
  }
  left_inv a := directSumPresheafStalkToHom_inj I F x _ _ (directSumPresheafStalk_right_inv I F x _)
  right_inv g := directSumPresheafStalk_right_inv I F x g

/-- Composed isomorphism `stalkAb (sheafDirectSum I F) x ≅ ⨁_i F_{i,x}`. -/
private def stalkDirectSumIso {X : TopSpace} (I : Type) (F : I → Sheaf X) (x : X.Pt) :
    AbIso (stalkAb (sheafDirectSum I F).toPresheaf x)
      (directSumAb I fun i => stalkAb (F i).toPresheaf x) where
  toHom := abComp (directSumPresheafStalkIso I F x).toHom (sheafifyStalkIso (directSumPresheaf I F) x).toHom
  invHom := abComp (sheafifyStalkIso (directSumPresheaf I F) x).invHom (directSumPresheafStalkIso I F x).invHom
  left_inv a := by
    dsimp only [abComp]
    rw [(directSumPresheafStalkIso I F x).left_inv]
    exact (sheafifyStalkIso (directSumPresheaf I F) x).left_inv a
  right_inv b := by
    dsimp only [abComp]
    rw [(sheafifyStalkIso (directSumPresheaf I F) x).right_inv, (directSumPresheafStalkIso I F x).right_inv]

/-! ### 4. Functorial Godement Resolution, Stalkwise Splitting, and Truncation -/

private theorem stalkMap_comp {X : TopSpace} {F G H : Sheaf X}
    (g : SheafHom G H) (f : SheafHom F G) (x : X.Pt)
    (a : (stalkAb F.toPresheaf x).Carrier) :
    (stalkMap g x).toFun ((stalkMap f x).toFun a) = (stalkMap (sheafComp g f) x).toFun a := by
  induction a using Quot.ind with
  | _ pa => rfl

private theorem stalkMap_id {X : TopSpace} (F : Sheaf X) (x : X.Pt)
    (a : (stalkAb F.toPresheaf x).Carrier) :
    (stalkMap (sheafId F) x).toFun a = a := by
  induction a using Quot.ind with
  | _ pa => rfl

private theorem stalkMap_zero {X : TopSpace} (F G : Sheaf X) (x : X.Pt)
    (a : (stalkAb F.toPresheaf x).Carrier) :
    (stalkMap (sheafZero F G) x).toFun a = (stalkAb G.toPresheaf x).zero := by
  induction a using Quot.ind with
  | _ pa => exact (stalkAb_eq_zero_iff G.toPresheaf x _).mpr ⟨pa.U, pa.hx, fun _ h => h, abHom_map_zero _⟩

private theorem sheafComp_zero_right {X : TopSpace} {F G H : Sheaf X} (g : SheafHom G H) :
    sheafComp g (sheafZero F G) = sheafZero F H :=
  sheafHom_ext fun _ _ => abHom_map_zero _

private def castSheafHom {X : TopSpace} {F₁ F₂ G₁ G₂ : Sheaf X}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (f : SheafHom F₁ G₁) : SheafHom F₂ G₂ :=
  hG ▸ (hF ▸ f)

private theorem castSheafHom_comp {X : TopSpace} {F₁ F₂ G₁ G₂ H₁ H₂ : Sheaf X}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (hH : H₁ = H₂)
    (g : SheafHom G₁ H₁) (f : SheafHom F₁ G₁) :
    sheafComp (castSheafHom hG hH g) (castSheafHom hF hG f) =
    castSheafHom hF hH (sheafComp g f) := by
  cases hF; cases hG; cases hH; rfl

private theorem castSheafHom_zero {X : TopSpace} {F₁ F₂ G₁ G₂ : Sheaf X}
    (hF : F₁ = F₂) (hG : G₁ = G₂) :
    castSheafHom hF hG (sheafZero F₁ G₁) = sheafZero F₂ G₂ := by
  cases hF; cases hG; rfl

/-- Sections of the Godement sheaf `G(F)` on `U`. -/
private def godementSec {X : TopSpace} (F : Sheaf X) (U : OpenSet X) : AbGroup where
  Carrier := ∀ x : X.Pt, U.1 x → (stalkAb F.toPresheaf x).Carrier
  zero := fun x _ => (stalkAb F.toPresheaf x).zero
  add s t := fun x hx => (stalkAb F.toPresheaf x).add (s x hx) (t x hx)
  neg s := fun x hx => (stalkAb F.toPresheaf x).neg (s x hx)
  add_assoc a b c := funext fun x => funext fun hx => (stalkAb F.toPresheaf x).add_assoc (a x hx) (b x hx) (c x hx)
  zero_add a := funext fun x => funext fun hx => (stalkAb F.toPresheaf x).zero_add (a x hx)
  add_comm a b := funext fun x => funext fun hx => (stalkAb F.toPresheaf x).add_comm (a x hx) (b x hx)
  add_neg a := funext fun x => funext fun hx => (stalkAb F.toPresheaf x).add_neg (a x hx)

/-- Godement sheaf `G(F)(U) = ∏_{x ∈ U} F_x`. -/
private def godement {X : TopSpace} (F : Sheaf X) : Sheaf X where
  sec U := godementSec F U
  res h := {
    toFun s x hx := s x (h x hx)
    map_add _ _ := rfl
  }
  res_id _ := rfl
  res_comp _ _ := rfl
  locality cov _ hcov s t heq := funext fun x => funext fun hx => by
    rcases hcov x hx with ⟨i, hxi⟩
    exact congrFun (congrFun (heq i) x) hxi
  gluing cov hle hcov s hcompat := by
    refine ⟨fun x hx => s (Classical.choose (hcov x hx)) x (Classical.choose_spec (hcov x hx)), ?_⟩
    intro i
    funext x hx
    let j := Classical.choose (hcov x (hle i x hx))
    have hxj : (cov j).1 x := Classical.choose_spec (hcov x (hle i x hx))
    exact congrFun (congrFun (hcompat j i) x) ⟨hxj, hx⟩

private theorem godement_flabby {X : TopSpace} (F : Sheaf X) : Flabby (godement F) := by
  intro U V _ s
  refine ⟨fun x _ =>
    haveI := Classical.propDecidable (V.1 x)
    if hxV : V.1 x then s x hxV else (stalkAb F.toPresheaf x).zero, ?_⟩
  funext x hx
  have := Classical.propDecidable (V.1 x)
  dsimp only [godement]
  rw [dif_pos hx]

private theorem godement_stalkTorsionFree {X : TopSpace} (F : Sheaf X) (hF : StalkTorsionFree F) :
    StalkTorsionFree (godement F) := by
  intro x n a hn ha
  induction a using Quot.ind with
  | _ pa =>
    have hnsmul : abNsmul (stalkAb (godement F).toPresheaf x) n
        (Quot.mk (StalkRel (godement F).toPresheaf x) pa) =
        Quot.mk (StalkRel (godement F).toPresheaf x)
          ⟨pa.U, pa.hx, abNsmul ((godement F).sec pa.U) n pa.s⟩ :=
      (abHom_map_nsmul (germ (godement F).toPresheaf x pa.hx) n pa.s).symm
    rw [hnsmul] at ha
    rcases (stalkAb_eq_zero_iff (godement F).toPresheaf x _).mp ha with ⟨W, hxW, hW, hzW⟩
    apply (stalkAb_eq_zero_iff (godement F).toPresheaf x _).mpr
    refine ⟨W, hxW, hW, funext fun y => funext fun hy => ?_⟩
    have hy0 : abNsmul (stalkAb F.toPresheaf y) n (pa.s y (hW y hy)) = (stalkAb F.toPresheaf y).zero := by
      have hpoint : ∀ k : Nat, (abNsmul (godementSec F pa.U) k pa.s) y (hW y hy) =
          abNsmul (stalkAb F.toPresheaf y) k (pa.s y (hW y hy)) := by
        intro k
        induction k with
        | zero => rfl
        | succ m ih =>
          change (stalkAb F.toPresheaf y).add ((abNsmul (godementSec F pa.U) m pa.s) y (hW y hy)) (pa.s y (hW y hy)) = _
          rw [ih]; rfl
      have hz' := congrFun (congrFun hzW y) hy
      dsimp only [godement] at hz'
      rw [← hpoint n]
      exact hz'
    exact hF y n (pa.s y (hW y hy)) hn hy0

/-- Functoriality of the Godement sheaf. -/
private def godementMap {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) :
    SheafHom (godement F) (godement G) where
  app _ := {
    toFun s x hx := (stalkMap f x).toFun (s x hx)
    map_add s t := funext fun x => funext fun hx => (stalkMap f x).map_add (s x hx) (t x hx)
  }
  nat _ := rfl

private theorem godementMap_comp {X : TopSpace} {F G H : Sheaf X}
    (g : SheafHom G H) (f : SheafHom F G) :
    sheafComp (godementMap g) (godementMap f) = godementMap (sheafComp g f) := by
  apply sheafHom_ext; intro U s
  funext x hx
  dsimp only [sheafComp, godementMap, abComp]
  exact stalkMap_comp g f x (s x hx)

private theorem godementMap_zero {X : TopSpace} (F G : Sheaf X) :
    godementMap (sheafZero F G) = sheafZero (godement F) (godement G) := by
  apply sheafHom_ext; intro U s
  funext x hx
  dsimp only [godementMap, sheafZero, abZero, godement, godementSec]
  exact stalkMap_zero F G x (s x hx)

/-- Canonical unit embedding `η_F : F → G(F)`. -/
private def godementUnit {X : TopSpace} (F : Sheaf X) : SheafHom F (godement F) where
  app _ := {
    toFun s x hx := (germ F.toPresheaf x hx).toFun s
    map_add s t := funext fun x => funext fun hx => (germ F.toPresheaf x hx).map_add s t
  }
  nat h := abHom_ext fun s => funext fun x => funext fun hx =>
    stalkAb_res_eq F.toPresheaf x h hx s

private theorem godementUnit_nat {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) :
    sheafComp (godementMap f) (godementUnit F) = sheafComp (godementUnit G) f := by
  apply sheafHom_ext; intro U s
  funext x hx
  rfl

/-- Natural stalkwise retraction `r_{F,x} : G(F)_x → F_x` (evaluation at `x`). -/
private def godementRetr {X : TopSpace} (F : Sheaf X) (x : X.Pt) :
    AbHom (stalkAb (godement F).toPresheaf x) (stalkAb F.toPresheaf x) where
  toFun := Quot.lift (fun a => a.s x a.hx) (by
    intro a b h
    rcases h with ⟨W, hxW, _, _, heq⟩
    exact congrFun (congrFun heq x) hxW)
  map_add a b := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb => rfl

private theorem godementRetr_unit {X : TopSpace} (F : Sheaf X) (x : X.Pt)
    (a : (stalkAb F.toPresheaf x).Carrier) :
    (godementRetr F x).toFun ((stalkMap (godementUnit F) x).toFun a) = a := by
  induction a using Quot.ind with
  | _ pa => rfl

/-- Quotient abelian group `B / P` by a subgroup predicate `P`. -/
private def abQuot (B : AbGroup) (P : B.Carrier → Prop)
    (hneg : ∀ x, P x → P (B.neg x)) : AbGroup where
  Carrier := Quot (fun x y => P (B.add x (B.neg y)))
  zero := Quot.mk _ B.zero
  add := Quot.lift₂ (fun x y => Quot.mk _ (B.add x y))
    (fun a b₁ b₂ hb => Quot.sound (by
      have heq : B.add (B.add a b₁) (B.neg (B.add a b₂)) = B.add b₁ (B.neg b₂) := by
        rw [ab_neg_add_dist, B.add_assoc a b₁, ← B.add_assoc b₁ (B.neg a), B.add_comm b₁ (B.neg a),
          B.add_assoc (B.neg a), ← B.add_assoc a (B.neg a), B.add_neg, B.zero_add]
      rw [heq]; exact hb))
    (fun a₁ a₂ b ha => Quot.sound (by
      have heq : B.add (B.add a₁ b) (B.neg (B.add a₂ b)) = B.add a₁ (B.neg a₂) := by
        rw [ab_neg_add_dist, B.add_assoc a₁ b, ← B.add_assoc b (B.neg a₂), B.add_comm b (B.neg a₂),
          B.add_assoc (B.neg a₂), B.add_neg, ab_add_zero]
      rw [heq]; exact ha))
  neg := Quot.lift (fun x => Quot.mk _ (B.neg x))
    (fun a b hab => Quot.sound (by
      have heq : B.add (B.neg a) (B.neg (B.neg b)) = B.neg (B.add a (B.neg b)) := by
        rw [ab_neg_add_dist]
      rw [heq]; exact hneg _ hab))
  add_assoc a b c := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb => induction c using Quot.ind with
        | _ pc => exact congrArg (Quot.mk _) (B.add_assoc pa pb pc)
  zero_add a := by
    induction a using Quot.ind with
    | _ pa => exact congrArg (Quot.mk _) (B.zero_add pa)
  add_comm a b := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb => exact congrArg (Quot.mk _) (B.add_comm pa pb)
  add_neg a := by
    induction a using Quot.ind with
    | _ pa => exact congrArg (Quot.mk _) (B.add_neg pa)

/-- Presheaf cokernel of `godementUnit F : F → G(F)`. -/
private def godementCokerPre {X : TopSpace} (F : Sheaf X) : Presheaf X where
  sec U := abQuot ((godement F).sec U) (fun s => ∃ a, ((godementUnit F).app U).toFun a = s)
    (fun _ ⟨a, ha⟩ => ⟨(F.sec U).neg a, by rw [abHom_map_neg, ha]⟩)
  res {U V} h := {
    toFun := Quot.lift (fun s => Quot.mk _ (((godement F).res h).toFun s)) (by
      intro s₁ s₂ ⟨a, ha⟩
      apply Quot.sound
      refine ⟨(F.res h).toFun a, ?_⟩
      have hn := congrArg (fun m => m.toFun a) ((godementUnit F).nat h)
      dsimp only [abComp] at hn
      rw [← hn, ha, ((godement F).res h).map_add, abHom_map_neg])
    map_add a b := by
      induction a using Quot.ind with
      | _ pa => induction b using Quot.ind with
        | _ pb => rfl
  }
  res_id _ := abHom_ext fun a => by
    induction a using Quot.ind with
    | _ pa => rfl
  res_comp _ _ := abHom_ext fun a => by
    induction a using Quot.ind with
    | _ pa => rfl

/-- Cokernel sheaf `C(F) = coker(F → G(F))`. -/
private def godementCoker {X : TopSpace} (F : Sheaf X) : Sheaf X :=
  sheafify (godementCokerPre F)

/-- Canonical presheaf projection `G(F) → godementCokerPre F`. -/
private def godementCokerPreProj {X : TopSpace} (F : Sheaf X) :
    PresheafHom (godement F).toPresheaf (godementCokerPre F) where
  app _ := {
    toFun s := Quot.mk _ s
    map_add _ _ := rfl
  }
  nat _ := rfl

/-- Canonical sheafification unit `P → sheafify P`. -/
private def sheafifyUnit {X : TopSpace} (P : Presheaf X) :
    PresheafHom P (sheafify P).toPresheaf where
  app U := {
    toFun s := ⟨fun x hx => (germ P x hx).toFun s,
      fun _ hx => ⟨U, hx, fun _ h => h, s, fun _ _ => rfl⟩⟩
    map_add s t := Subtype.ext (funext fun x => funext fun hx => (germ P x hx).map_add s t)
  }
  nat h := abHom_ext fun s => Subtype.ext (funext fun x => funext fun hx =>
    stalkAb_res_eq P x h hx s)

/-- Canonical quotient morphism `π_F : G(F) → C(F)`. -/
private def godementCokerProj {X : TopSpace} (F : Sheaf X) :
    SheafHom (godement F) (godementCoker F) where
  app U := abComp ((sheafifyUnit (godementCokerPre F)).app U) ((godementCokerPreProj F).app U)
  nat h := abHom_ext fun s => Subtype.ext (funext fun x => funext fun hx =>
    stalkAb_res_eq (godementCokerPre F) x h hx (((godementCokerPreProj F).app _).toFun s))

/-- Functoriality on `godementCokerPre`. -/
private def godementCokerPreMap {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) :
    PresheafHom (godementCokerPre F) (godementCokerPre G) where
  app U := {
    toFun := Quot.lift (fun s => Quot.mk _ (((godementMap f).app U).toFun s)) (by
      intro s₁ s₂ ⟨a, ha⟩
      apply Quot.sound
      refine ⟨(f.app U).toFun a, ?_⟩
      have hn := congrArg (fun m => (m.app U).toFun a) (godementUnit_nat f)
      dsimp only [sheafComp, abComp] at hn
      rw [← hn, ha, ((godementMap f).app U).map_add, abHom_map_neg])
    map_add a b := by
      induction a using Quot.ind with
      | _ pa => induction b using Quot.ind with
        | _ pb => exact congrArg (Quot.mk _) (((godementMap f).app U).map_add pa pb)
  }
  nat h := abHom_ext fun a => by
    induction a using Quot.ind with
    | _ pa => rfl

/-- Functoriality on `godementCoker`. -/
private def godementCokerMap {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) :
    SheafHom (godementCoker F) (godementCoker G) :=
  sheafifyMap (godementCokerPreMap f)

private theorem godementCokerProj_nat {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) :
    sheafComp (godementCokerMap f) (godementCokerProj F) =
    sheafComp (godementCokerProj G) (godementMap f) := by
  apply sheafHom_ext; intro U s
  apply Subtype.ext; funext x hx
  rfl

private theorem godementCokerMap_comp {X : TopSpace} {F G H : Sheaf X}
    (g : SheafHom G H) (f : SheafHom F G) :
    sheafComp (godementCokerMap g) (godementCokerMap f) = godementCokerMap (sheafComp g f) := by
  apply sheafHom_ext; intro U s
  apply Subtype.ext; funext x hx
  change (stalkMap (godementCokerPreMap g) x).toFun ((stalkMap (godementCokerPreMap f) x).toFun (s.1 x hx)) =
    (stalkMap (godementCokerPreMap (sheafComp g f)) x).toFun (s.1 x hx)
  generalize s.1 x hx = z
  induction z using Quot.ind with
  | _ pz =>
    rcases pz with ⟨V, hxV, q⟩
    induction q using Quot.ind with
    | _ secV =>
      have hgm := congrArg (fun m => (m.app V).toFun secV) (godementMap_comp g f)
      dsimp only [sheafComp, abComp] at hgm
      exact congrArg (fun z => Quot.mk (StalkRel (godementCokerPre H) x) ⟨V, hxV, Quot.mk _ z⟩) hgm

private theorem godementCokerMap_zero {X : TopSpace} (F G : Sheaf X) :
    godementCokerMap (sheafZero F G) = sheafZero (godementCoker F) (godementCoker G) := by
  apply sheafHom_ext; intro U s
  apply Subtype.ext; funext x hx
  change (stalkMap (godementCokerPreMap (sheafZero F G)) x).toFun (s.1 x hx) =
    (stalkAb (godementCokerPre G) x).zero
  generalize s.1 x hx = z
  induction z using Quot.ind with
  | _ pz =>
    rcases pz with ⟨V, hxV, q⟩
    induction q using Quot.ind with
    | _ secV =>
      apply (stalkAb_eq_zero_iff (godementCokerPre G) x _).mpr
      refine ⟨V, hxV, fun _ h => h, ?_⟩
      change Quot.mk _ (((godementMap (sheafZero F G)).app V).toFun secV) = Quot.mk _ _
      rw [godementMap_zero]
      rfl

private theorem godementCokerProj_unit {X : TopSpace} (F : Sheaf X) :
    sheafComp (godementCokerProj F) (godementUnit F) = sheafZero F (godementCoker F) := by
  apply sheafHom_ext; intro U s
  apply Subtype.ext; funext x hx
  change Quot.mk (StalkRel (godementCokerPre F) x) ⟨U, hx, Quot.mk _ (((godementUnit F).app U).toFun s)⟩ =
    (stalkAb (godementCokerPre F) x).zero
  rw [stalkAb_eq_zero_iff]
  refine ⟨U, hx, fun _ h => h, ?_⟩
  apply Quot.sound
  refine ⟨s, ?_⟩
  change ((godementUnit F).app U).toFun s =
    ((godement F).sec U).add (((godementUnit F).app U).toFun s) (((godement F).sec U).neg ((godement F).sec U).zero)
  rw [ab_neg_zero, ab_add_zero]

/-- Natural stalkwise section `σ_{F,x} : C(F)_x → G(F)_x` of `π_{F,x}`,
    defined by `σ([s]) = germ(s) - η(r(germ(s)))`. -/
private def godementCokerPreSec {X : TopSpace} (F : Sheaf X) (x : X.Pt) :
    AbHom (stalkAb (godementCokerPre F) x) (stalkAb (godement F).toPresheaf x) where
  toFun := Quot.lift
    (fun a => Quot.lift
      (fun s =>
        let g := (germ (godement F).toPresheaf x a.hx).toFun s
        (stalkAb (godement F).toPresheaf x).add g
          ((stalkAb (godement F).toPresheaf x).neg
            ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun g))))
      (by
        intro s₁ s₂ ⟨t, ht⟩
        let Gx := stalkAb (godement F).toPresheaf x
        let p : AbHom Gx Gx := {
          toFun g := Gx.add g (Gx.neg ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun g)))
          map_add u v := by
            rw [(godementRetr F x).map_add, (stalkMap (godementUnit F) x).map_add, ab_neg_add_dist]
            rw [Gx.add_assoc u v, ← Gx.add_assoc v _ _, Gx.add_comm v _, Gx.add_assoc _ v _, ← Gx.add_assoc u _]
        }
        have hdiff : p.toFun ((germ (godement F).toPresheaf x a.hx).toFun
            (((godement F).sec a.U).add s₁ (((godement F).sec a.U).neg s₂))) = Gx.zero := by
          rw [← ht]
          dsimp only [p]
          have h1 : (germ (godement F).toPresheaf x a.hx).toFun (((godementUnit F).app a.U).toFun t) =
              (stalkMap (godementUnit F) x).toFun ((germ F.toPresheaf x a.hx).toFun t) := rfl
          rw [h1, godementRetr_unit]
          exact Gx.add_neg _
        rw [(germ (godement F).toPresheaf x a.hx).map_add, abHom_map_neg, p.map_add, abHom_map_neg] at hdiff
        have h2 := congrArg (fun z => Gx.add z (p.toFun ((germ (godement F).toPresheaf x a.hx).toFun s₂))) hdiff
        rw [Gx.add_assoc, ab_neg_add, ab_add_zero, Gx.zero_add] at h2
        exact h2)
      a.s)
    (by
      intro a b ⟨W, hxW, h1, h2, heq⟩
      rcases a with ⟨Ua, hxa, qa⟩
      rcases b with ⟨Ub, hxb, qb⟩
      induction qa using Quot.ind with
      | _ sa => induction qb using Quot.ind with
        | _ sb =>
          dsimp only at heq
          have hrel : ∃ t : (F.sec W).Carrier,
              ((godementUnit F).app W).toFun t =
              ((godement F).sec W).add (((godement F).res h1).toFun sa)
                (((godement F).sec W).neg (((godement F).res h2).toFun sb)) := by
            have hEqv : Equivalence (fun u v : ((godement F).sec W).Carrier =>
                ∃ t : (F.sec W).Carrier, ((godementUnit F).app W).toFun t =
                  ((godement F).sec W).add u (((godement F).sec W).neg v)) :=
              ⟨fun u => ⟨(F.sec W).zero, by rw [abHom_map_zero, ((godement F).sec W).add_neg]⟩,
               fun ⟨t, ht⟩ => ⟨(F.sec W).neg t, by
                 rw [abHom_map_neg, ht, ab_neg_add_dist, ab_neg_neg, ((godement F).sec W).add_comm]⟩,
               fun {u v w} ⟨t₁, ht₁⟩ ⟨t₂, ht₂⟩ => ⟨(F.sec W).add t₁ t₂, by
                 rw [((godementUnit F).app W).map_add, ht₁, ht₂]
                 let B := (godement F).sec W
                 rw [B.add_assoc u (B.neg v), ← B.add_assoc (B.neg v) v, ab_neg_add, B.zero_add]⟩⟩
            exact Quotient.exact (s := ⟨_, hEqv⟩) heq
          rcases hrel with ⟨t, ht⟩
          let Gx := stalkAb (godement F).toPresheaf x
          let p : AbHom Gx Gx := {
            toFun g := Gx.add g (Gx.neg ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun g)))
            map_add u v := by
              rw [(godementRetr F x).map_add, (stalkMap (godementUnit F) x).map_add, ab_neg_add_dist]
              rw [Gx.add_assoc u v, ← Gx.add_assoc v _ _, Gx.add_comm v _, Gx.add_assoc _ v _, ← Gx.add_assoc u _]
          }
          have hdiff : p.toFun ((germ (godement F).toPresheaf x hxW).toFun
              (((godement F).sec W).add (((godement F).res h1).toFun sa)
                (((godement F).sec W).neg (((godement F).res h2).toFun sb)))) = Gx.zero := by
            rw [← ht]
            dsimp only [p]
            have h0 : (germ (godement F).toPresheaf x hxW).toFun (((godementUnit F).app W).toFun t) =
                (stalkMap (godementUnit F) x).toFun ((germ F.toPresheaf x hxW).toFun t) := rfl
            rw [h0, godementRetr_unit]
            exact Gx.add_neg _
          rw [(germ (godement F).toPresheaf x hxW).map_add, abHom_map_neg,
            ← stalkAb_res_eq (godement F).toPresheaf x h1 hxW sa,
            ← stalkAb_res_eq (godement F).toPresheaf x h2 hxW sb,
            p.map_add, abHom_map_neg] at hdiff
          have h3 := congrArg (fun z => Gx.add z (p.toFun ((germ (godement F).toPresheaf x hxb).toFun sb))) hdiff
          rw [Gx.add_assoc, ab_neg_add, ab_add_zero, Gx.zero_add] at h3
          exact h3)
  map_add a b := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb =>
        rcases pa with ⟨Ua, hxa, qa⟩
        rcases pb with ⟨Ub, hxb, qb⟩
        induction qa using Quot.ind with
        | _ sa => induction qb using Quot.ind with
          | _ sb =>
            let W := openInter Ua Ub
            have hxW : W.1 x := ⟨hxa, hxb⟩
            have h1 : OpenLe W Ua := fun _ h => h.1
            have h2 : OpenLe W Ub := fun _ h => h.2
            let Gx := stalkAb (godement F).toPresheaf x
            let ga := (germ (godement F).toPresheaf x hxa).toFun sa
            let gb := (germ (godement F).toPresheaf x hxb).toFun sb
            change Gx.add ((germ (godement F).toPresheaf x hxW).toFun
                (((godement F).sec W).add (((godement F).res h1).toFun sa) (((godement F).res h2).toFun sb)))
              (Gx.neg ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun
                ((germ (godement F).toPresheaf x hxW).toFun
                  (((godement F).sec W).add (((godement F).res h1).toFun sa) (((godement F).res h2).toFun sb)))))) =
              Gx.add (Gx.add ga (Gx.neg ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun ga))))
                (Gx.add gb (Gx.neg ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun gb))))
            rw [(germ (godement F).toPresheaf x hxW).map_add,
              ← stalkAb_res_eq (godement F).toPresheaf x h1 hxW sa,
              ← stalkAb_res_eq (godement F).toPresheaf x h2 hxW sb,
              (godementRetr F x).map_add, (stalkMap (godementUnit F) x).map_add, ab_neg_add_dist]
            have h4 : ∀ u v w z_ : Gx.Carrier,
                Gx.add (Gx.add u v) (Gx.add w z_) = Gx.add (Gx.add u w) (Gx.add v z_) := by
              intro u v w z_
              rw [Gx.add_assoc u v, ← Gx.add_assoc v w z_, Gx.add_comm v w, Gx.add_assoc w v z_, ← Gx.add_assoc u w]
            exact h4 _ _ _ _

/-- Natural stalkwise splitting section `σ_{F,x} : C(F)_x → G(F)_x`. -/
private def godementCokerSec {X : TopSpace} (F : Sheaf X) (x : X.Pt) :
    AbHom (stalkAb (godementCoker F).toPresheaf x) (stalkAb (godement F).toPresheaf x) :=
  abComp (godementCokerPreSec F x) (sheafifyStalkIso (godementCokerPre F) x).toHom

private theorem godementCokerProj_sec {X : TopSpace} (F : Sheaf X) (x : X.Pt)
    (c : (stalkAb (godementCoker F).toPresheaf x).Carrier) :
    (stalkMap (godementCokerProj F) x).toFun ((godementCokerSec F x).toFun c) = c := by
  have h1 : ∀ a : (stalkAb (godementCokerPre F) x).Carrier,
      (stalkMap (godementCokerProj F) x).toFun ((godementCokerPreSec F x).toFun a) =
      (sheafifyStalkIso (godementCokerPre F) x).invHom.toFun a := by
    intro a
    induction a using Quot.ind with
    | _ pa =>
      rcases pa with ⟨U, hx, q⟩
      induction q using Quot.ind with
      | _ s =>
        dsimp only [godementCokerPreSec]
        rw [(stalkMap (godementCokerProj F) x).map_add, abHom_map_neg]
        have hkill : (stalkMap (godementCokerProj F) x).toFun
            ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun ((germ (godement F).toPresheaf x hx).toFun s))) =
            (stalkAb (godementCoker F).toPresheaf x).zero := by
          rw [stalkMap_comp, godementCokerProj_unit, stalkMap_zero]
        rw [hkill, ab_neg_zero, ab_add_zero]
        rfl
  dsimp only [godementCokerSec, abComp]
  rw [h1]
  exact (sheafifyStalkIso (godementCokerPre F) x).left_inv c

private theorem godement_split_decomp {X : TopSpace} (F : Sheaf X) (x : X.Pt)
    (b : (stalkAb (godement F).toPresheaf x).Carrier) :
    (stalkAb (godement F).toPresheaf x).add
      ((stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun b))
      ((godementCokerSec F x).toFun ((stalkMap (godementCokerProj F) x).toFun b)) = b := by
  induction b using Quot.ind with
  | _ pb =>
    dsimp only [godementCokerSec, abComp]
    let g : (stalkAb (godement F).toPresheaf x).Carrier := Quot.mk (StalkRel (godement F).toPresheaf x) pb
    let u := (stalkMap (godementUnit F) x).toFun ((godementRetr F x).toFun g)
    change (stalkAb (godement F).toPresheaf x).add u
      ((stalkAb (godement F).toPresheaf x).add g ((stalkAb (godement F).toPresheaf x).neg u)) = g
    have hcomm : (stalkAb (godement F).toPresheaf x).add u
        ((stalkAb (godement F).toPresheaf x).add g ((stalkAb (godement F).toPresheaf x).neg u)) =
        (stalkAb (godement F).toPresheaf x).add
          ((stalkAb (godement F).toPresheaf x).add g ((stalkAb (godement F).toPresheaf x).neg u)) u :=
      (stalkAb (godement F).toPresheaf x).add_comm _ _
    exact hcomm.trans (by
      rw [(stalkAb (godement F).toPresheaf x).add_assoc, ab_neg_add, ab_add_zero])

private theorem godementUnit_injective {X : TopSpace} (F : Sheaf X) :
    SheafInjective (godementUnit F) := by
  intro x a b hab
  have h := congrArg (godementRetr F x).toFun hab
  rw [godementRetr_unit, godementRetr_unit] at h
  exact h

private theorem godementCokerProj_surjective {X : TopSpace} (F : Sheaf X) :
    SheafSurjective (godementCokerProj F) := by
  intro x c
  exact ⟨(godementCokerSec F x).toFun c, godementCokerProj_sec F x c⟩

private theorem godement_ses_exact {X : TopSpace} (F : Sheaf X) :
    SheafExact (godementUnit F) (godementCokerProj F) := by
  intro x
  constructor
  · intro a
    rw [stalkMap_comp, godementCokerProj_unit, stalkMap_zero]
  · intro b hb
    refine ⟨(godementRetr F x).toFun b, ?_⟩
    have hd := godement_split_decomp F x b
    rw [hb, abHom_map_zero, ab_add_zero] at hd
    exact hd

private theorem godementCoker_stalkTorsionFree {X : TopSpace} (F : Sheaf X)
    (hF : StalkTorsionFree F) : StalkTorsionFree (godementCoker F) := by
  intro x n c hn hc
  have hsec := congrArg (godementCokerSec F x).toFun hc
  rw [abHom_map_nsmul, abHom_map_zero] at hsec
  have hzero := godement_stalkTorsionFree F hF x n ((godementCokerSec F x).toFun c) hn hsec
  have hproj := congrArg (stalkMap (godementCokerProj F) x).toFun hzero
  rw [godementCokerProj_sec, abHom_map_zero] at hproj
  exact hproj

/-- Iterated Godement cokernel `C^q(F)`. -/
private def iterCoker {X : TopSpace} : Nat → Sheaf X → Sheaf X
  | 0, F => F
  | q + 1, F => godementCoker (iterCoker q F)

private def iterCokerMap {X : TopSpace} : ∀ (q : Nat) {F G : Sheaf X},
    SheafHom F G → SheafHom (iterCoker q F) (iterCoker q G)
  | 0, _, _, f => f
  | q + 1, _, _, f => godementCokerMap (iterCokerMap q f)

private theorem iterCokerMap_comp {X : TopSpace} (q : Nat) {F G H : Sheaf X}
    (g : SheafHom G H) (f : SheafHom F G) :
    sheafComp (iterCokerMap q g) (iterCokerMap q f) = iterCokerMap q (sheafComp g f) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    change sheafComp (godementCokerMap (iterCokerMap k g)) (godementCokerMap (iterCokerMap k f)) =
      godementCokerMap (iterCokerMap k (sheafComp g f))
    rw [godementCokerMap_comp, ih]

private theorem iterCokerMap_zero {X : TopSpace} (q : Nat) (F G : Sheaf X) :
    iterCokerMap q (sheafZero F G) = sheafZero (iterCoker q F) (iterCoker q G) := by
  induction q with
  | zero => rfl
  | succ k ih =>
    change godementCokerMap (iterCokerMap k (sheafZero F G)) =
      sheafZero (godementCoker (iterCoker k F)) (godementCoker (iterCoker k G))
    rw [ih, godementCokerMap_zero]

private theorem iterCoker_stalkTorsionFree {X : TopSpace} (q : Nat) (F : Sheaf X)
    (hF : StalkTorsionFree F) : StalkTorsionFree (iterCoker q F) := by
  induction q with
  | zero => exact hF
  | succ k ih => exact godementCoker_stalkTorsionFree (iterCoker k F) ih

/-- In flabby dimension `≤ d`, the `d`-th iterated Godement cokernel `C^d(F)` is flabby. -/
private theorem iterCoker_flabby {X : TopSpace} {d : Nat} (hd : HasFlabbyDim X d) (F : Sheaf X) :
    Flabby (iterCoker d F) := by
  cases d with
  | zero =>
    let objs : Fin 2 → Sheaf X := fun _ => F
    let maps : ∀ i : Fin 1, SheafHom (objs i.castSucc) (objs i.succ) := fun _ => sheafId F
    exact hd objs maps
      (fun x a b h => by rw [stalkMap_id, stalkMap_id] at h; exact h)
      (fun x b => ⟨b, stalkMap_id F x b⟩)
      (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
  | succ d' =>
    let objs : Fin (d' + 3) → Sheaf X := fun j =>
      if j.val = 0 then F
      else if j.val = d' + 2 then iterCoker (d' + 1) F
      else godement (iterCoker (j.val - 1) F)
    have hobjs_0 : ∀ j : Fin (d' + 3), j.val = 0 → objs j = F := by
      intro j hj; dsimp only [objs]; rw [if_pos hj]
    have hobjs_last : ∀ j : Fin (d' + 3), j.val = d' + 2 → objs j = iterCoker (d' + 1) F := by
      intro j hj; dsimp only [objs]; rw [if_neg (by omega), if_pos hj]
    have hobjs_mid : ∀ j : Fin (d' + 3), j.val ≠ 0 → j.val ≠ d' + 2 →
        objs j = godement (iterCoker (j.val - 1) F) := by
      intro j h1 h2; dsimp only [objs]; rw [if_neg h1, if_neg h2]
    let maps : ∀ i : Fin (d' + 2), SheafHom (objs i.castSucc) (objs i.succ) := fun i =>
      if hi0 : i.val = 0 then
        castSheafHom
          (hobjs_0 i.castSucc (by simp only [Fin.val_castSucc]; exact hi0)).symm
          ((hobjs_mid i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)).trans
            (by have hsub : i.succ.val - 1 = 0 := by simp only [Fin.val_succ]; omega
                rw [hsub]; rfl)).symm
          (godementUnit F)
      else if hilast : i.val = d' + 1 then
        castSheafHom
          ((hobjs_mid i.castSucc (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)).trans
            (by have hsub : i.castSucc.val - 1 = d' := by simp only [Fin.val_castSucc]; omega
                rw [hsub])).symm
          (hobjs_last i.succ (by simp only [Fin.val_succ]; omega)).symm
          (godementCokerProj (iterCoker d' F))
      else
        have hstep : godementCoker (iterCoker (i.val - 1) F) = iterCoker i.val F := by
          have hk : i.val = (i.val - 1) + 1 := by omega
          conv_rhs => rw [hk]
          rfl
        castSheafHom
          ((hobjs_mid i.castSucc (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)).trans
            (by simp only [Fin.val_castSucc])).symm
          ((hobjs_mid i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)).trans
            (by have hsub : i.succ.val - 1 = i.val := by simp only [Fin.val_succ]; omega
                rw [hsub])).symm
          (sheafComp (godementUnit (iterCoker i.val F))
            (castSheafHom rfl hstep (godementCokerProj (iterCoker (i.val - 1) F))))
    have hcast_inj : ∀ {A₁ A₂ B₁ B₂ : Sheaf X} (hA : A₁ = A₂) (hB : B₁ = B₂) (f : SheafHom A₁ B₁),
        SheafInjective f → SheafInjective (castSheafHom hA hB f) := by
      intro _ _ _ _ hA hB _ h; cases hA; cases hB; exact h
    have hcast_surj : ∀ {A₁ A₂ B₁ B₂ : Sheaf X} (hA : A₁ = A₂) (hB : B₁ = B₂) (f : SheafHom A₁ B₁),
        SheafSurjective f → SheafSurjective (castSheafHom hA hB f) := by
      intro _ _ _ _ hA hB _ h; cases hA; cases hB; exact h
    have hcast_exact : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : Sheaf X} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (f : SheafHom A₁ B₁) (g : SheafHom B₁ C₁),
        SheafExact f g → SheafExact (castSheafHom hA hB f) (castSheafHom hB hC g) := by
      intro _ _ _ _ _ _ hA hB hC _ _ h; cases hA; cases hB; cases hC; exact h
    have h_exact_comp : ∀ {A B C D : Sheaf X} (f : SheafHom A B) (p : SheafHom B C) (u : SheafHom C D),
        SheafExact f p → SheafInjective u → SheafExact f (sheafComp u p) := by
      intro A B C D f p u hex hinj x
      constructor
      · intro a; rw [← stalkMap_comp, (hex x).1 a, abHom_map_zero]
      · intro b hb; rw [← stalkMap_comp] at hb
        exact (hex x).2 b (hinj x _ _ (hb.trans (abHom_map_zero (stalkMap u x)).symm))
    have h_exact_pre : ∀ {A B C D : Sheaf X} (p : SheafHom A B) (u : SheafHom B C) (q : SheafHom C D),
        SheafSurjective p → SheafExact u q → SheafExact (sheafComp u p) q := by
      intro A B C D p u q hsurj hex x
      constructor
      · intro a; rw [← stalkMap_comp]; exact (hex x).1 ((stalkMap p x).toFun a)
      · intro c hc; rcases (hex x).2 c hc with ⟨b, hb⟩; rcases hsurj x b with ⟨a, ha⟩
        exact ⟨a, by rw [← stalkMap_comp, ha, hb]⟩
    have hflab := hd objs maps
      (by
        dsimp only [maps]; rw [dif_pos rfl]
        exact hcast_inj _ _ _ (godementUnit_injective F))
      (by
        dsimp only [maps]; rw [dif_neg (by omega), dif_pos rfl]
        exact hcast_surj _ _ _ (godementCokerProj_surjective (iterCoker d' F)))
      (by
        intro i
        by_cases hi0 : i.val = 0
        · by_cases hd0 : d' = 0
          · have h1 : i.castSucc.val = 0 := by simp only [Fin.val_castSucc]; exact hi0
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val = d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_pos h1, dif_neg h2a, dif_pos h2b]
            subst hd0
            exact hcast_exact _ _ _ (godementUnit F) (godementCokerProj F) (godement_ses_exact F)
          · have h1 : i.castSucc.val = 0 := by simp only [Fin.val_castSucc]; exact hi0
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val ≠ d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_pos h1, dif_neg h2a, dif_neg h2b]
            have hsub : i.succ.val - 1 = 0 := by simp only [Fin.val_succ]; omega
            have hgen : ∀ (k m : Nat) (hk : k = 0) (hm : m = 1)
                (hstep : godementCoker (iterCoker k F) = iterCoker m F)
                (eA : F = objs i.castSucc.castSucc)
                (eB1 : godement F = objs i.castSucc.succ)
                (eB2 : godement (iterCoker k F) = objs i.succ.castSucc)
                (eC : godement (iterCoker m F) = objs i.succ.succ),
                SheafExact (castSheafHom eA eB1 (godementUnit F))
                  (castSheafHom eB2 eC (sheafComp (godementUnit (iterCoker m F))
                    (castSheafHom rfl hstep (godementCokerProj (iterCoker k F))))) := by
              intro k m hk hm hstep eA eB1 eB2 eC; subst hk; subst hm
              exact hcast_exact eA eB1 eC _ _
                (h_exact_comp (godementUnit F) (godementCokerProj F) (godementUnit (godementCoker F))
                  (godement_ses_exact F) (godementUnit_injective _))
            exact hgen (i.succ.val - 1) i.succ.val hsub (by simp only [Fin.val_succ]; omega) _ _ _ _ _
        · by_cases hilast : i.val = d'
          · have h1a : i.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; omega
            have h1b : i.castSucc.val ≠ d' + 1 := by simp only [Fin.val_castSucc]; omega
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val = d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_neg h1a, dif_neg h1b, dif_neg h2a, dif_pos h2b]
            have hival : i.castSucc.val = d' := by simp only [Fin.val_castSucc]; exact hilast
            have hgen : ∀ (k : Nat) (hk : k = d')
                (hstep : godementCoker (iterCoker (k - 1) F) = iterCoker k F)
                (eA : godement (iterCoker (k - 1) F) = objs i.castSucc.castSucc)
                (eB1 : godement (iterCoker k F) = objs i.castSucc.succ)
                (eB2 : godement (iterCoker d' F) = objs i.succ.castSucc)
                (eC : iterCoker (d' + 1) F = objs i.succ.succ),
                SheafExact
                  (castSheafHom eA eB1 (sheafComp (godementUnit (iterCoker k F))
                    (castSheafHom rfl hstep (godementCokerProj (iterCoker (k - 1) F)))))
                  (castSheafHom eB2 eC (godementCokerProj (iterCoker d' F))) := by
              intro k hk hstep eA eB1 eB2 eC; subst hk
              exact hcast_exact eA eB1 eC _ _
                (h_exact_pre _ (godementUnit (iterCoker k F)) (godementCokerProj (iterCoker k F))
                  (hcast_surj rfl hstep _ (godementCokerProj_surjective _))
                  (godement_ses_exact (iterCoker k F)))
            exact hgen i.castSucc.val hival _ _ _ _ _
          · have h1a : i.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; omega
            have h1b : i.castSucc.val ≠ d' + 1 := by simp only [Fin.val_castSucc]; omega
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val ≠ d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_neg h1a, dif_neg h1b, dif_neg h2a, dif_neg h2b]
            have hsub : i.succ.val - 1 = i.castSucc.val := by simp only [Fin.val_succ, Fin.val_castSucc]; omega
            have hgen : ∀ (k₁ k₂ : Nat) (hk : k₂ = k₁)
                (hstep1 : godementCoker (iterCoker (k₁ - 1) F) = iterCoker k₁ F)
                (hstep2 : godementCoker (iterCoker k₂ F) = iterCoker i.succ.val F)
                (eA : godement (iterCoker (k₁ - 1) F) = objs i.castSucc.castSucc)
                (eB1 : godement (iterCoker k₁ F) = objs i.castSucc.succ)
                (eB2 : godement (iterCoker k₂ F) = objs i.succ.castSucc)
                (eC : godement (iterCoker i.succ.val F) = objs i.succ.succ),
                SheafExact
                  (castSheafHom eA eB1 (sheafComp (godementUnit (iterCoker k₁ F))
                    (castSheafHom rfl hstep1 (godementCokerProj (iterCoker (k₁ - 1) F)))))
                  (castSheafHom eB2 eC (sheafComp (godementUnit (iterCoker i.succ.val F))
                    (castSheafHom rfl hstep2 (godementCokerProj (iterCoker k₂ F))))) := by
              intro k₁ k₂ hk hstep1 hstep2 eA eB1 eB2 eC; subst k₂
              have hstep_gen : ∀ (C : Sheaf X) (hC : godementCoker (iterCoker k₁ F) = C),
                  SheafExact (godementUnit (iterCoker k₁ F))
                    (sheafComp (godementUnit C) (castSheafHom rfl hC (godementCokerProj (iterCoker k₁ F)))) := by
                intro C hC; cases hC
                exact h_exact_comp (godementUnit (iterCoker k₁ F)) (godementCokerProj (iterCoker k₁ F))
                  (godementUnit (godementCoker (iterCoker k₁ F)))
                  (godement_ses_exact (iterCoker k₁ F)) (godementUnit_injective _)
              exact hcast_exact eA eB1 eC _ _
                (h_exact_pre _ (godementUnit (iterCoker k₁ F))
                  (sheafComp (godementUnit (iterCoker i.succ.val F))
                    (castSheafHom rfl hstep2 (godementCokerProj (iterCoker k₁ F))))
                  (hcast_surj rfl hstep1 _ (godementCokerProj_surjective _))
                  (hstep_gen (iterCoker i.succ.val F) hstep2))
            exact hgen i.castSucc.val (i.succ.val - 1) hsub _ _ _ _ _ _)
      (by
        intro i
        have hi := i.2
        rw [hobjs_mid ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hi)⟩ (by dsimp only; omega) (by dsimp only; omega)]
        exact godement_flabby _)
    rw [hobjs_last ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩ rfl] at hflab
    exact hflab

/-- The `q`-th term `G^q(F)` (`0 ≤ q ≤ d`) of the truncated Godement resolution of length `d`:
    `G(C^q(F))` for `q < d`, and `C^d(F)` for `q = d`. -/
private def godTerm {X : TopSpace} (d : Nat) (q : Fin (d + 1)) (F : Sheaf X) : Sheaf X :=
  if q.val < d then godement (iterCoker q.val F) else iterCoker d F

private def godTermMap {X : TopSpace} (d : Nat) (q : Fin (d + 1)) {F G : Sheaf X}
    (f : SheafHom F G) : SheafHom (godTerm d q F) (godTerm d q G) :=
  if hq : q.val < d then
    castSheafHom
      (show godement (iterCoker q.val F) = godTerm d q F by dsimp only [godTerm]; rw [if_pos hq])
      (show godement (iterCoker q.val G) = godTerm d q G by dsimp only [godTerm]; rw [if_pos hq])
      (godementMap (iterCokerMap q.val f))
  else
    castSheafHom
      (show iterCoker d F = godTerm d q F by dsimp only [godTerm]; rw [if_neg hq])
      (show iterCoker d G = godTerm d q G by dsimp only [godTerm]; rw [if_neg hq])
      (iterCokerMap d f)

private theorem godTermMap_comp {X : TopSpace} (d : Nat) (q : Fin (d + 1)) {F G H : Sheaf X}
    (g : SheafHom G H) (f : SheafHom F G) :
    sheafComp (godTermMap d q g) (godTermMap d q f) = godTermMap d q (sheafComp g f) := by
  dsimp only [godTermMap]
  by_cases hq : q.val < d
  · rw [dif_pos hq, dif_pos hq, dif_pos hq, castSheafHom_comp, godementMap_comp, iterCokerMap_comp]
  · rw [dif_neg hq, dif_neg hq, dif_neg hq, castSheafHom_comp, iterCokerMap_comp]

private theorem godTermMap_zero {X : TopSpace} (d : Nat) (q : Fin (d + 1)) (F G : Sheaf X) :
    godTermMap d q (sheafZero F G) = sheafZero (godTerm d q F) (godTerm d q G) := by
  dsimp only [godTermMap]
  by_cases hq : q.val < d
  · rw [dif_pos hq, iterCokerMap_zero, godementMap_zero, castSheafHom_zero]
  · rw [dif_neg hq, iterCokerMap_zero, castSheafHom_zero]

private theorem godTerm_flabby {X : TopSpace} {d : Nat} (hd : HasFlabbyDim X d)
    (q : Fin (d + 1)) (F : Sheaf X) : Flabby (godTerm d q F) := by
  dsimp only [godTerm]
  by_cases hq : q.val < d
  · rw [if_pos hq]; exact godement_flabby _
  · rw [if_neg hq]; exact iterCoker_flabby hd F

private theorem godTerm_stalkTorsionFree {X : TopSpace} (d : Nat) (q : Fin (d + 1)) (F : Sheaf X)
    (hF : StalkTorsionFree F) : StalkTorsionFree (godTerm d q F) := by
  dsimp only [godTerm]
  by_cases hq : q.val < d
  · rw [if_pos hq]; exact godement_stalkTorsionFree _ (iterCoker_stalkTorsionFree q.val F hF)
  · rw [if_neg hq]; exact iterCoker_stalkTorsionFree d F hF

/-- Augmentation `ε_F : F → G^0(F)` of the truncated Godement resolution. -/
private def godAug {X : TopSpace} (d : Nat) (F : Sheaf X) :
    SheafHom F (godTerm d ⟨0, Nat.zero_lt_succ d⟩ F) :=
  if h0 : 0 < d then
    castSheafHom rfl
      (show godement F = godTerm d ⟨0, Nat.zero_lt_succ d⟩ F by dsimp only [godTerm]; rw [if_pos h0]; rfl)
      (godementUnit F)
  else
    castSheafHom rfl
      (show F = godTerm d ⟨0, Nat.zero_lt_succ d⟩ F by
        have hd0 : d = 0 := by omega
        subst hd0; rfl)
      (sheafId F)

private theorem godAug_nat {X : TopSpace} (d : Nat) {F G : Sheaf X} (f : SheafHom F G) :
    sheafComp (godTermMap d ⟨0, Nat.zero_lt_succ d⟩ f) (godAug d F) =
    sheafComp (godAug d G) f := by
  dsimp only [godTermMap, godAug]
  by_cases h0 : 0 < d
  · rw [dif_pos h0, dif_pos h0, dif_pos h0]
    have hgen : ∀ (TF TG : Sheaf X) (eF : godement F = TF) (eG : godement G = TG),
        sheafComp (castSheafHom eF eG (godementMap f)) (castSheafHom rfl eF (godementUnit F)) =
        sheafComp (castSheafHom rfl eG (godementUnit G)) f := by
      intro TF TG eF eG; cases eF; cases eG; exact godementUnit_nat f
    exact hgen _ _ _ _
  · have hd0 : d = 0 := by omega
    subst hd0
    rw [dif_neg h0, dif_neg h0, dif_neg h0]
    rfl

/-- Vertical differential `∂^q : G^q(F) → G^{q+1}(F)` for `q : Fin d`. -/
private def godDiff {X : TopSpace} (d : Nat) (q : Fin d) (F : Sheaf X) :
    SheafHom (godTerm d q.castSucc F) (godTerm d q.succ F) :=
  have hq : q.castSucc.val < d := by simp only [Fin.val_castSucc]; exact q.2
  have h0 : godement (iterCoker q.val F) = godTerm d q.castSucc F := by
    dsimp only [godTerm]; rw [if_pos hq]; rfl
  if hq' : q.val + 1 < d then
    have h1 : godement (iterCoker (q.val + 1) F) = godTerm d q.succ F := by
      dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_succ]; exact hq')]; rfl
    castSheafHom h0 h1
      (sheafComp (godementUnit (iterCoker (q.val + 1) F)) (godementCokerProj (iterCoker q.val F)))
  else
    have h1 : godementCoker (iterCoker q.val F) = godTerm d q.succ F := by
      dsimp only [godTerm]
      rw [if_neg (by simp only [Fin.val_succ]; omega)]
      have heq : q.val + 1 = d := by omega
      exact congrArg (fun k => iterCoker k F) heq
    castSheafHom h0 h1 (godementCokerProj (iterCoker q.val F))

private theorem godDiff_nat {X : TopSpace} (d : Nat) (q : Fin d) {F G : Sheaf X}
    (f : SheafHom F G) :
    sheafComp (godTermMap d q.succ f) (godDiff d q F) =
    sheafComp (godDiff d q G) (godTermMap d q.castSucc f) := by
  dsimp only [godDiff, godTermMap]
  have hq : q.castSucc.val < d := by simp only [Fin.val_castSucc]; exact q.2
  rw [dif_pos hq]
  by_cases hq' : q.val + 1 < d
  · have hqs : q.succ.val < d := by simp only [Fin.val_succ]; exact hq'
    rw [dif_pos hq', dif_pos hq', dif_pos hqs]
    have hgen : ∀ (TF0 TG0 TF1 TG1 : Sheaf X)
        (eF0 : godement (iterCoker q.val F) = TF0)
        (eG0 : godement (iterCoker q.val G) = TG0)
        (eF1 : godement (iterCoker (q.val + 1) F) = TF1)
        (eG1 : godement (iterCoker (q.val + 1) G) = TG1),
        sheafComp (castSheafHom eF1 eG1 (godementMap (iterCokerMap (q.val + 1) f)))
          (castSheafHom eF0 eF1 (sheafComp (godementUnit (iterCoker (q.val + 1) F)) (godementCokerProj (iterCoker q.val F)))) =
        sheafComp (castSheafHom eG0 eG1 (sheafComp (godementUnit (iterCoker (q.val + 1) G)) (godementCokerProj (iterCoker q.val G))))
          (castSheafHom eF0 eG0 (godementMap (iterCokerMap q.val f))) := by
      intro TF0 TG0 TF1 TG1 eF0 eG0 eF1 eG1; cases eF0; cases eG0; cases eF1; cases eG1
      dsimp only [castSheafHom]
      have h1 : sheafComp (godementMap (iterCokerMap (q.val + 1) f))
          (sheafComp (godementUnit (iterCoker (q.val + 1) F)) (godementCokerProj (iterCoker q.val F))) =
          sheafComp (sheafComp (godementMap (iterCokerMap (q.val + 1) f)) (godementUnit (iterCoker (q.val + 1) F)))
            (godementCokerProj (iterCoker q.val F)) := rfl
      rw [h1, godementUnit_nat]
      have h2 : sheafComp (sheafComp (godementUnit (iterCoker (q.val + 1) G)) (iterCokerMap (q.val + 1) f))
          (godementCokerProj (iterCoker q.val F)) =
          sheafComp (godementUnit (iterCoker (q.val + 1) G))
            (sheafComp (godementCokerMap (iterCokerMap q.val f)) (godementCokerProj (iterCoker q.val F))) := rfl
      exact h2.trans (congrArg (sheafComp (godementUnit (iterCoker (q.val + 1) G))) (godementCokerProj_nat _))
    exact hgen _ _ _ _ _ _ _ _
  · have hqs : ¬ (q.succ.val < d) := by simp only [Fin.val_succ]; omega
    rw [dif_neg hq', dif_neg hq', dif_neg hqs]
    have heq : q.val + 1 = d := by omega
    have hgen : ∀ (k : Nat) (hk : q.val + 1 = k) (TF0 TG0 TF1 TG1 : Sheaf X)
        (eF0 : godement (iterCoker q.val F) = TF0)
        (eG0 : godement (iterCoker q.val G) = TG0)
        (eF1 : godementCoker (iterCoker q.val F) = TF1)
        (eG1 : godementCoker (iterCoker q.val G) = TG1)
        (eFk : iterCoker k F = TF1)
        (eGk : iterCoker k G = TG1),
        sheafComp (castSheafHom eFk eGk (iterCokerMap k f))
          (castSheafHom eF0 eF1 (godementCokerProj (iterCoker q.val F))) =
        sheafComp (castSheafHom eG0 eG1 (godementCokerProj (iterCoker q.val G)))
          (castSheafHom eF0 eG0 (godementMap (iterCokerMap q.val f))) := by
      intro k hk TF0 TG0 TF1 TG1 eF0 eG0 eF1 eG1 eFk eGk; subst hk
      cases eF0; cases eG0; cases eF1; cases eG1
      dsimp only [castSheafHom]
      exact godementCokerProj_nat (iterCokerMap q.val f)
    exact hgen d heq _ _ _ _ _ _ _ _ _ _

private theorem godDiff_aug {X : TopSpace} (d : Nat) (hd : 0 < d) (F : Sheaf X) :
    sheafComp (godDiff d ⟨0, hd⟩ F) (godAug d F) =
    sheafZero F (godTerm d ⟨1, Nat.succ_lt_succ hd⟩ F) := by
  dsimp only [godDiff, godAug]
  rw [dif_pos hd]
  by_cases h1 : 1 < d
  · rw [dif_pos h1]
    have hgen : ∀ (T0 T1 : Sheaf X) (e0 : godement F = T0)
        (e1 : godement (godementCoker F) = T1),
        sheafComp (castSheafHom e0 e1 (sheafComp (godementUnit (godementCoker F)) (godementCokerProj F)))
          (castSheafHom rfl e0 (godementUnit F)) =
        sheafZero F T1 := by
      intro T0 T1 e0 e1; cases e0; cases e1
      dsimp only [castSheafHom]
      have h1 : sheafComp (sheafComp (godementUnit (godementCoker F)) (godementCokerProj F)) (godementUnit F) =
          sheafComp (godementUnit (godementCoker F)) (sheafComp (godementCokerProj F) (godementUnit F)) := rfl
      rw [h1, godementCokerProj_unit, sheafComp_zero_right]
    exact hgen _ _ _ _
  · rw [dif_neg h1]
    have hgen : ∀ (T0 T1 : Sheaf X) (e0 : godement F = T0)
        (e1 : godementCoker F = T1),
        sheafComp (castSheafHom e0 e1 (godementCokerProj F))
          (castSheafHom rfl e0 (godementUnit F)) =
        sheafZero F T1 := by
      intro T0 T1 e0 e1; cases e0; cases e1
      exact godementCokerProj_unit F
    exact hgen _ _ _ _

private theorem godDiff_comp {X : TopSpace} (d : Nat) (q : Nat) (hq : q + 1 < d) (F : Sheaf X) :
    sheafComp (godDiff d ⟨q + 1, hq⟩ F) (godDiff d ⟨q, Nat.lt_of_succ_lt hq⟩ F) =
    sheafZero (godTerm d ⟨q, Nat.lt_trans (Nat.lt_of_succ_lt hq) (Nat.lt_succ_self d)⟩ F)
      (godTerm d ⟨q + 2, Nat.succ_lt_succ hq⟩ F) := by
  dsimp only [godDiff]
  rw [dif_pos hq]
  by_cases hq2 : q + 1 + 1 < d
  · rw [dif_pos hq2]
    have hgen : ∀ (T0 T1 T2 : Sheaf X) (e0 : godement (iterCoker q F) = T0)
        (e1 : godement (iterCoker (q + 1) F) = T1)
        (e2 : godement (iterCoker (q + 2) F) = T2),
        sheafComp (castSheafHom e1 e2 (sheafComp (godementUnit (iterCoker (q + 2) F)) (godementCokerProj (iterCoker (q + 1) F))))
          (castSheafHom e0 e1 (sheafComp (godementUnit (iterCoker (q + 1) F)) (godementCokerProj (iterCoker q F)))) =
        sheafZero T0 T2 := by
      intro T0 T1 T2 e0 e1 e2; cases e0; cases e1; cases e2
      dsimp only [castSheafHom]
      have h1 : sheafComp (sheafComp (godementUnit (iterCoker (q + 2) F)) (godementCokerProj (iterCoker (q + 1) F)))
          (sheafComp (godementUnit (iterCoker (q + 1) F)) (godementCokerProj (iterCoker q F))) =
          sheafComp (godementUnit (iterCoker (q + 2) F))
            (sheafComp (sheafComp (godementCokerProj (iterCoker (q + 1) F)) (godementUnit (iterCoker (q + 1) F)))
              (godementCokerProj (iterCoker q F))) := rfl
      exact h1.trans (sheafHom_ext fun U s => by
        dsimp only [sheafComp, sheafZero, abComp, abZero]
        have hz := congrArg (fun m => (m.app U).toFun (((godementCokerProj (iterCoker q F)).app U).toFun s))
          (godementCokerProj_unit (iterCoker (q + 1) F))
        dsimp only [sheafComp, sheafZero, abComp, abZero] at hz
        rw [hz]; exact abHom_map_zero ((godementUnit (iterCoker (q + 2) F)).app U))
    exact hgen _ _ _ _ _ _
  · rw [dif_neg hq2]
    have hgen : ∀ (T0 T1 T2 : Sheaf X) (e0 : godement (iterCoker q F) = T0)
        (e1 : godement (iterCoker (q + 1) F) = T1)
        (e2 : godementCoker (iterCoker (q + 1) F) = T2),
        sheafComp (castSheafHom e1 e2 (godementCokerProj (iterCoker (q + 1) F)))
          (castSheafHom e0 e1 (sheafComp (godementUnit (iterCoker (q + 1) F)) (godementCokerProj (iterCoker q F)))) =
        sheafZero T0 T2 := by
      intro T0 T1 T2 e0 e1 e2; cases e0; cases e1; cases e2
      dsimp only [castSheafHom]
      have h1 : sheafComp (godementCokerProj (iterCoker (q + 1) F))
          (sheafComp (godementUnit (iterCoker (q + 1) F)) (godementCokerProj (iterCoker q F))) =
          sheafComp (sheafComp (godementCokerProj (iterCoker (q + 1) F)) (godementUnit (iterCoker (q + 1) F)))
            (godementCokerProj (iterCoker q F)) := rfl
      exact h1.trans (sheafHom_ext fun U s => by
        dsimp only [sheafComp, sheafZero, abComp, abZero]
        have hz := congrArg (fun m => (m.app U).toFun (((godementCokerProj (iterCoker q F)).app U).toFun s))
          (godementCokerProj_unit (iterCoker (q + 1) F))
        dsimp only [sheafComp, sheafZero, abComp, abZero] at hz
        exact hz)
    exact hgen _ _ _ _ _ _

/-- Finite product sheaf `∏_{q : Fin m} F q` (no sheafification needed!). -/
private def sheafFinProd {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X) : Sheaf X where
  sec U := finProdAb m (fun q => (F q).sec U)
  res h := {
    toFun s q := ((F q).res h).toFun (s q)
    map_add s t := funext fun q => ((F q).res h).map_add (s q) (t q)
  }
  res_id U := abHom_ext fun s => funext fun q =>
    congrArg (fun m => m.toFun (s q)) ((F q).res_id U)
  res_comp hVU hWV := abHom_ext fun s => funext fun q =>
    congrArg (fun m => m.toFun (s q)) ((F q).res_comp hVU hWV)
  locality cov hle hcov s t heq := funext fun q =>
    (F q).locality cov hle hcov (s q) (t q) (fun i => congrFun (heq i) q)
  gluing cov hle hcov s hcompat := by
    have hq : ∀ q : Fin m, ∃ t : ((F q).sec _).Carrier, ∀ i, ((F q).res (hle i)).toFun t = s i q :=
      fun q => (F q).gluing cov hle hcov (fun i => s i q) (fun i j => congrFun (hcompat i j) q)
    refine ⟨fun q => Classical.choose (hq q), fun i => funext fun q => Classical.choose_spec (hq q) i⟩

private theorem sheafFinProd_flabby {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X)
    (hF : ∀ q, Flabby (F q)) : Flabby (sheafFinProd m F) := by
  intro U V h s
  have hex : ∀ q : Fin m, ∃ t : ((F q).sec U).Carrier, ((F q).res h).toFun t = s q :=
    fun q => hF q U V h (s q)
  exact ⟨fun q => Classical.choose (hex q), funext fun q => Classical.choose_spec (hex q)⟩

private theorem sheafFinProd_stalkTorsionFree {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X)
    (hF : ∀ q, StalkTorsionFree (F q)) : StalkTorsionFree (sheafFinProd m F) := by
  intro x n a hn ha
  induction a using Quot.ind with
  | _ pa =>
    have hnsmul : abNsmul (stalkAb (sheafFinProd m F).toPresheaf x) n
        (Quot.mk (StalkRel (sheafFinProd m F).toPresheaf x) pa) =
        Quot.mk (StalkRel (sheafFinProd m F).toPresheaf x)
          ⟨pa.U, pa.hx, abNsmul ((sheafFinProd m F).sec pa.U) n pa.s⟩ :=
      (abHom_map_nsmul (germ (sheafFinProd m F).toPresheaf x pa.hx) n pa.s).symm
    rw [hnsmul] at ha
    rcases (stalkAb_eq_zero_iff (sheafFinProd m F).toPresheaf x _).mp ha with ⟨W, hxW, hW, hzW⟩
    have hq0 : ∀ q : Fin m, ∃ (Wq : OpenSet X) (_ : Wq.1 x) (hWq : OpenLe Wq pa.U),
        ((F q).res hWq).toFun (pa.s q) = ((F q).sec Wq).zero := by
      intro q
      exact (stalkAb_eq_zero_iff (F q).toPresheaf x ⟨pa.U, pa.hx, pa.s q⟩).mp
        (hF q x n (Quot.mk (StalkRel (F q).toPresheaf x) ⟨pa.U, pa.hx, pa.s q⟩) hn (by
      have hnsq : abNsmul (stalkAb (F q).toPresheaf x) n
          (Quot.mk (StalkRel (F q).toPresheaf x) ⟨pa.U, pa.hx, pa.s q⟩) =
          Quot.mk (StalkRel (F q).toPresheaf x) ⟨pa.U, pa.hx, abNsmul ((F q).sec pa.U) n (pa.s q)⟩ :=
        (abHom_map_nsmul (germ (F q).toPresheaf x pa.hx) n (pa.s q)).symm
      rw [hnsq]
      apply (stalkAb_eq_zero_iff (F q).toPresheaf x _).mpr
      refine ⟨W, hxW, hW, ?_⟩
      have hpt : ∀ k : Nat, (abNsmul (finProdAb m fun q => (F q).sec pa.U) k pa.s) q =
          abNsmul ((F q).sec pa.U) k (pa.s q) := by
        intro k
        induction k with
        | zero => rfl
        | succ r ih =>
          change ((F q).sec pa.U).add ((abNsmul (finProdAb m fun q => (F q).sec pa.U) r pa.s) q) (pa.s q) = _
          rw [ih]; rfl
      have hz' := congrFun hzW q
      dsimp only [sheafFinProd] at hz'
      rw [← hpt n]
      exact hz'))
    let W_q : Fin m → Σ U : OpenSet X, PLift (U.1 x) := fun q =>
      ⟨Classical.choose (hq0 q), ⟨Classical.choose (Classical.choose_spec (hq0 q))⟩⟩
    let opens : List (Σ U : OpenSet X, PLift (U.1 x)) :=
      ⟨pa.U, ⟨pa.hx⟩⟩ :: (List.finRange m).map W_q
    let Wpair := openFinInter x opens
    apply (stalkAb_eq_zero_iff (sheafFinProd m F).toPresheaf x _).mpr
    refine ⟨Wpair.1, Wpair.2.1, openFinInter_le x opens ⟨pa.U, ⟨pa.hx⟩⟩ (List.mem_cons_self ..),
      funext fun q => ?_⟩
    have hWq : OpenLe Wpair.1 (W_q q).1 :=
      openFinInter_le x opens (W_q q)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩))
    rcases Classical.choose_spec (Classical.choose_spec (hq0 q)) with ⟨hWq_le, hWq_zero⟩
    have hc := congrArg (fun m => m.toFun (pa.s q)) ((F q).res_comp hWq_le hWq)
    dsimp only [abComp] at hc
    exact hc.symm.trans ((congrArg ((F q).res hWq).toFun hWq_zero).trans (abHom_map_zero ((F q).res hWq)))

/-- Safe cast between terms of `godTerm d q (K.obj p)`. -/
private def castGodTerm {X : TopSpace} (d : Nat) (K : SheafComplex X) (U : OpenSet X)
    {p₁ p₂ : Int} {q₁ q₂ : Fin (d + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (s : ((godTerm d q₁ (K.obj p₁)).sec U).Carrier) :
    ((godTerm d q₂ (K.obj p₂)).sec U).Carrier :=
  hq ▸ (hp ▸ s)

private theorem castGodTerm_zero {X : TopSpace} (d : Nat) (K : SheafComplex X) (U : OpenSet X)
    {p₁ p₂ : Int} {q₁ q₂ : Fin (d + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂) :
    castGodTerm d K U hp hq ((godTerm d q₁ (K.obj p₁)).sec U).zero =
    ((godTerm d q₂ (K.obj p₂)).sec U).zero := by
  cases hp; cases hq; rfl

private theorem castGodTerm_add {X : TopSpace} (d : Nat) (K : SheafComplex X) (U : OpenSet X)
    {p₁ p₂ : Int} {q₁ q₂ : Fin (d + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (s t : ((godTerm d q₁ (K.obj p₁)).sec U).Carrier) :
    castGodTerm d K U hp hq (((godTerm d q₁ (K.obj p₁)).sec U).add s t) =
    ((godTerm d q₂ (K.obj p₂)).sec U).add (castGodTerm d K U hp hq s) (castGodTerm d K U hp hq t) := by
  cases hp; cases hq; rfl

private theorem castGodTerm_natSign {X : TopSpace} (d : Nat) (K : SheafComplex X) (U : OpenSet X)
    {p₁ p₂ : Int} {q₁ q₂ : Fin (d + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂) (k : Nat)
    (s : ((godTerm d q₁ (K.obj p₁)).sec U).Carrier) :
    castGodTerm d K U hp hq (natSign ((godTerm d q₁ (K.obj p₁)).sec U) k s) =
    natSign ((godTerm d q₂ (K.obj p₂)).sec U) k (castGodTerm d K U hp hq s) := by
  cases hp; cases hq; rfl

private theorem castGodTerm_res {X : TopSpace} (d : Nat) (K : SheafComplex X) {U V : OpenSet X}
    (h : OpenLe V U) {p₁ p₂ : Int} {q₁ q₂ : Fin (d + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂)
    (s : ((godTerm d q₁ (K.obj p₁)).sec U).Carrier) :
    ((godTerm d q₂ (K.obj p₂)).res h).toFun (castGodTerm d K U hp hq s) =
    castGodTerm d K V hp hq (((godTerm d q₁ (K.obj p₁)).res h).toFun s) := by
  cases hp; cases hq; rfl

/-- Totalized truncated Godement resolution `res(K) = Tot(G^{0..d}(K))`. -/
private def godementRes {X : TopSpace} (d : Nat) (K : SheafComplex X) : SheafComplex X where
  obj n := sheafFinProd (d + 1) (fun q => godTerm d q (K.obj (n - (q.val : Int))))
  d n := {
    app U := {
      toFun s q :=
        let hterm : ((godTerm d q (K.obj (n + 1 - (q.val : Int)))).sec U).Carrier :=
          natSign ((godTerm d q (K.obj (n + 1 - (q.val : Int)))).sec U) q.val
            (castGodTerm d K U (by omega) rfl
              (((godTermMap d q (K.d (n - (q.val : Int)))).app U).toFun (s q)))
        if hq : q.val = 0 then hterm
        else
          let q' : Fin d := ⟨q.val - 1, by omega⟩
          let vterm : ((godTerm d q (K.obj (n + 1 - (q.val : Int)))).sec U).Carrier :=
            castGodTerm d K U rfl (Fin.ext (by simp only [Fin.val_succ, q']; omega))
              (((godDiff d q' (K.obj (n + 1 - (q.val : Int)))).app U).toFun
                (castGodTerm d K U (by simp only [Fin.val_castSucc, q']; omega) rfl (s q'.castSucc)))
          ((godTerm d q (K.obj (n + 1 - (q.val : Int)))).sec U).add hterm vterm
      map_add s t := funext fun q => by
        dsimp only [sheafFinProd, finProdAb]
        by_cases hq : q.val = 0
        · rw [dif_pos hq, dif_pos hq, dif_pos hq]
          rw [((godTermMap d q _).app U).map_add, castGodTerm_add, natSign_add]
        · rw [dif_neg hq, dif_neg hq, dif_neg hq]
          rw [((godTermMap d q _).app U).map_add, castGodTerm_add, natSign_add,
            castGodTerm_add, ((godDiff d _ _).app U).map_add, castGodTerm_add]
          let G := (godTerm d q (K.obj (n + 1 - (q.val : Int)))).sec U
          have h4 : ∀ a b c d_ : G.Carrier,
              G.add (G.add a b) (G.add c d_) = G.add (G.add a c) (G.add b d_) := by
            intro a b c d_
            rw [G.add_assoc a b, ← G.add_assoc b c d_, G.add_comm b c, G.add_assoc c b d_, ← G.add_assoc a c]
          exact h4 _ _ _ _
    }
    nat {U V} h := abHom_ext fun s => funext fun q => by
      dsimp only [abComp, sheafFinProd]
      by_cases hq : q.val = 0
      · rw [dif_pos hq, dif_pos hq]
        rw [natSign_hom, castGodTerm_res]
        have hn := congrArg (fun m => m.toFun (s q)) ((godTermMap d q (K.d (n - (q.val : Int)))).nat h)
        dsimp only [abComp] at hn
        rw [hn]
      · rw [dif_neg hq, dif_neg hq]
        rw [((godTerm d q _).res h).map_add, natSign_hom, castGodTerm_res, castGodTerm_res]
        have hn1 := congrArg (fun m => m.toFun (s q)) ((godTermMap d q (K.d (n - (q.val : Int)))).nat h)
        let q' : Fin d := ⟨q.val - 1, by omega⟩
        have hn2 := congrArg (fun m => m.toFun (castGodTerm d K U (by simp only [Fin.val_castSucc, q']; omega) rfl (s q'.castSucc)))
          ((godDiff d q' (K.obj (n + 1 - (q.val : Int)))).nat h)
        dsimp only [abComp] at hn1 hn2
        rw [hn1, hn2, castGodTerm_res]
  }
  d_comp n := sheafHom_ext fun U s => funext fun q => by
    dsimp only [sheafComp, sheafZero, abComp, abZero, sheafFinProd, finProdAb]
    let G := (godTerm d q (K.obj (n + 1 + 1 - (q.val : Int)))).sec U
    have hddh : ∀ (u : ((godTerm d q (K.obj (n - (q.val : Int)))).sec U).Carrier),
        natSign G q.val
          (castGodTerm d K U (by omega) rfl
            (((godTermMap d q (K.d (n + 1 - (q.val : Int)))).app U).toFun
              (natSign ((godTerm d q (K.obj (n + 1 - (q.val : Int)))).sec U) q.val
                (castGodTerm d K U (by omega) rfl
                  (((godTermMap d q (K.d (n - (q.val : Int)))).app U).toFun u))))) = G.zero := by
      intro u
      rw [natSign_hom, castGodTerm_natSign]
      have hgen : ∀ (p₁ p₂ p₃ : Int) (e1 : p₁ + 1 = p₂) (e2 : p₂ + 1 = p₃)
          (v : ((godTerm d q (K.obj p₁)).sec U).Carrier),
          castGodTerm d K U e2 rfl
            (((godTermMap d q (K.d p₂)).app U).toFun
              (castGodTerm d K U e1 rfl (((godTermMap d q (K.d p₁)).app U).toFun v))) =
          ((godTerm d q (K.obj p₃)).sec U).zero := by
        intro p₁ p₂ p₃ e1 e2 v; cases e1; cases e2
        dsimp only [castGodTerm]
        have hcomp := congrArg (fun m => (m.app U).toFun v) (godTermMap_comp d q (K.d (p₁ + 1)) (K.d p₁))
        dsimp only [sheafComp, abComp] at hcomp
        exact hcomp.trans (by
          have hz : godTermMap d q (sheafComp (K.d (p₁ + 1)) (K.d p₁)) =
              sheafZero (godTerm d q (K.obj p₁)) (godTerm d q (K.obj (p₁ + 1 + 1))) := by
            rw [K.d_comp p₁, godTermMap_zero]
          exact congrArg (fun m => (m.app U).toFun v) hz)
      rw [hgen (n - (q.val : Int)) (n + 1 - (q.val : Int)) (n + 1 + 1 - (q.val : Int))
        (by omega) (by omega) u, natSign_zero, natSign_zero]
    by_cases hq0 : q.val = 0
    · rw [dif_pos hq0, dif_pos hq0]
      exact hddh (s q)
    · rw [dif_neg hq0, dif_neg hq0]
      let q1 : Fin d := ⟨q.val - 1, by omega⟩
      have hq1_val : q1.castSucc.val = q.val - 1 := by simp only [Fin.val_castSucc, q1]
      have hq1_succ : q1.succ = q := Fin.ext (by simp only [Fin.val_succ, q1]; omega)
      have hcomm_hv : ∀ (u : ((godTerm d q1.castSucc (K.obj (n - (q1.castSucc.val : Int)))).sec U).Carrier),
          G.add
            (natSign G q.val
              (castGodTerm d K U (by omega) rfl
                (((godTermMap d q (K.d (n + 1 - (q.val : Int)))).app U).toFun
                  (castGodTerm d K U rfl hq1_succ
                    (((godDiff d q1 (K.obj (n + 1 - (q.val : Int)))).app U).toFun
                      (castGodTerm d K U (by omega) rfl u))))))
            (castGodTerm d K U rfl hq1_succ
              (((godDiff d q1 (K.obj (n + 1 + 1 - (q.val : Int)))).app U).toFun
                (castGodTerm d K U (by omega) rfl
                  (natSign ((godTerm d q1.castSucc (K.obj (n + 1 - (q1.castSucc.val : Int)))).sec U) q1.castSucc.val
                    (castGodTerm d K U (by omega) rfl
                      (((godTermMap d q1.castSucc (K.d (n - (q1.castSucc.val : Int)))).app U).toFun u)))))) =
          G.zero := by
        intro u
        rw [castGodTerm_natSign, natSign_hom, castGodTerm_natSign]
        have hsq : ∀ (r : Fin d) (hr : r.succ = q) (p₁ p₂ p₃ p₄ : Int)
            (e1 : p₁ = p₂) (e2 : p₂ + 1 = p₄) (e3 : p₁ + 1 = p₃) (e4 : p₃ = p₄)
            (v : ((godTerm d r.castSucc (K.obj p₁)).sec U).Carrier),
            castGodTerm d K U e2 rfl
              (((godTermMap d q (K.d p₂)).app U).toFun
                (castGodTerm d K U rfl hr (((godDiff d r (K.obj p₂)).app U).toFun (castGodTerm d K U e1 rfl v)))) =
            castGodTerm d K U rfl hr
              (((godDiff d r (K.obj p₄)).app U).toFun
                (castGodTerm d K U e4 rfl (castGodTerm d K U e3 rfl (((godTermMap d r.castSucc (K.d p₁)).app U).toFun v)))) := by
          intro r hr p₁ p₂ p₃ p₄ e1 e2 e3 e4 v
          cases hr; cases e1; cases e3; cases e4
          exact congrArg (fun m => (m.app U).toFun v) (godDiff_nat d r (K.d p₁))
        rw [hsq q1 hq1_succ
          (n - (q1.castSucc.val : Int)) (n + 1 - (q.val : Int))
          (n + 1 - (q1.castSucc.val : Int)) (n + 1 + 1 - (q.val : Int))
          (by omega) (by omega) (by omega) (by omega) u]
        have hval : q.val = q1.castSucc.val + 1 := by omega
        have hns : ∀ v : G.Carrier, natSign G q.val v = natSign G (q1.castSucc.val + 1) v :=
          fun v => congrArg (fun k => natSign G k v) hval
        rw [hns, G.add_comm]
        exact natSign_succ_cancel G q1.castSucc.val _
      by_cases hq1 : q1.castSucc.val = 0
      · rw [dif_pos hq1]
        rw [((godTermMap d q _).app U).map_add, castGodTerm_add, natSign_add, G.add_assoc,
          hddh (s q), G.zero_add]
        exact hcomm_hv (s q1.castSucc)
      · rw [dif_neg hq1]
        let q2 : Fin d := ⟨q1.castSucc.val - 1, by omega⟩
        have hq2_val : q2.castSucc.val = q1.castSucc.val - 1 := by simp only [Fin.val_castSucc, q2]
        have hq2_succ : q2.succ = q1.castSucc := Fin.ext (by simp only [Fin.val_succ, q2]; omega)
        rw [((godTermMap d q _).app U).map_add, castGodTerm_add, natSign_add,
          castGodTerm_add, ((godDiff d q1 _).app U).map_add, castGodTerm_add]
        have hddv : castGodTerm d K U rfl hq1_succ
            (((godDiff d q1 (K.obj (n + 1 + 1 - (q.val : Int)))).app U).toFun
              (castGodTerm d K U (by omega) rfl
                (castGodTerm d K U rfl hq2_succ
                  (((godDiff d q2 (K.obj (n + 1 - (q1.castSucc.val : Int)))).app U).toFun
                    (castGodTerm d K U (by omega) rfl (s q2.castSucc)))))) = G.zero := by
          have hlt : q2.val + 1 < d := by simp only [q2]; omega
          have hgen : ∀ (k : Nat) (hk : k + 1 < d)
              (r₁ : Fin d) (hr1 : r₁ = ⟨k, Nat.lt_of_succ_lt hk⟩)
              (r₂ : Fin d) (hr2 : r₂ = ⟨k + 1, hk⟩)
              (hs1 : r₁.succ = r₂.castSucc) (hs2 : r₂.succ = q)
              (p₁ p₂ p₃ : Int) (e1 : p₁ = p₂) (e2 : p₂ = p₃)
              (u : ((godTerm d r₁.castSucc (K.obj p₁)).sec U).Carrier),
              castGodTerm d K U rfl hs2
                (((godDiff d r₂ (K.obj p₃)).app U).toFun
                  (castGodTerm d K U e2 rfl
                    (castGodTerm d K U rfl hs1
                      (((godDiff d r₁ (K.obj p₂)).app U).toFun (castGodTerm d K U e1 rfl u))))) =
              ((godTerm d q (K.obj p₃)).sec U).zero := by
            intro k hk r₁ hr1 r₂ hr2 hs1 hs2 p₁ p₂ p₃ e1 e2 u
            cases e1; cases e2; cases hr1; cases hr2; cases hs2
            exact congrArg (fun m => (m.app U).toFun u) (godDiff_comp d k hk (K.obj p₁))
          exact hgen q2.val hlt q2 (Fin.ext rfl) q1
            (Fin.ext (by have : q1.val = q1.castSucc.val := rfl; simp only [q2]; omega))
            hq2_succ hq1_succ
            (n - (q2.castSucc.val : Int)) (n + 1 - (q1.castSucc.val : Int)) (n + 1 + 1 - (q.val : Int))
            (by omega) (by omega) (s q2.castSucc)
        change G.add (G.add _ _) (G.add _ _) = G.zero
        rw [hddh (s q), G.zero_add, hddv, ab_add_zero]
        exact hcomm_hv (s q1.castSucc)

/-- Functoriality of `godementRes`. -/
private def godementResMap {X : TopSpace} (d : Nat) {K L : SheafComplex X}
    (φ : ComplexMor K L) : ComplexMor (godementRes d K) (godementRes d L) where
  f n := {
    app U := {
      toFun s q := ((godTermMap d q (φ.f (n - (q.val : Int)))).app U).toFun (s q)
      map_add s t := funext fun q => ((godTermMap d q _).app U).map_add (s q) (t q)
    }
    nat h := abHom_ext fun s => funext fun q => by
      dsimp only [abComp, sheafFinProd]
      exact congrArg (fun m => m.toFun (s q)) ((godTermMap d q (φ.f (n - (q.val : Int)))).nat h)
  }
  comm n := sheafHom_ext fun U s => funext fun q => by
    dsimp only [sheafComp, abComp, godementRes, sheafFinProd]
    have hcast_map : ∀ {p₁ p₂ : Int} {q₁ q₂ : Fin (d + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂)
        (u : ((godTerm d q₁ (K.obj p₁)).sec U).Carrier),
        ((godTermMap d q₂ (φ.f p₂)).app U).toFun (castGodTerm d K U hp hq u) =
        castGodTerm d L U hp hq (((godTermMap d q₁ (φ.f p₁)).app U).toFun u) := by
      intro _ _ _ _ hp hq _; cases hp; cases hq; rfl
    have hcomm_d : ∀ (r : Fin (d + 1)) (p : Int) (u : ((godTerm d r (K.obj p)).sec U).Carrier),
        ((godTermMap d r (L.d p)).app U).toFun (((godTermMap d r (φ.f p)).app U).toFun u) =
        ((godTermMap d r (φ.f (p + 1))).app U).toFun (((godTermMap d r (K.d p)).app U).toFun u) := by
      intro r p u
      have h1 := congrArg (fun m => (m.app U).toFun u) (godTermMap_comp d r (L.d p) (φ.f p))
      have h2 := congrArg (fun m => (m.app U).toFun u) (godTermMap_comp d r (φ.f (p + 1)) (K.d p))
      dsimp only [sheafComp, abComp] at h1 h2
      exact h1.trans ((congrArg (fun m => ((godTermMap d r m).app U).toFun u) (φ.comm p)).trans h2.symm)
    by_cases hq : q.val = 0
    · rw [dif_pos hq, dif_pos hq]
      rw [natSign_hom, hcast_map, hcomm_d]
    · rw [dif_neg hq, dif_neg hq]
      rw [((godTermMap d q _).app U).map_add, natSign_hom, hcast_map, hcomm_d]
      congr 1
      let q' : Fin d := ⟨q.val - 1, by omega⟩
      have h1 : ∀ (r : Fin d) (hr : r.succ = q) (p : Int)
          (u : ((godTerm d r.castSucc (K.obj p)).sec U).Carrier),
          castGodTerm d L U rfl hr
            (((godDiff d r (L.obj p)).app U).toFun (((godTermMap d r.castSucc (φ.f p)).app U).toFun u)) =
          ((godTermMap d q (φ.f p)).app U).toFun
            (castGodTerm d K U rfl hr (((godDiff d r (K.obj p)).app U).toFun u)) := by
        intro r hr p u; cases hr
        exact (congrArg (fun m => (m.app U).toFun u) (godDiff_nat d r (φ.f p))).symm
      rw [← hcast_map, h1 q' (Fin.ext (by simp only [Fin.val_succ, q']; omega)) _ _]

/-- Augmentation cochain map `aug_K : K → godementRes d K` (landing in `q = 0`). -/
private def godementAug {X : TopSpace} (d : Nat) (K : SheafComplex X) :
    ComplexMor K (godementRes d K) where
  f n := {
    app U := {
      toFun s q :=
        if hq : q.val = 0 then
          castGodTerm d K U (by omega) (Fin.ext (by simp only; omega)) (((godAug d (K.obj n)).app U).toFun s)
        else ((godTerm d q (K.obj (n - (q.val : Int)))).sec U).zero
      map_add s t := funext fun q => by
        dsimp only [godementRes, sheafFinProd, finProdAb]
        by_cases hq : q.val = 0
        · rw [dif_pos hq, dif_pos hq, dif_pos hq, ((godAug d (K.obj n)).app U).map_add, castGodTerm_add]
        · rw [dif_neg hq, dif_neg hq, dif_neg hq]
          exact (((godTerm d q (K.obj (n - (q.val : Int)))).sec U).zero_add _).symm
    }
    nat h := abHom_ext fun s => funext fun q => by
      dsimp only [abComp, godementRes, sheafFinProd]
      by_cases hq : q.val = 0
      · rw [dif_pos hq, dif_pos hq, castGodTerm_res]
        have hn := congrArg (fun m => m.toFun s) ((godAug d (K.obj n)).nat h)
        dsimp only [abComp] at hn
        rw [hn]
      · rw [dif_neg hq, dif_neg hq]
        exact abHom_map_zero _
  }
  comm n := sheafHom_ext fun U s => funext fun q => by
    dsimp only [sheafComp, abComp, godementRes, sheafFinProd]
    by_cases hq0 : q.val = 0
    · rw [dif_pos hq0, dif_pos hq0, dif_pos hq0]
      have hsign0 : ∀ (A : AbGroup) (u : A.Carrier), natSign A q.val u = u := by
        intro A u; dsimp only [natSign]; rw [hq0]; rfl
      rw [hsign0]
      have hgen : ∀ (r : Fin (d + 1)) (hr : ⟨0, Nat.zero_lt_succ d⟩ = r)
          (p₁ p₂ : Int) (e1 : n = p₁) (e2 : p₁ + 1 = p₂) (e3 : n + 1 = p₂),
          castGodTerm d K U e2 rfl
            (((godTermMap d r (K.d p₁)).app U).toFun
              (castGodTerm d K U e1 hr (((godAug d (K.obj n)).app U).toFun s))) =
          castGodTerm d K U e3 hr (((godAug d (K.obj (n + 1))).app U).toFun (((K.d n).app U).toFun s)) := by
        intro r hr p₁ p₂ e1 e2 e3; cases hr; cases e1; cases e2
        exact congrArg (fun m => (m.app U).toFun s) (godAug_nat d (K.d n))
      exact hgen q (Fin.ext (by change 0 = q.val; omega)) (n - (q.val : Int)) (n + 1 - (q.val : Int))
        (by omega) (by omega) (by omega)
    · rw [dif_neg hq0, dif_neg hq0, dif_neg hq0]
      rw [abHom_map_zero, castGodTerm_zero, natSign_zero, ((godTerm d q _).sec U).zero_add]
      let q' : Fin d := ⟨q.val - 1, by omega⟩
      by_cases hq'0 : q'.castSucc.val = 0
      · rw [dif_pos hq'0]
        have hd_pos : 0 < d := by omega
        have hgen : ∀ (r : Fin d) (hr0 : r = ⟨0, hd_pos⟩) (hrs : r.succ = q)
            (e0 : ⟨0, Nat.zero_lt_succ d⟩ = r.castSucc)
            (p₁ p₂ : Int) (e1 : n = p₁) (e2 : p₁ = p₂),
            castGodTerm d K U rfl hrs
              (((godDiff d r (K.obj p₂)).app U).toFun
                (castGodTerm d K U e2 rfl
                  (castGodTerm d K U e1 e0 (((godAug d (K.obj n)).app U).toFun s)))) =
            ((godTerm d q (K.obj p₂)).sec U).zero := by
          intro r hr0 hrs e0 p₁ p₂ e1 e2; cases hr0; cases e1; cases e2; cases hrs
          exact congrArg (fun m => (m.app U).toFun s) (godDiff_aug d hd_pos (K.obj n))
        exact hgen q' (Fin.ext (by simp only [Fin.val_castSucc] at hq'0; exact hq'0))
          (Fin.ext (by simp only [Fin.val_succ, q']; omega))
          (Fin.ext (by change 0 = q'.castSucc.val; omega))
          (n - (q'.castSucc.val : Int)) (n + 1 - (q.val : Int))
          (by omega) (by simp only [Fin.val_castSucc, q']; omega)
      · rw [dif_neg hq'0, castGodTerm_zero, abHom_map_zero, castGodTerm_zero]

private theorem godementAug_nat {X : TopSpace} (d : Nat) {K L : SheafComplex X}
    (φ : ComplexMor K L) (n : Int) :
    sheafComp ((godementResMap d φ).f n) ((godementAug d K).f n) =
    sheafComp ((godementAug d L).f n) (φ.f n) := by
  apply sheafHom_ext; intro U s; funext q
  dsimp only [sheafComp, abComp, godementResMap, godementAug, sheafFinProd]
  by_cases hq : q.val = 0
  · rw [dif_pos hq, dif_pos hq]
    have hgen : ∀ (r : Fin (d + 1)) (hr : ⟨0, Nat.zero_lt_succ d⟩ = r)
        (p : Int) (hp : n = p),
        ((godTermMap d r (φ.f p)).app U).toFun
          (castGodTerm d K U hp hr (((godAug d (K.obj n)).app U).toFun s)) =
        castGodTerm d L U hp hr (((godAug d (L.obj n)).app U).toFun (((φ.f n).app U).toFun s)) := by
      intro r hr p hp; cases hr; cases hp
      exact congrArg (fun m => (m.app U).toFun s) (godAug_nat d (φ.f n))
    exact hgen q (Fin.ext (by change 0 = q.val; omega)) (n - (q.val : Int)) (by omega)
  · rw [dif_neg hq, dif_neg hq, abHom_map_zero]

private theorem godementRes_obj_flabby {X : TopSpace} {d : Nat} (hd : HasFlabbyDim X d)
    (K : SheafComplex X) (n : Int) : Flabby ((godementRes d K).obj n) :=
  sheafFinProd_flabby (d + 1) _ (fun q => godTerm_flabby hd q _)

private theorem godementRes_obj_stalkTorsionFree {X : TopSpace} (d : Nat) (K : SheafComplex X)
    (hK : ∀ n, StalkTorsionFree (K.obj n)) (n : Int) :
    StalkTorsionFree ((godementRes d K).obj n) :=
  sheafFinProd_stalkTorsionFree (d + 1) _ (fun q => godTerm_stalkTorsionFree d q _ (hK _))

/-! ### 5. Flabby Sheaves, Zorn's Lemma, and K-Flabbiness -/

private def openEmpty (X : TopSpace) : OpenSet X :=
  ⟨fun _ => False, by
    have h := X.isOpen_sUnion (S := fun _ => False) (fun _ hf => hf.elim)
    have heq : (fun x : X.Pt => ∃ U : X.Pt → Prop, False ∧ U x) = (fun _ => False) :=
      funext fun _ => propext ⟨fun ⟨_, hf, _⟩ => hf, False.elim⟩
    rw [← heq]; exact h⟩

private def openUnion {X : TopSpace} (U V : OpenSet X) : OpenSet X :=
  ⟨fun x => U.1 x ∨ V.1 x, by
    have h := X.isOpen_sUnion (S := fun W => W = U.1 ∨ W = V.1) (fun W hW => by
      rcases hW with rfl | rfl
      · exact U.2
      · exact V.2)
    have heq : (fun x => ∃ W, (W = U.1 ∨ W = V.1) ∧ W x) = (fun x => U.1 x ∨ V.1 x) :=
      funext fun x => propext
        ⟨fun ⟨W, hW, hx⟩ => by rcases hW with rfl | rfl; exact Or.inl hx; exact Or.inr hx,
         fun hx => by rcases hx with h | h; exact ⟨U.1, Or.inl rfl, h⟩; exact ⟨V.1, Or.inr rfl, h⟩⟩
    rw [← heq]; exact h⟩

private def openSUnion {X : TopSpace} {I : Type} (F : I → OpenSet X) : OpenSet X :=
  ⟨fun x => ∃ i, (F i).1 x, by
    have h := X.isOpen_sUnion (S := fun W => ∃ i, W = (F i).1) (fun W ⟨i, hi⟩ => hi ▸ (F i).2)
    have heq : (fun x => ∃ W, (∃ i, W = (F i).1) ∧ W x) = (fun x => ∃ i, (F i).1 x) :=
      funext fun x => propext
        ⟨fun ⟨_, ⟨i, rfl⟩, hx⟩ => ⟨i, hx⟩, fun ⟨i, hx⟩ => ⟨(F i).1, ⟨i, rfl⟩, hx⟩⟩
    rw [← heq]; exact h⟩

/-- A stalkwise injective sheaf morphism is sectionwise injective on every open set. -/
private theorem sheafInjective_app_inj {X : TopSpace} {A B : Sheaf X} (f : SheafHom A B)
    (hinj : SheafInjective f) (U : OpenSet X) (a₁ a₂ : (A.sec U).Carrier)
    (h : (f.app U).toFun a₁ = (f.app U).toFun a₂) : a₁ = a₂ := by
  have hgerm : ∀ x : X.Pt, U.1 x →
      ∃ (Vx : OpenSet X) (_ : Vx.1 x) (hVx : OpenLe Vx U),
        (A.res hVx).toFun a₁ = (A.res hVx).toFun a₂ := by
    intro x hx
    have hf : (stalkMap f x).toFun ((germ A.toPresheaf x hx).toFun a₁) =
        (stalkMap f x).toFun ((germ A.toPresheaf x hx).toFun a₂) :=
      congrArg (germ B.toPresheaf x hx).toFun h
    have ha := hinj x _ _ hf
    have hdiff : (germ A.toPresheaf x hx).toFun ((A.sec U).add a₁ ((A.sec U).neg a₂)) =
        (stalkAb A.toPresheaf x).zero := by
      rw [(germ A.toPresheaf x hx).map_add, abHom_map_neg, ha, (stalkAb A.toPresheaf x).add_neg]
    rcases (stalkAb_eq_zero_iff A.toPresheaf x _).mp hdiff with ⟨Vx, hxV, hVx, hzero⟩
    refine ⟨Vx, hxV, hVx, ?_⟩
    rw [(A.res hVx).map_add, abHom_map_neg] at hzero
    have h1 := congrArg (fun t => (A.sec Vx).add t ((A.res hVx).toFun a₂)) hzero
    rw [(A.sec Vx).add_assoc, ab_neg_add, ab_add_zero, (A.sec Vx).zero_add] at h1
    exact h1
  let I := { x : X.Pt // U.1 x }
  let cov : I → OpenSet X := fun x => Classical.choose (hgerm x.1 x.2)
  have hle : ∀ x : I, OpenLe (cov x) U := fun x =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hgerm x.1 x.2)))
  have hcov : ∀ x, U.1 x → ∃ i : I, (cov i).1 x := fun x hx =>
    ⟨⟨x, hx⟩, Classical.choose (Classical.choose_spec (hgerm x hx))⟩
  exact A.locality cov hle hcov a₁ a₂ (fun i =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hgerm i.1 i.2))))

/-- If `0 → A --f--> B --g--> C` is exact on stalks (i.e. `f` injective and `SheafExact f g`),
    then `ker(g_U) = im(f_U)` on every open set `U`. -/
private theorem sheaf_left_exact_sec {X : TopSpace} {A B C : Sheaf X}
    (f : SheafHom A B) (g : SheafHom B C)
    (hinj : SheafInjective f) (hex : SheafExact f g)
    (U : OpenSet X) (b : (B.sec U).Carrier) (hb : (g.app U).toFun b = (C.sec U).zero) :
    ∃ a : (A.sec U).Carrier, (f.app U).toFun a = b := by
  have hloc : ∀ x : X.Pt, U.1 x →
      ∃ (Vx : OpenSet X) (_ : Vx.1 x) (hVx : OpenLe Vx U) (ax : (A.sec Vx).Carrier),
        (f.app Vx).toFun ax = (B.res hVx).toFun b := by
    intro x hx
    have hgb : (stalkMap g x).toFun ((germ B.toPresheaf x hx).toFun b) =
        (stalkAb C.toPresheaf x).zero := by
      change (germ C.toPresheaf x hx).toFun ((g.app U).toFun b) = _
      rw [hb, abHom_map_zero]
    rcases (hex x).2 _ hgb with ⟨ax_g, hax_g⟩
    induction ax_g using Quot.ind with
    | _ pa =>
      let W0 := openInter pa.U U
      have hx0 : W0.1 x := ⟨pa.hx, hx⟩
      have h0U : OpenLe W0 U := fun _ h => h.2
      have h0pa : OpenLe W0 pa.U := fun _ h => h.1
      have hgerm_eq : (germ B.toPresheaf x hx0).toFun
          ((B.sec W0).add ((f.app W0).toFun ((A.res h0pa).toFun pa.s))
            ((B.sec W0).neg ((B.res h0U).toFun b))) = (stalkAb B.toPresheaf x).zero := by
        rw [(germ B.toPresheaf x hx0).map_add, abHom_map_neg]
        have hnat := congrArg (fun m => m.toFun pa.s) (f.nat h0pa)
        dsimp only [abComp] at hnat
        rw [← hnat, ← stalkAb_res_eq B.toPresheaf x h0pa hx0 ((f.app pa.U).toFun pa.s),
          ← stalkAb_res_eq B.toPresheaf x h0U hx0 b]
        change (stalkAb B.toPresheaf x).add ((stalkMap f x).toFun (Quot.mk (StalkRel A.toPresheaf x) pa))
          ((stalkAb B.toPresheaf x).neg ((germ B.toPresheaf x hx).toFun b)) = _
        rw [hax_g, (stalkAb B.toPresheaf x).add_neg]
      rcases (stalkAb_eq_zero_iff B.toPresheaf x _).mp hgerm_eq with ⟨Vx, hxV, hVW0, hzero⟩
      have hVxU : OpenLe Vx U := fun y hy => h0U y (hVW0 y hy)
      have hVxpa : OpenLe Vx pa.U := fun y hy => h0pa y (hVW0 y hy)
      refine ⟨Vx, hxV, hVxU, (A.res hVxpa).toFun pa.s, ?_⟩
      rw [(B.res hVW0).map_add, abHom_map_neg] at hzero
      have h1 := congrArg (fun t => (B.sec Vx).add t ((B.res hVW0).toFun ((B.res h0U).toFun b))) hzero
      rw [(B.sec Vx).add_assoc, ab_neg_add, ab_add_zero, (B.sec Vx).zero_add] at h1
      have hnat1 := congrArg (fun m => m.toFun ((A.res h0pa).toFun pa.s)) (f.nat hVW0)
      have hcompA := congrArg (fun m => m.toFun pa.s) (A.res_comp h0pa hVW0)
      have hcompB := congrArg (fun m => m.toFun b) (B.res_comp h0U hVW0)
      dsimp only [abComp] at hnat1 hcompA hcompB
      rw [← hcompA, ← hnat1, h1, hcompB]
  let I := { x : X.Pt // U.1 x }
  let cov : I → OpenSet X := fun i => Classical.choose (hloc i.1 i.2)
  have hle : ∀ i : I, OpenLe (cov i) U := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hloc i.1 i.2)))
  have hcov : ∀ x, U.1 x → ∃ i : I, (cov i).1 x := fun x hx =>
    ⟨⟨x, hx⟩, Classical.choose (Classical.choose_spec (hloc x hx))⟩
  let a_loc : ∀ i : I, (A.sec (cov i)).Carrier := fun i =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc i.1 i.2))))
  have ha_spec : ∀ i : I, (f.app (cov i)).toFun (a_loc i) = (B.res (hle i)).toFun b := fun i =>
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hloc i.1 i.2))))
  have hcompat : ∀ i j : I,
      (A.res (show OpenLe (openInter (cov i) (cov j)) (cov i) from fun _ h => h.1)).toFun (a_loc i) =
      (A.res (show OpenLe (openInter (cov i) (cov j)) (cov j) from fun _ h => h.2)).toFun (a_loc j) := by
    intro i j
    apply sheafInjective_app_inj f hinj (openInter (cov i) (cov j))
    have hni := congrArg (fun m => m.toFun (a_loc i))
      (f.nat (show OpenLe (openInter (cov i) (cov j)) (cov i) from fun _ h => h.1))
    have hnj := congrArg (fun m => m.toFun (a_loc j))
      (f.nat (show OpenLe (openInter (cov i) (cov j)) (cov j) from fun _ h => h.2))
    have hci := congrArg (fun m => m.toFun b)
      (B.res_comp (hle i) (show OpenLe (openInter (cov i) (cov j)) (cov i) from fun _ h => h.1))
    have hcj := congrArg (fun m => m.toFun b)
      (B.res_comp (hle j) (show OpenLe (openInter (cov i) (cov j)) (cov j) from fun _ h => h.2))
    dsimp only [abComp] at hni hnj hci hcj
    rw [← hni, ha_spec i, hci, ← hnj, ha_spec j, hcj]
  rcases A.gluing cov hle hcov a_loc hcompat with ⟨a, ha⟩
  refine ⟨a, B.locality cov hle hcov ((f.app U).toFun a) b (fun i => ?_)⟩
  have hn := congrArg (fun m => m.toFun a) (f.nat (hle i))
  dsimp only [abComp] at hn
  rw [hn, ha i, ha_spec i]

private structure PartialLift {X : TopSpace} {B C : Sheaf X}
    (g : SheafHom B C) (U : OpenSet X) (c : (C.sec U).Carrier) where
  V : OpenSet X
  hVU : OpenLe V U
  s : (B.sec V).Carrier
  hg : (g.app V).toFun s = (C.res hVU).toFun c

private def partialLiftLe {X : TopSpace} {B C : Sheaf X}
    {g : SheafHom B C} {U : OpenSet X} {c : (C.sec U).Carrier}
    (p q : PartialLift g U c) : Prop :=
  ∃ h : OpenLe p.V q.V, (B.res h).toFun q.s = p.s

private instance partialLiftPreorder {X : TopSpace} {B C : Sheaf X}
    (g : SheafHom B C) (U : OpenSet X) (c : (C.sec U).Carrier) :
    Preorder (PartialLift g U c) where
  le := partialLiftLe
  le_refl p := ⟨fun _ h => h, congrArg (fun m => m.toFun p.s) (B.res_id p.V)⟩
  le_trans p q r hpq hqr := by
    rcases hpq with ⟨h1, hs1⟩
    rcases hqr with ⟨h2, hs2⟩
    refine ⟨fun x hx => h2 x (h1 x hx), ?_⟩
    have hc := congrArg (fun m => m.toFun r.s) (B.res_comp h2 h1)
    dsimp only [abComp] at hc
    rw [← hc, hs2, hs1]

/-- Zorn's lemma: for a short exact sequence `0 → A → B → C → 0` with `A` flabby,
    `B(U) → C(U)` is surjective for every open set `U`. -/
private theorem flabby_ses_sections_surj {X : TopSpace} {A B C : Sheaf X}
    (f : SheafHom A B) (g : SheafHom B C)
    (hinj : SheafInjective f) (hsurj : SheafSurjective g) (hex : SheafExact f g)
    (hA : Flabby A) (U : OpenSet X) (c : (C.sec U).Carrier) :
    ∃ b : (B.sec U).Carrier, (g.app U).toFun b = c := by
  let p0 : PartialLift g U c := {
    V := openEmpty X
    hVU := fun _ h => h.elim
    s := (B.sec (openEmpty X)).zero
    hg := C.locality (I := Empty) (fun e => Empty.elim e) (fun e => Empty.elim e)
      (fun _ h => False.elim h) _ _ (fun e => Empty.elim e)
  }
  have hchain : ∀ ch ⊆ (Set.univ : Set (PartialLift g U c)),
      IsChain (fun x1 x2 => x1 ≤ x2) ch → ∀ y ∈ ch,
      ∃ ub ∈ (Set.univ : Set (PartialLift g U c)), ∀ z ∈ ch, z ≤ ub := by
    intro ch _ hch _ _
    let I := { p : PartialLift g U c // p ∈ ch }
    let W := openSUnion (fun i : I => i.1.V)
    have hWU : OpenLe W U := fun x ⟨i, hi⟩ => i.1.hVU x hi
    have hle : ∀ i : I, OpenLe i.1.V W := fun i x hx => ⟨i, hx⟩
    have hcompat : ∀ i j : I,
        (B.res (show OpenLe (openInter i.1.V j.1.V) i.1.V from fun _ h => h.1)).toFun i.1.s =
        (B.res (show OpenLe (openInter i.1.V j.1.V) j.1.V from fun _ h => h.2)).toFun j.1.s := by
      intro i j
      by_cases hij : i.1 = j.1
      · have hij' : i = j := Subtype.ext hij; subst hij'; rfl
      · rcases hch i.2 j.2 hij with ⟨hle_ij, hs_ij⟩ | ⟨hle_ji, hs_ji⟩
        · have hc := congrArg (fun m => m.toFun j.1.s)
            (B.res_comp hle_ij (show OpenLe (openInter i.1.V j.1.V) i.1.V from fun _ h => h.1))
          dsimp only [abComp] at hc
          rw [← hs_ij, hc]
        · have hc := congrArg (fun m => m.toFun i.1.s)
            (B.res_comp hle_ji (show OpenLe (openInter i.1.V j.1.V) j.1.V from fun _ h => h.2))
          dsimp only [abComp] at hc
          rw [← hs_ji, hc]
    rcases B.gluing (fun i : I => i.1.V) hle (fun _ ⟨i, hi⟩ => ⟨i, hi⟩) (fun i => i.1.s) hcompat with
      ⟨sW, hsW⟩
    have hgW : (g.app W).toFun sW = (C.res hWU).toFun c := by
      apply C.locality (fun i : I => i.1.V) hle (fun _ ⟨i, hi⟩ => ⟨i, hi⟩)
      intro i
      have hn := congrArg (fun m => m.toFun sW) (g.nat (hle i))
      have hc := congrArg (fun m => m.toFun c) (C.res_comp hWU (hle i))
      dsimp only [abComp] at hn hc
      rw [hn, hsW i, i.1.hg, hc]
    let ub : PartialLift g U c := ⟨W, hWU, sW, hgW⟩
    exact ⟨ub, trivial, fun z hz => ⟨hle ⟨z, hz⟩, hsW ⟨z, hz⟩⟩⟩
  rcases zorn_le_nonempty₀ (Set.univ : Set (PartialLift g U c)) hchain p0 trivial with
    ⟨m, _, hmax⟩
  have hUmV : OpenLe U m.V := by
    intro x hxU
    rcases hsurj x ((germ C.toPresheaf x hxU).toFun c) with ⟨bx, hbx⟩
    induction bx using Quot.ind with
    | _ pb =>
      let W1 := openInter pb.U U
      have hx1 : W1.1 x := ⟨pb.hx, hxU⟩
      have h1U : OpenLe W1 U := fun _ h => h.2
      have h1pb : OpenLe W1 pb.U := fun _ h => h.1
      have hdiff_germ : (germ C.toPresheaf x hx1).toFun
          ((C.sec W1).add ((g.app W1).toFun ((B.res h1pb).toFun pb.s))
            ((C.sec W1).neg ((C.res h1U).toFun c))) = (stalkAb C.toPresheaf x).zero := by
        rw [(germ C.toPresheaf x hx1).map_add, abHom_map_neg]
        have hn := congrArg (fun m => m.toFun pb.s) (g.nat h1pb)
        dsimp only [abComp] at hn
        rw [← hn, ← stalkAb_res_eq C.toPresheaf x h1pb hx1 ((g.app pb.U).toFun pb.s),
          ← stalkAb_res_eq C.toPresheaf x h1U hx1 c]
        change (stalkAb C.toPresheaf x).add ((stalkMap g x).toFun (Quot.mk (StalkRel B.toPresheaf x) pb))
          ((stalkAb C.toPresheaf x).neg ((germ C.toPresheaf x hxU).toFun c)) = _
        rw [hbx, (stalkAb C.toPresheaf x).add_neg]
      rcases (stalkAb_eq_zero_iff C.toPresheaf x _).mp hdiff_germ with ⟨W0, hx0, h01, hzero⟩
      have hW0U : OpenLe W0 U := fun y hy => h1U y (h01 y hy)
      have hW0pb : OpenLe W0 pb.U := fun y hy => h1pb y (h01 y hy)
      let b0 : (B.sec W0).Carrier := (B.res hW0pb).toFun pb.s
      have hb0 : (g.app W0).toFun b0 = (C.res hW0U).toFun c := by
        rw [(C.res h01).map_add, abHom_map_neg] at hzero
        have h1 := congrArg (fun t => (C.sec W0).add t ((C.res h01).toFun ((C.res h1U).toFun c))) hzero
        rw [(C.sec W0).add_assoc, ab_neg_add, ab_add_zero, (C.sec W0).zero_add] at h1
        have hn := congrArg (fun m => m.toFun ((B.res h1pb).toFun pb.s)) (g.nat h01)
        have hcB := congrArg (fun m => m.toFun pb.s) (B.res_comp h1pb h01)
        have hcC := congrArg (fun m => m.toFun c) (C.res_comp h1U h01)
        dsimp only [abComp] at hn hcB hcC
        rw [show b0 = (B.res h01).toFun ((B.res h1pb).toFun pb.s) from hcB.symm, ← hn, h1, hcC]
      let J := openInter m.V W0
      have hJm : OpenLe J m.V := fun _ h => h.1
      have hJW0 : OpenLe J W0 := fun _ h => h.2
      let diff : (B.sec J).Carrier :=
        (B.sec J).add ((B.res hJm).toFun m.s) ((B.sec J).neg ((B.res hJW0).toFun b0))
      have hgd : (g.app J).toFun diff = (C.sec J).zero := by
        dsimp only [diff]
        rw [(g.app J).map_add, abHom_map_neg]
        have hn1 := congrArg (fun u => u.toFun m.s) (g.nat hJm)
        have hn2 := congrArg (fun m => m.toFun b0) (g.nat hJW0)
        have hc1 := congrArg (fun m => m.toFun c) (C.res_comp m.hVU hJm)
        have hc2 := congrArg (fun m => m.toFun c) (C.res_comp hW0U hJW0)
        dsimp only [abComp] at hn1 hn2 hc1 hc2
        rw [← hn1, m.hg, hc1, ← hn2, hb0, hc2, (C.sec J).add_neg]
      rcases sheaf_left_exact_sec f g hinj hex J diff hgd with ⟨aJ, haJ⟩
      rcases hA W0 J hJW0 aJ with ⟨a0, ha0⟩
      let b1 : (B.sec W0).Carrier := (B.sec W0).add b0 ((f.app W0).toFun a0)
      have hb1 : (g.app W0).toFun b1 = (C.res hW0U).toFun c := by
        dsimp only [b1]
        rw [(g.app W0).map_add, hb0]
        have hgf : (g.app W0).toFun ((f.app W0).toFun a0) = (C.sec W0).zero := by
          have hgerm0 : ∀ y : X.Pt, W0.1 y →
              ∃ (Vy : OpenSet X) (_ : Vy.1 y) (hVy : OpenLe Vy W0),
                (C.res hVy).toFun ((g.app W0).toFun ((f.app W0).toFun a0)) = (C.sec Vy).zero := by
            intro y hy
            exact (stalkAb_eq_zero_iff C.toPresheaf y ⟨W0, hy, (g.app W0).toFun ((f.app W0).toFun a0)⟩).mp
              ((hex y).1 ((germ A.toPresheaf y hy).toFun a0))
          let Iy := { y : X.Pt // W0.1 y }
          exact C.locality (fun i : Iy => Classical.choose (hgerm0 i.1 i.2))
            (fun i => Classical.choose (Classical.choose_spec (Classical.choose_spec (hgerm0 i.1 i.2))))
            (fun y hy => ⟨⟨y, hy⟩, Classical.choose (Classical.choose_spec (hgerm0 y hy))⟩)
            _ _ (fun i =>
              (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hgerm0 i.1 i.2)))).trans
                (abHom_map_zero _).symm)
        rw [hgf, ab_add_zero]
      have hagree : (B.res hJm).toFun m.s = (B.res hJW0).toFun b1 := by
        dsimp only [b1]
        rw [(B.res hJW0).map_add]
        have hn := congrArg (fun m => m.toFun a0) (f.nat hJW0)
        dsimp only [abComp] at hn
        rw [hn, ha0, haJ]
        dsimp only [diff]
        rw [(B.sec J).add_comm ((B.res hJW0).toFun b0) _, (B.sec J).add_assoc, ab_neg_add, ab_add_zero]
      let V' := openUnion m.V W0
      have hV'U : OpenLe V' U := fun y hy => by
        rcases hy with h | h; exact m.hVU y h; exact hW0U y h
      let cov2 : Bool → OpenSet X := fun b => if b then m.V else W0
      have hle2 : ∀ b : Bool, OpenLe (cov2 b) V' := fun b y hy => by
        cases b; exact Or.inr hy; exact Or.inl hy
      have hcov2 : ∀ y, V'.1 y → ∃ b : Bool, (cov2 b).1 y := fun y hy => by
        rcases hy with h | h; exact ⟨true, h⟩; exact ⟨false, h⟩
      let s2 : ∀ b : Bool, (B.sec (cov2 b)).Carrier := fun b =>
        match b with
        | true => m.s
        | false => b1
      have hcompat2 : ∀ b₁ b₂ : Bool,
          (B.res (show OpenLe (openInter (cov2 b₁) (cov2 b₂)) (cov2 b₁) from fun _ h => h.1)).toFun (s2 b₁) =
          (B.res (show OpenLe (openInter (cov2 b₁) (cov2 b₂)) (cov2 b₂) from fun _ h => h.2)).toFun (s2 b₂) := by
        intro b₁ b₂
        cases b₁ <;> cases b₂
        · rfl
        · exact (congrArg (fun t => (B.res (show OpenLe (openInter W0 m.V) J from fun _ h => ⟨h.2, h.1⟩)).toFun t) hagree.symm).trans
            (by
              have c1 := congrArg (fun u => u.toFun m.s)
                (B.res_comp hJm (show OpenLe (openInter W0 m.V) J from fun _ h => ⟨h.2, h.1⟩))
              dsimp only [abComp] at c1; exact c1) |> fun h => by
            have c2 := congrArg (fun m => m.toFun b1)
              (B.res_comp hJW0 (show OpenLe (openInter W0 m.V) J from fun _ h => ⟨h.2, h.1⟩))
            dsimp only [abComp] at c2
            exact c2.symm.trans h
        · exact hagree
        · rfl
      rcases B.gluing cov2 hle2 hcov2 s2 hcompat2 with ⟨s', hs'⟩
      have hg' : (g.app V').toFun s' = (C.res hV'U).toFun c := by
        apply C.locality cov2 hle2 hcov2
        intro b
        have hn := congrArg (fun m => m.toFun s') (g.nat (hle2 b))
        have hc := congrArg (fun m => m.toFun c) (C.res_comp hV'U (hle2 b))
        dsimp only [abComp] at hn hc
        rw [hn, hs' b, hc]
        cases b
        · exact hb1
        · exact m.hg
      let m' : PartialLift g U c := ⟨V', hV'U, s', hg'⟩
      have hmm' : m ≤ m' := ⟨hle2 true, hs' true⟩
      have hm'm : m' ≤ m := hmax.2 trivial hmm'
      rcases hm'm with ⟨hV'm, _⟩
      exact hV'm x (Or.inr hx0)
  have heq : m.V = U := Subtype.ext (funext fun x => propext ⟨m.hVU x, hUmV x⟩)
  refine ⟨heq ▸ m.s, ?_⟩
  have hgen : ∀ (V : OpenSet X) (hVU : OpenLe V U) (hV : V = U) (s : (B.sec V).Carrier),
      (g.app V).toFun s = (C.res hVU).toFun c → (g.app U).toFun (hV ▸ s) = c := by
    intro V hVU hV s hs
    cases hV
    exact hs.trans (congrArg (fun u => u.toFun c) (C.res_id U))
  exact hgen m.V m.hVU heq m.s m.hg

/-- Kernel subsheaf `ker(f)` of a sheaf morphism `f : F → G`. -/
private def kerSheaf {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) : Sheaf X where
  sec U := {
    Carrier := { s : (F.sec U).Carrier // (f.app U).toFun s = (G.sec U).zero }
    zero := ⟨(F.sec U).zero, abHom_map_zero (f.app U)⟩
    add a b := ⟨(F.sec U).add a.1 b.1, by
      rw [(f.app U).map_add, a.2, b.2, (G.sec U).zero_add]⟩
    neg a := ⟨(F.sec U).neg a.1, by
      rw [abHom_map_neg, a.2, ab_neg_zero]⟩
    add_assoc a b c := Subtype.ext ((F.sec U).add_assoc a.1 b.1 c.1)
    zero_add a := Subtype.ext ((F.sec U).zero_add a.1)
    add_comm a b := Subtype.ext ((F.sec U).add_comm a.1 b.1)
    add_neg a := Subtype.ext ((F.sec U).add_neg a.1)
  }
  res {U V} h := {
    toFun a := ⟨(F.res h).toFun a.1, by
      have hn := congrArg (fun m => m.toFun a.1) (f.nat h)
      dsimp only [abComp] at hn
      rw [← hn, a.2, abHom_map_zero]⟩
    map_add a b := Subtype.ext ((F.res h).map_add a.1 b.1)
  }
  res_id U := abHom_ext fun a => Subtype.ext (congrArg (fun m => m.toFun a.1) (F.res_id U))
  res_comp hVU hWV := abHom_ext fun a => Subtype.ext (congrArg (fun m => m.toFun a.1) (F.res_comp hVU hWV))
  locality cov hle hcov s t heq := Subtype.ext (F.locality cov hle hcov s.1 t.1 (fun i => congrArg Subtype.val (heq i)))
  gluing cov hle hcov s hcompat := by
    rcases F.gluing cov hle hcov (fun i => (s i).1) (fun i j => congrArg Subtype.val (hcompat i j)) with ⟨t, ht⟩
    have hft : (f.app _).toFun t = (G.sec _).zero := by
      apply G.locality cov hle hcov
      intro i
      have hn := congrArg (fun m => m.toFun t) (f.nat (hle i))
      dsimp only [abComp] at hn
      rw [hn, ht i, (s i).2, abHom_map_zero]
    exact ⟨⟨t, hft⟩, fun i => Subtype.ext (ht i)⟩

private def kerSheafIncl {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) :
    SheafHom (kerSheaf f) F where
  app _ := { toFun a := a.1, map_add _ _ := rfl }
  nat _ := rfl

private theorem kerSheafIncl_injective {X : TopSpace} {F G : Sheaf X} (f : SheafHom F G) :
    SheafInjective (kerSheafIncl f) := by
  intro x a b hab
  induction a using Quot.ind with
  | _ pa => induction b using Quot.ind with
    | _ pb =>
      have hdiff : (germ F.toPresheaf x (show (openInter pa.U pb.U).1 x from ⟨pa.hx, pb.hx⟩)).toFun
          ((F.sec (openInter pa.U pb.U)).add
            ((F.res (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1)).toFun pa.s.1)
            ((F.sec (openInter pa.U pb.U)).neg
              ((F.res (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s.1))) =
          (stalkAb F.toPresheaf x).zero := by
        rw [(germ F.toPresheaf x _).map_add, abHom_map_neg,
          ← stalkAb_res_eq F.toPresheaf x _ _ pa.s.1,
          ← stalkAb_res_eq F.toPresheaf x _ _ pb.s.1]
        have h1 : (germ F.toPresheaf x pa.hx).toFun pa.s.1 =
            (stalkMap (kerSheafIncl f) x).toFun (Quot.mk (StalkRel (kerSheaf f).toPresheaf x) pa) := rfl
        have h2 : (germ F.toPresheaf x pb.hx).toFun pb.s.1 =
            (stalkMap (kerSheafIncl f) x).toFun (Quot.mk (StalkRel (kerSheaf f).toPresheaf x) pb) := rfl
        rw [h1, h2, hab, (stalkAb F.toPresheaf x).add_neg]
      rcases (stalkAb_eq_zero_iff F.toPresheaf x _).mp hdiff with ⟨W, hxW, hW, hzero⟩
      apply Quot.sound
      refine ⟨W, hxW, fun y hy => (hW y hy).1, fun y hy => (hW y hy).2, Subtype.ext ?_⟩
      rw [(F.res hW).map_add, abHom_map_neg] at hzero
      have h1 := congrArg (fun t => (F.sec W).add t
        ((F.res hW).toFun ((F.res (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2)).toFun pb.s.1))) hzero
      rw [(F.sec W).add_assoc, ab_neg_add, ab_add_zero, (F.sec W).zero_add] at h1
      have c1 := congrArg (fun m => m.toFun pa.s.1)
        (F.res_comp (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1) hW)
      have c2 := congrArg (fun m => m.toFun pb.s.1)
        (F.res_comp (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2) hW)
      dsimp only [abComp] at c1 c2
      exact c1.symm.trans (h1.trans c2)

private def kerSheafLift {X : TopSpace} {H F G : Sheaf X}
    (f : SheafHom F G) (g : SheafHom H F) (hcomp : sheafComp f g = sheafZero H G) :
    SheafHom H (kerSheaf f) where
  app U := {
    toFun s := ⟨(g.app U).toFun s, congrArg (fun m => (m.app U).toFun s) hcomp⟩
    map_add s t := Subtype.ext ((g.app U).map_add s t)
  }
  nat h := abHom_ext fun s => Subtype.ext (congrArg (fun m => m.toFun s) (g.nat h))

private theorem kerSheaf_exact_at {X : TopSpace} (L : SheafComplex X) (n : Int) :
    SheafExact (kerSheafIncl (L.d n)) (kerSheafLift (L.d (n + 1)) (L.d n) (L.d_comp n)) := by
  intro x
  constructor
  · intro a
    induction a using Quot.ind with
    | _ pa =>
      apply (stalkAb_eq_zero_iff (kerSheaf (L.d (n + 1))).toPresheaf x _).mpr
      refine ⟨pa.U, pa.hx, fun _ h => h, Subtype.ext ?_⟩
      dsimp only [kerSheaf, kerSheafLift, kerSheafIncl]
      rw [pa.s.2, abHom_map_zero]
  · intro b hb
    induction b using Quot.ind with
    | _ pb =>
      rcases (stalkAb_eq_zero_iff (kerSheaf (L.d (n + 1))).toPresheaf x _).mp hb with ⟨W, hxW, hW, hzW⟩
      have hsec0 : ((L.d n).app W).toFun (((L.obj n).res hW).toFun pb.s) = ((L.obj (n + 1)).sec W).zero := by
        have hn := congrArg (fun m => m.toFun pb.s) ((L.d n).nat hW)
        dsimp only [abComp] at hn
        rw [← hn]
        exact congrArg Subtype.val hzW
      refine ⟨Quot.mk (StalkRel (kerSheaf (L.d n)).toPresheaf x) ⟨W, hxW, ⟨((L.obj n).res hW).toFun pb.s, hsec0⟩⟩, ?_⟩
      exact (stalkAb_res_eq (L.obj n).toPresheaf x hW hxW pb.s).symm

private theorem kerSheafLift_surjective_of_acyclic {X : TopSpace} (L : SheafComplex X)
    (hacyc : Acyclic L) (n : Int) :
    SheafSurjective (kerSheafLift (L.d (n + 1)) (L.d n) (L.d_comp n)) := by
  intro x c
  induction c using Quot.ind with
  | _ pc =>
    have hdz : ((stalkComplex L x).d (n + 1)).toFun (Quot.mk (StalkRel (L.obj (n + 1)).toPresheaf x) ⟨pc.U, pc.hx, pc.s.1⟩) =
        ((stalkComplex L x).obj (n + 1 + 1)).zero := by
      apply (stalkAb_eq_zero_iff (L.obj (n + 1 + 1)).toPresheaf x _).mpr
      refine ⟨pc.U, pc.hx, fun _ h => h, ?_⟩
      change ((L.obj (n + 1 + 1)).res _).toFun (((L.d (n + 1)).app pc.U).toFun pc.s.1) = _
      rw [pc.s.2, abHom_map_zero]
    rcases hacyc x (n + 1) _ hdz with ⟨y, hy⟩
    have hcast : n + 1 - 1 = n := by omega
    have hgen : ∀ (k : Int) (hk : k + 1 = n + 1) (u : (stalkAb (L.obj k).toPresheaf x).Carrier),
        (stalkMap (L.d k) x).toFun u = hk.symm ▸ Quot.mk (StalkRel (L.obj (n + 1)).toPresheaf x) ⟨pc.U, pc.hx, pc.s.1⟩ →
        ∃ v : (stalkAb (L.obj n).toPresheaf x).Carrier,
          (stalkMap (kerSheafLift (L.d (n + 1)) (L.d n) (L.d_comp n)) x).toFun v =
          Quot.mk (StalkRel (kerSheaf (L.d (n + 1))).toPresheaf x) pc := by
      intro k hk u hu
      have hkn : k = n := by omega
      cases hkn
      refine ⟨u, ?_⟩
      apply kerSheafIncl_injective (L.d (n + 1)) x
      have hcomp : (stalkMap (kerSheafIncl (L.d (n + 1))) x).toFun
          ((stalkMap (kerSheafLift (L.d (n + 1)) (L.d n) (L.d_comp n)) x).toFun u) =
          (stalkMap (L.d n) x).toFun u := by
        induction u using Quot.ind with
        | _ pu => rfl
      rw [hcomp]; exact hu
    exact hgen (n + 1 - 1) (Int.sub_add_cancel (n + 1) 1) y hy

/-- In flabby dimension `≤ d`, every cocycle sheaf `ker(d^n)` of an acyclic complex
    of flabby sheaves is flabby. -/
private theorem flabby_acyclic_ker_flabby {X : TopSpace} {d : Nat} (hd : HasFlabbyDim X d)
    (L : SheafComplex X) (hacyc : Acyclic L) (hflab : ∀ n, Flabby (L.obj n)) (n : Int) :
    Flabby (kerSheaf (L.d n)) := by
  cases d with
  | zero =>
    let F := kerSheaf (L.d n)
    exact hd (fun _ => F) (fun _ => sheafId F)
      (fun x a b h => by rw [stalkMap_id, stalkMap_id] at h; exact h)
      (fun x b => ⟨b, stalkMap_id F x b⟩)
      (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)
  | succ d' =>
    let objs : Fin (d' + 3) → Sheaf X := fun j =>
      if j.val = 0 then kerSheaf (L.d (n - ((d' + 1 : Nat) : Int)))
      else if j.val = d' + 2 then kerSheaf (L.d n)
      else L.obj (n - ((d' + 2 : Nat) : Int) + (j.val : Int))
    have hobjs_0 : ∀ j : Fin (d' + 3), j.val = 0 → objs j = kerSheaf (L.d (n - ((d' + 1 : Nat) : Int))) := by
      intro j hj; dsimp only [objs]; rw [if_pos hj]
    have hobjs_last : ∀ j : Fin (d' + 3), j.val = d' + 2 → objs j = kerSheaf (L.d n) := by
      intro j hj; dsimp only [objs]; rw [if_neg (by omega), if_pos hj]
    have hobjs_mid : ∀ j : Fin (d' + 3), j.val ≠ 0 → j.val ≠ d' + 2 →
        objs j = L.obj (n - ((d' + 2 : Nat) : Int) + (j.val : Int)) := by
      intro j h1 h2; dsimp only [objs]; rw [if_neg h1, if_neg h2]
    let deg : Fin (d' + 2) → Int := fun i => n - ((d' + 2 : Nat) : Int) + (i.val : Int)
    let maps : ∀ i : Fin (d' + 2), SheafHom (objs i.castSucc) (objs i.succ) := fun i =>
      if hi0 : i.val = 0 then
        castSheafHom
          (hobjs_0 i.castSucc (by simp only [Fin.val_castSucc]; exact hi0)).symm
          ((hobjs_mid i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)).trans
            (congrArg L.obj (by simp only [Fin.val_succ]; omega))).symm
          (kerSheafIncl (L.d (n - ((d' + 1 : Nat) : Int))))
      else if hilast : i.val = d' + 1 then
        castSheafHom
          ((hobjs_mid i.castSucc (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)).trans
            (congrArg L.obj (by simp only [Fin.val_castSucc]; omega))).symm
          ((hobjs_last i.succ (by simp only [Fin.val_succ]; omega)).trans
            (congrArg (fun m => kerSheaf (L.d m)) (by omega : n = n - 1 + 1))).symm
          (kerSheafLift (L.d (n - 1 + 1)) (L.d (n - 1)) (L.d_comp (n - 1)))
      else
        castSheafHom
          ((hobjs_mid i.castSucc (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)).trans rfl).symm
          ((hobjs_mid i.succ (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)).trans
            (congrArg L.obj (by simp only [Fin.val_succ, deg]; omega))).symm
          (L.d (deg i))
    have hcast_inj : ∀ {A₁ A₂ B₁ B₂ : Sheaf X} (hA : A₁ = A₂) (hB : B₁ = B₂) (f : SheafHom A₁ B₁),
        SheafInjective f → SheafInjective (castSheafHom hA hB f) := by
      intro _ _ _ _ hA hB _ h; cases hA; cases hB; exact h
    have hcast_surj : ∀ {A₁ A₂ B₁ B₂ : Sheaf X} (hA : A₁ = A₂) (hB : B₁ = B₂) (f : SheafHom A₁ B₁),
        SheafSurjective f → SheafSurjective (castSheafHom hA hB f) := by
      intro _ _ _ _ hA hB _ h; cases hA; cases hB; exact h
    have hcast_exact : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : Sheaf X} (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (f : SheafHom A₁ B₁) (g : SheafHom B₁ C₁),
        SheafExact f g → SheafExact (castSheafHom hA hB f) (castSheafHom hB hC g) := by
      intro _ _ _ _ _ _ hA hB hC _ _ h; cases hA; cases hB; cases hC; exact h
    have h_exact_d : ∀ k : Int, SheafExact (L.d k) (L.d (k + 1)) := by
      intro k x
      constructor
      · intro a
        rw [stalkMap_comp, L.d_comp k, stalkMap_zero]
      · intro b hb
        rcases hacyc x (k + 1) b hb with ⟨y, hy⟩
        have hgen : ∀ (m : Int) (hm : m + 1 = k + 1) (u : (stalkAb (L.obj m).toPresheaf x).Carrier),
            (stalkMap (L.d m) x).toFun u = hm.symm ▸ b → ∃ v, (stalkMap (L.d k) x).toFun v = b := by
          intro m hm u hu
          have hmk : m = k := by omega
          cases hmk
          exact ⟨u, hu⟩
        exact hgen (k + 1 - 1) (Int.sub_add_cancel (k + 1) 1) y hy
    have h_exact_incl_d : ∀ k : Int, SheafExact (kerSheafIncl (L.d k)) (L.d k) := by
      intro k x
      constructor
      · intro a
        induction a using Quot.ind with
        | _ pa =>
          apply (stalkAb_eq_zero_iff (L.obj (k + 1)).toPresheaf x _).mpr
          refine ⟨pa.U, pa.hx, fun _ h => h, ?_⟩
          change ((L.obj (k + 1)).res _).toFun (((L.d k).app pa.U).toFun pa.s.1) = _
          rw [pa.s.2, abHom_map_zero]
      · intro b hb
        induction b using Quot.ind with
        | _ pb =>
          rcases (stalkAb_eq_zero_iff (L.obj (k + 1)).toPresheaf x _).mp hb with ⟨W, hxW, hW, hzW⟩
          have hsec0 : ((L.d k).app W).toFun (((L.obj k).res hW).toFun pb.s) = ((L.obj (k + 1)).sec W).zero := by
            have hn := congrArg (fun m => m.toFun pb.s) ((L.d k).nat hW)
            dsimp only [abComp] at hn
            rw [← hn]; exact hzW
          refine ⟨Quot.mk (StalkRel (kerSheaf (L.d k)).toPresheaf x) ⟨W, hxW, ⟨((L.obj k).res hW).toFun pb.s, hsec0⟩⟩, ?_⟩
          exact (stalkAb_res_eq (L.obj k).toPresheaf x hW hxW pb.s).symm
    have h_exact_d_lift : ∀ k : Int,
        SheafExact (L.d k) (kerSheafLift (L.d (k + 1 + 1)) (L.d (k + 1)) (L.d_comp (k + 1))) := by
      intro k x
      have hcomp_lift : ∀ u, (stalkMap (kerSheafIncl (L.d (k + 1 + 1))) x).toFun
          ((stalkMap (kerSheafLift (L.d (k + 1 + 1)) (L.d (k + 1)) (L.d_comp (k + 1))) x).toFun u) =
          (stalkMap (L.d (k + 1)) x).toFun u := fun u => by
        induction u using Quot.ind with
        | _ _ => rfl
      constructor
      · intro a
        apply kerSheafIncl_injective (L.d (k + 1 + 1)) x
        rw [abHom_map_zero, hcomp_lift, stalkMap_comp, L.d_comp k, stalkMap_zero]
      · intro b hb
        have hdb : (stalkMap (L.d (k + 1)) x).toFun b = (stalkAb (L.obj (k + 1 + 1)).toPresheaf x).zero := by
          have h1 := congrArg (stalkMap (kerSheafIncl (L.d (k + 1 + 1))) x).toFun hb
          rw [abHom_map_zero, hcomp_lift] at h1
          exact h1
        exact (h_exact_d k x).2 b hdb
    have hflab_res := hd objs maps
      (by
        dsimp only [maps]; rw [dif_pos rfl]
        exact hcast_inj _ _ _ (kerSheafIncl_injective _))
      (by
        dsimp only [maps]; rw [dif_neg (by omega), dif_pos rfl]
        exact hcast_surj _ _ _ (kerSheafLift_surjective_of_acyclic L hacyc (n - 1)))
      (by
        intro i
        have hi := i.2
        by_cases hi0 : i.val = 0
        · by_cases hd0 : d' = 0
          · have h1 : i.castSucc.val = 0 := by simp only [Fin.val_castSucc]; exact hi0
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val = d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_pos h1, dif_neg h2a, dif_pos h2b]
            have hgen : ∀ (k₁ k₂ : Int) (hk : k₁ = k₂)
                (eA : kerSheaf (L.d k₁) = objs i.castSucc.castSucc)
                (eB1 : L.obj k₁ = objs i.castSucc.succ)
                (eB2 : L.obj k₂ = objs i.succ.castSucc)
                (eC : kerSheaf (L.d (k₂ + 1)) = objs i.succ.succ),
                SheafExact (castSheafHom eA eB1 (kerSheafIncl (L.d k₁)))
                  (castSheafHom eB2 eC (kerSheafLift (L.d (k₂ + 1)) (L.d k₂) (L.d_comp k₂))) := by
              intro k₁ k₂ hk eA eB1 eB2 eC; subst hk
              exact hcast_exact eA eB1 eC _ _ (kerSheaf_exact_at L k₁)
            exact hgen (n - ((d' + 1 : Nat) : Int)) (n - 1) (by omega) _ _ _ _
          · have h1 : i.castSucc.val = 0 := by simp only [Fin.val_castSucc]; exact hi0
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val ≠ d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_pos h1, dif_neg h2a, dif_neg h2b]
            have hgen : ∀ (k₁ k₂ : Int) (hk : k₁ = k₂)
                (eA : kerSheaf (L.d k₁) = objs i.castSucc.castSucc)
                (eB1 : L.obj k₁ = objs i.castSucc.succ)
                (eB2 : L.obj k₂ = objs i.succ.castSucc)
                (eC : L.obj (k₂ + 1) = objs i.succ.succ),
                SheafExact (castSheafHom eA eB1 (kerSheafIncl (L.d k₁)))
                  (castSheafHom eB2 eC (L.d k₂)) := by
              intro k₁ k₂ hk eA eB1 eB2 eC; subst hk
              exact hcast_exact eA eB1 eC _ _ (h_exact_incl_d k₁)
            exact hgen (n - ((d' + 1 : Nat) : Int)) (deg i.succ)
              (by dsimp only [deg]; simp only [Fin.val_succ]; omega) _ _ _ _
        · by_cases hilast : i.val = d'
          · have h1a : i.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; exact hi0
            have h1b : i.castSucc.val ≠ d' + 1 := by simp only [Fin.val_castSucc]; omega
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val = d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_neg h1a, dif_neg h1b, dif_neg h2a, dif_pos h2b]
            have hgen : ∀ (k₁ k₂ : Int) (hk : k₁ + 1 = k₂)
                (eA : L.obj k₁ = objs i.castSucc.castSucc)
                (eB1 : L.obj (k₁ + 1) = objs i.castSucc.succ)
                (eB2 : L.obj k₂ = objs i.succ.castSucc)
                (eC : kerSheaf (L.d (k₂ + 1)) = objs i.succ.succ),
                SheafExact (castSheafHom eA eB1 (L.d k₁))
                  (castSheafHom eB2 eC (kerSheafLift (L.d (k₂ + 1)) (L.d k₂) (L.d_comp k₂))) := by
              intro k₁ k₂ hk eA eB1 eB2 eC; subst hk
              exact hcast_exact eA eB1 eC _ _ (h_exact_d_lift k₁)
            exact hgen (deg i.castSucc) (n - 1)
              (by dsimp only [deg]; simp only [Fin.val_castSucc]; omega) _ _ _ _
          · have h1a : i.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; exact hi0
            have h1b : i.castSucc.val ≠ d' + 1 := by simp only [Fin.val_castSucc]; omega
            have h2a : i.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
            have h2b : i.succ.val ≠ d' + 1 := by simp only [Fin.val_succ]; omega
            dsimp only [maps]; rw [dif_neg h1a, dif_neg h1b, dif_neg h2a, dif_neg h2b]
            have hgen : ∀ (k₁ k₂ : Int) (hk : k₁ + 1 = k₂)
                (eA : L.obj k₁ = objs i.castSucc.castSucc)
                (eB1 : L.obj (k₁ + 1) = objs i.castSucc.succ)
                (eB2 : L.obj k₂ = objs i.succ.castSucc)
                (eC : L.obj (k₂ + 1) = objs i.succ.succ),
                SheafExact (castSheafHom eA eB1 (L.d k₁))
                  (castSheafHom eB2 eC (L.d k₂)) := by
              intro k₁ k₂ hk eA eB1 eB2 eC; subst hk
              exact hcast_exact eA eB1 eC _ _ (h_exact_d k₁)
            exact hgen (deg i.castSucc) (deg i.succ)
              (by dsimp only [deg]; simp only [Fin.val_castSucc, Fin.val_succ]; omega) _ _ _ _)
      (by
        intro i
        have hi := i.2
        rw [hobjs_mid ⟨i.val + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt hi)⟩ (by dsimp only; omega) (by dsimp only; omega)]
        exact hflab _)
    rw [hobjs_last ⟨d' + 2, Nat.lt_succ_self (d' + 2)⟩ rfl] at hflab_res
    exact hflab_res

/-- In flabby dimension `≤ d`, every acyclic complex of flabby sheaves has acyclic
    sections `Γ(U, L)` on every open set `U`. -/
private theorem flabby_acyclic_sections_acyclic {X : TopSpace} {d : Nat} (hd : HasFlabbyDim X d)
    (L : SheafComplex X) (hacyc : Acyclic L) (hflab : ∀ n, Flabby (L.obj n)) (U : OpenSet X) :
    AbComplexAcyclic (sectionsComplex L U) := by
  intro n z hz
  have hcast : n - 1 + 1 = n := Int.sub_add_cancel n 1
  have hz_cast : ((L.d (n - 1 + 1)).app U).toFun (hcast.symm ▸ z) = ((L.obj (n - 1 + 1 + 1)).sec U).zero := by
    have hgen : ∀ (m : Int) (hm : m = n) (u : ((L.obj n).sec U).Carrier),
        ((L.d n).app U).toFun u = ((L.obj (n + 1)).sec U).zero →
        ((L.d m).app U).toFun (hm.symm ▸ u) = ((L.obj (m + 1)).sec U).zero := by
      intro m hm u hu; cases hm; exact hu
    exact hgen (n - 1 + 1) hcast z hz
  have hker_flab : Flabby (kerSheaf (L.d (n - 1))) :=
    flabby_acyclic_ker_flabby hd L hacyc hflab (n - 1)
  rcases flabby_ses_sections_surj
      (kerSheafIncl (L.d (n - 1)))
      (kerSheafLift (L.d (n - 1 + 1)) (L.d (n - 1)) (L.d_comp (n - 1)))
      (kerSheafIncl_injective _)
      (kerSheafLift_surjective_of_acyclic L hacyc (n - 1))
      (kerSheaf_exact_at L (n - 1))
      hker_flab U ⟨hcast.symm ▸ z, hz_cast⟩ with ⟨y, hy⟩
  exact ⟨y, congrArg Subtype.val hy⟩

/-- Binary product sheaf `F × G`. -/
private def sheafProd {X : TopSpace} (F G : Sheaf X) : Sheaf X where
  sec U := abProd (F.sec U) (G.sec U)
  res h := {
    toFun p := ((F.res h).toFun p.1, (G.res h).toFun p.2)
    map_add p q := Prod.ext ((F.res h).map_add p.1 q.1) ((G.res h).map_add p.2 q.2)
  }
  res_id U := abHom_ext fun p => Prod.ext
    (congrArg (fun m => m.toFun p.1) (F.res_id U))
    (congrArg (fun m => m.toFun p.2) (G.res_id U))
  res_comp hVU hWV := abHom_ext fun p => Prod.ext
    (congrArg (fun m => m.toFun p.1) (F.res_comp hVU hWV))
    (congrArg (fun m => m.toFun p.2) (G.res_comp hVU hWV))
  locality cov hle hcov s t heq := Prod.ext
    (F.locality cov hle hcov s.1 t.1 (fun i => congrArg Prod.fst (heq i)))
    (G.locality cov hle hcov s.2 t.2 (fun i => congrArg Prod.snd (heq i)))
  gluing cov hle hcov s hcompat := by
    rcases F.gluing cov hle hcov (fun i => (s i).1) (fun i j => congrArg Prod.fst (hcompat i j)) with ⟨t1, ht1⟩
    rcases G.gluing cov hle hcov (fun i => (s i).2) (fun i j => congrArg Prod.snd (hcompat i j)) with ⟨t2, ht2⟩
    exact ⟨(t1, t2), fun i => Prod.ext (ht1 i) (ht2 i)⟩

private theorem sheafProd_flabby {X : TopSpace} (F G : Sheaf X)
    (hF : Flabby F) (hG : Flabby G) : Flabby (sheafProd F G) := by
  intro U V h p
  rcases hF U V h p.1 with ⟨a, ha⟩
  rcases hG U V h p.2 with ⟨b, hb⟩
  exact ⟨(a, b), Prod.ext ha hb⟩

/-- Stalk isomorphism `(F × G)_x ≅ F_x × G_x`. -/
private def sheafProdStalkIso {X : TopSpace} (F G : Sheaf X) (x : X.Pt) :
    AbIso (stalkAb (sheafProd F G).toPresheaf x)
      (abProd (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x)) where
  toHom := {
    toFun := Quot.lift
      (fun a => ((germ F.toPresheaf x a.hx).toFun a.s.1, (germ G.toPresheaf x a.hx).toFun a.s.2))
      (by
        intro a b ⟨W, hxW, h1, h2, heq⟩
        exact Prod.ext
          (Quot.sound ⟨W, hxW, h1, h2, congrArg Prod.fst heq⟩)
          (Quot.sound ⟨W, hxW, h1, h2, congrArg Prod.snd heq⟩))
    map_add a b := by
      induction a using Quot.ind with
      | _ pa => induction b using Quot.ind with
        | _ pb => rfl
  }
  invHom := {
    toFun p := Quot.lift (fun a => Quot.lift (fun b =>
        let W := openInter a.U b.U
        Quot.mk (StalkRel (sheafProd F G).toPresheaf x)
          ⟨W, ⟨a.hx, b.hx⟩, ((F.res (show OpenLe W a.U from fun _ h => h.1)).toFun a.s,
            (G.res (show OpenLe W b.U from fun _ h => h.2)).toFun b.s)⟩)
        (by
          intro b₁ b₂ ⟨W0, hx0, h1, h2, heq⟩
          let W := openInter a.U W0
          apply Quot.sound
          refine ⟨W, ⟨a.hx, hx0⟩, fun y hy => ⟨hy.1, h1 y hy.2⟩, fun y hy => ⟨hy.1, h2 y hy.2⟩,
            Prod.ext ?_ ?_⟩
          · have e1 := congrArg (fun m => m.toFun a.s)
              (F.res_comp (show OpenLe (openInter a.U b₁.U) a.U from fun _ h => h.1)
                (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩))
            have e2 := congrArg (fun m => m.toFun a.s)
              (F.res_comp (show OpenLe (openInter a.U b₂.U) a.U from fun _ h => h.1)
                (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩))
            dsimp only [abComp] at e1 e2
            exact e1.trans e2.symm
          · have e1 := congrArg (fun m => m.toFun b₁.s)
              (G.res_comp (show OpenLe (openInter a.U b₁.U) b₁.U from fun _ h => h.2)
                (show OpenLe W (openInter a.U b₁.U) from fun y hy => ⟨hy.1, h1 y hy.2⟩))
            have e2 := congrArg (fun m => m.toFun b₂.s)
              (G.res_comp (show OpenLe (openInter a.U b₂.U) b₂.U from fun _ h => h.2)
                (show OpenLe W (openInter a.U b₂.U) from fun y hy => ⟨hy.1, h2 y hy.2⟩))
            have e1' := congrArg (fun m => m.toFun b₁.s)
              (G.res_comp h1 (show OpenLe W W0 from fun _ h => h.2))
            have e2' := congrArg (fun m => m.toFun b₂.s)
              (G.res_comp h2 (show OpenLe W W0 from fun _ h => h.2))
            dsimp only [abComp] at e1 e2 e1' e2'
            exact e1.trans (e1'.symm.trans ((congrArg (G.res (show OpenLe W W0 from fun _ h => h.2)).toFun heq).trans (e2'.trans e2.symm))))
        p.2)
      (by
        intro a₁ a₂ ⟨W0, hx0, h1, h2, heq⟩
        generalize p.2 = bq
        induction bq using Quot.ind with
        | _ b =>
          let W := openInter W0 b.U
          apply Quot.sound
          refine ⟨W, ⟨hx0, b.hx⟩, fun y hy => ⟨h1 y hy.1, hy.2⟩, fun y hy => ⟨h2 y hy.1, hy.2⟩,
            Prod.ext ?_ ?_⟩
          · have e1 := congrArg (fun m => m.toFun a₁.s)
              (F.res_comp (show OpenLe (openInter a₁.U b.U) a₁.U from fun _ h => h.1)
                (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩))
            have e2 := congrArg (fun m => m.toFun a₂.s)
              (F.res_comp (show OpenLe (openInter a₂.U b.U) a₂.U from fun _ h => h.1)
                (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩))
            have e1' := congrArg (fun m => m.toFun a₁.s)
              (F.res_comp h1 (show OpenLe W W0 from fun _ h => h.1))
            have e2' := congrArg (fun m => m.toFun a₂.s)
              (F.res_comp h2 (show OpenLe W W0 from fun _ h => h.1))
            dsimp only [abComp] at e1 e2 e1' e2'
            exact e1.trans (e1'.symm.trans ((congrArg (F.res (show OpenLe W W0 from fun _ h => h.1)).toFun heq).trans (e2'.trans e2.symm)))
          · have e1 := congrArg (fun m => m.toFun b.s)
              (G.res_comp (show OpenLe (openInter a₁.U b.U) b.U from fun _ h => h.2)
                (show OpenLe W (openInter a₁.U b.U) from fun y hy => ⟨h1 y hy.1, hy.2⟩))
            have e2 := congrArg (fun m => m.toFun b.s)
              (G.res_comp (show OpenLe (openInter a₂.U b.U) b.U from fun _ h => h.2)
                (show OpenLe W (openInter a₂.U b.U) from fun y hy => ⟨h2 y hy.1, hy.2⟩))
            dsimp only [abComp] at e1 e2
            exact e1.trans e2.symm)
      p.1
    map_add p q := by
      rcases p with ⟨a1, b1⟩; rcases q with ⟨a2, b2⟩
      induction a1 using Quot.ind with
      | _ pa1 => induction a2 using Quot.ind with
        | _ pa2 => induction b1 using Quot.ind with
          | _ pb1 => induction b2 using Quot.ind with
            | _ pb2 =>
              let W := openInter (openInter pa1.U pa2.U) (openInter pb1.U pb2.U)
              have hW1 : OpenLe W (openInter (openInter pa1.U pa2.U) (openInter pb1.U pb2.U)) := fun _ h => h
              have hW2 : OpenLe W (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)) :=
                fun _ h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
              apply Quot.sound
              refine ⟨W, ⟨⟨pa1.hx, pa2.hx⟩, ⟨pb1.hx, pb2.hx⟩⟩, hW1, hW2, Prod.ext ?_ ?_⟩
              · dsimp only [sheafProd, abProd]
                rw [AbHom.map_add, AbHom.map_add, AbHom.map_add]
                have hF1 : ∀ (h1 : OpenLe W W) (h2 : OpenLe W (openInter pa1.U pa2.U)) (h3 : OpenLe (openInter pa1.U pa2.U) pa1.U)
                    (h4 : OpenLe W (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)))
                    (h5 : OpenLe (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)) (openInter pa1.U pb1.U))
                    (h6 : OpenLe (openInter pa1.U pb1.U) pa1.U),
                    (F.res h1).toFun ((F.res h2).toFun ((F.res h3).toFun pa1.s)) =
                    (F.res h4).toFun ((F.res h5).toFun ((F.res h6).toFun pa1.s)) := by
                  intro h1 h2 h3 h4 h5 h6
                  have e1 := congrArg (fun m => m.toFun ((F.res h2).toFun ((F.res h3).toFun pa1.s))) (F.res_id W)
                  have e2 := congrArg (fun m => m.toFun pa1.s) (F.res_comp h3 h2)
                  have e3 := congrArg (fun m => m.toFun pa1.s) (F.res_comp h6 h5)
                  have e4 := congrArg (fun m => m.toFun pa1.s) (F.res_comp (fun x hx => h6 x (h5 x hx)) h4)
                  dsimp only [abComp, abId] at e1 e2 e3 e4
                  rw [e1, e2, e3, e4]
                have hF2 : ∀ (h1 : OpenLe W W) (h2 : OpenLe W (openInter pa1.U pa2.U)) (h3 : OpenLe (openInter pa1.U pa2.U) pa2.U)
                    (h4 : OpenLe W (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)))
                    (h5 : OpenLe (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)) (openInter pa2.U pb2.U))
                    (h6 : OpenLe (openInter pa2.U pb2.U) pa2.U),
                    (F.res h1).toFun ((F.res h2).toFun ((F.res h3).toFun pa2.s)) =
                    (F.res h4).toFun ((F.res h5).toFun ((F.res h6).toFun pa2.s)) := by
                  intro h1 h2 h3 h4 h5 h6
                  have e1 := congrArg (fun m => m.toFun ((F.res h2).toFun ((F.res h3).toFun pa2.s))) (F.res_id W)
                  have e2 := congrArg (fun m => m.toFun pa2.s) (F.res_comp h3 h2)
                  have e3 := congrArg (fun m => m.toFun pa2.s) (F.res_comp h6 h5)
                  have e4 := congrArg (fun m => m.toFun pa2.s) (F.res_comp (fun x hx => h6 x (h5 x hx)) h4)
                  dsimp only [abComp, abId] at e1 e2 e3 e4
                  rw [e1, e2, e3, e4]
                rw [hF1, hF2]
              · dsimp only [sheafProd, abProd]
                rw [AbHom.map_add, AbHom.map_add, AbHom.map_add]
                have hG1 : ∀ (h1 : OpenLe W W) (h2 : OpenLe W (openInter pb1.U pb2.U)) (h3 : OpenLe (openInter pb1.U pb2.U) pb1.U)
                    (h4 : OpenLe W (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)))
                    (h5 : OpenLe (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)) (openInter pa1.U pb1.U))
                    (h6 : OpenLe (openInter pa1.U pb1.U) pb1.U),
                    (G.res h1).toFun ((G.res h2).toFun ((G.res h3).toFun pb1.s)) =
                    (G.res h4).toFun ((G.res h5).toFun ((G.res h6).toFun pb1.s)) := by
                  intro h1 h2 h3 h4 h5 h6
                  have e1 := congrArg (fun m => m.toFun ((G.res h2).toFun ((G.res h3).toFun pb1.s))) (G.res_id W)
                  have e2 := congrArg (fun m => m.toFun pb1.s) (G.res_comp h3 h2)
                  have e3 := congrArg (fun m => m.toFun pb1.s) (G.res_comp h6 h5)
                  have e4 := congrArg (fun m => m.toFun pb1.s) (G.res_comp (fun x hx => h6 x (h5 x hx)) h4)
                  dsimp only [abComp, abId] at e1 e2 e3 e4
                  rw [e1, e2, e3, e4]
                have hG2 : ∀ (h1 : OpenLe W W) (h2 : OpenLe W (openInter pb1.U pb2.U)) (h3 : OpenLe (openInter pb1.U pb2.U) pb2.U)
                    (h4 : OpenLe W (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)))
                    (h5 : OpenLe (openInter (openInter pa1.U pb1.U) (openInter pa2.U pb2.U)) (openInter pa2.U pb2.U))
                    (h6 : OpenLe (openInter pa2.U pb2.U) pb2.U),
                    (G.res h1).toFun ((G.res h2).toFun ((G.res h3).toFun pb2.s)) =
                    (G.res h4).toFun ((G.res h5).toFun ((G.res h6).toFun pb2.s)) := by
                  intro h1 h2 h3 h4 h5 h6
                  have e1 := congrArg (fun m => m.toFun ((G.res h2).toFun ((G.res h3).toFun pb2.s))) (G.res_id W)
                  have e2 := congrArg (fun m => m.toFun pb2.s) (G.res_comp h3 h2)
                  have e3 := congrArg (fun m => m.toFun pb2.s) (G.res_comp h6 h5)
                  have e4 := congrArg (fun m => m.toFun pb2.s) (G.res_comp (fun x hx => h6 x (h5 x hx)) h4)
                  dsimp only [abComp, abId] at e1 e2 e3 e4
                  rw [e1, e2, e3, e4]
                rw [hG1, hG2]
  }
  left_inv a := by
    induction a using Quot.ind with
    | _ pa =>
      apply Quot.sound
      refine ⟨pa.U, pa.hx, fun _ h => ⟨h, h⟩, fun _ h => h, Prod.ext ?_ ?_⟩
      · exact congrArg (fun m => m.toFun pa.s.1)
          (F.res_comp (show OpenLe (openInter pa.U pa.U) pa.U from fun _ h => h.1)
            (show OpenLe pa.U (openInter pa.U pa.U) from fun _ h => ⟨h, h⟩))
      · exact congrArg (fun m => m.toFun pa.s.2)
          (G.res_comp (show OpenLe (openInter pa.U pa.U) pa.U from fun _ h => h.2)
            (show OpenLe pa.U (openInter pa.U pa.U) from fun _ h => ⟨h, h⟩))
  right_inv p := by
    rcases p with ⟨a, b⟩
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb =>
        exact Prod.ext
          (stalkAb_res_eq F.toPresheaf x (show OpenLe (openInter pa.U pb.U) pa.U from fun _ h => h.1) ⟨pa.hx, pb.hx⟩ pa.s).symm
          (stalkAb_res_eq G.toPresheaf x (show OpenLe (openInter pa.U pb.U) pb.U from fun _ h => h.2) ⟨pa.hx, pb.hx⟩ pb.s).symm

/-- Mapping cone of a morphism of sheaf complexes `ψ : L₁ → L₂`. -/
private def sheafCone {X : TopSpace} {L₁ L₂ : SheafComplex X} (ψ : ComplexMor L₁ L₂) :
    SheafComplex X where
  obj n := sheafProd (L₁.obj (n + 1)) (L₂.obj n)
  d n := {
    app U := {
      toFun p :=
        (((L₁.obj (n + 1 + 1)).sec U).neg (((L₁.d (n + 1)).app U).toFun p.1),
         ((L₂.obj (n + 1)).sec U).add (((ψ.f (n + 1)).app U).toFun p.1) (((L₂.d n).app U).toFun p.2))
      map_add p q := Prod.ext
        (by dsimp only [sheafProd, abProd]; rw [((L₁.d (n + 1)).app U).map_add, ab_neg_add_dist])
        (by
          dsimp only [sheafProd, abProd]
          rw [((ψ.f (n + 1)).app U).map_add, ((L₂.d n).app U).map_add]
          let G := (L₂.obj (n + 1)).sec U
          have h4 : ∀ a b c d : G.Carrier,
              G.add (G.add a b) (G.add c d) = G.add (G.add a c) (G.add b d) := by
            intro a b c d
            rw [G.add_assoc a b, ← G.add_assoc b c d, G.add_comm b c, G.add_assoc c b d, ← G.add_assoc a c]
          exact h4 _ _ _ _)
    }
    nat h := abHom_ext fun p => Prod.ext
      (by
        dsimp only [abComp, sheafProd]
        rw [abHom_map_neg]
        exact congrArg ((L₁.obj (n + 1 + 1)).sec _).neg
          (congrArg (fun m => m.toFun p.1) ((L₁.d (n + 1)).nat h)))
      (by
        dsimp only [abComp, sheafProd]
        rw [((L₂.obj (n + 1)).res h).map_add]
        have h1 := congrArg (fun m => m.toFun p.1) ((ψ.f (n + 1)).nat h)
        have h2 := congrArg (fun m => m.toFun p.2) ((L₂.d n).nat h)
        dsimp only [abComp] at h1 h2
        rw [h1, h2])
  }
  d_comp n := sheafHom_ext fun U p => Prod.ext
    (by
      dsimp only [sheafComp, sheafZero, abComp, abZero, sheafProd, abProd]
      rw [abHom_map_neg, ab_neg_neg]
      exact congrArg (fun m => (m.app U).toFun p.1) (L₁.d_comp (n + 1)))
    (by
      dsimp only [sheafComp, sheafZero, abComp, abZero, sheafProd, abProd]
      rw [abHom_map_neg, ((L₂.d (n + 1)).app U).map_add]
      have hc1 := congrArg (fun m => (m.app U).toFun p.1) (ψ.comm (n + 1))
      have hc2 := congrArg (fun m => (m.app U).toFun p.2) (L₂.d_comp n)
      dsimp only [sheafComp, sheafZero, abComp, abZero] at hc1 hc2
      rw [hc2, ab_add_zero, ← hc1, ab_neg_add])

/-- On any space of finite flabby dimension `≤ d`, every quasi-isomorphism between
    complexes of flabby sheaves induces a quasi-isomorphism on `Γ(U, -)` for every open `U`. -/
private theorem flabby_quasiIso_sections_quasiIso {X : TopSpace} {d : Nat} (hd : HasFlabbyDim X d)
    (L₁ L₂ : SheafComplex X) (ψ : ComplexMor L₁ L₂)
    (h1 : ∀ n, Flabby (L₁.obj n)) (h2 : ∀ n, Flabby (L₂.obj n))
    (hqi : QuasiIso ψ) (U : OpenSet X) :
    AbComplexQuasiIso (sectionsComplexMor ψ U) := by
  have hcone_flab : ∀ n, Flabby ((sheafCone ψ).obj n) := fun n =>
    sheafProd_flabby _ _ (h1 (n + 1)) (h2 n)
  have hcone_acyc : Acyclic (sheafCone ψ) := by
    intro x
    have hcone_ab : AbComplexAcyclic (abCone (stalkComplexMor ψ x)) :=
      (abComplexQuasiIso_iff_cone_acyclic (stalkComplexMor ψ x)).mp (hqi x)
    have hto_comm : ∀ n, abComp ((abCone (stalkComplexMor ψ x)).d n)
        (sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).toHom =
        abComp (sheafProdStalkIso (L₁.obj (n + 1 + 1)) (L₂.obj (n + 1)) x).toHom
          ((stalkComplex (sheafCone ψ) x).d n) := fun n => abHom_ext fun a => by
      induction a using Quot.ind with
      | _ pa =>
        apply Prod.ext
        · dsimp only [abComp, sheafProdStalkIso, stalkComplex, sheafCone, abCone, stalkComplexMor]
          exact (abHom_map_neg (germ (L₁.obj (n + 1 + 1)).toPresheaf x pa.hx) _).symm
        · dsimp only [abComp, sheafProdStalkIso, stalkComplex, sheafCone, abCone, stalkComplexMor]
          exact ((germ (L₂.obj (n + 1)).toPresheaf x pa.hx).map_add _ _).symm
    let toM : AbComplexMor (stalkComplex (sheafCone ψ) x) (abCone (stalkComplexMor ψ x)) :=
      ⟨fun n => (sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).toHom, hto_comm⟩
    let invM : AbComplexMor (abCone (stalkComplexMor ψ x)) (stalkComplex (sheafCone ψ) x) := {
      f n := (sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).invHom
      comm n := abHom_ext fun p => by
        dsimp only [abComp]
        have h1 := (sheafProdStalkIso (L₁.obj (n + 1 + 1)) (L₂.obj (n + 1)) x).left_inv
          (((stalkComplex (sheafCone ψ) x).d n).toFun
            ((sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).invHom.toFun p))
        have h2 := congrArg (fun m => m.toFun ((sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).invHom.toFun p))
          (hto_comm n)
        dsimp only [abComp] at h2
        rw [(sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).right_inv p] at h2
        rw [← h1, ← h2]
    }
    let iso : AbComplexIso (abCone (stalkComplexMor ψ x)) (stalkComplex (sheafCone ψ) x) := {
      toMor := invM
      invMor := toM
      left_inv n b := (sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).right_inv b
      right_inv n a := (sheafProdStalkIso (L₁.obj (n + 1)) (L₂.obj n) x).left_inv a
    }
    exact abComplexAcyclic_of_iso iso hcone_ab
  have hsec_acyc : AbComplexAcyclic (sectionsComplex (sheafCone ψ) U) :=
    flabby_acyclic_sections_acyclic hd (sheafCone ψ) hcone_acyc hcone_flab U
  exact (abComplexQuasiIso_iff_cone_acyclic (sectionsComplexMor ψ U)).mpr hsec_acyc

private theorem godementRes_kflabby {X : TopSpace} {d : Nat} (hd : HasFlabbyDim X d)
    (K : SheafComplex X) : KFlabby (godementRes d K) :=
  ⟨godementRes_obj_flabby hd K,
   fun hacyc U => flabby_acyclic_sections_acyclic hd (godementRes d K) hacyc (godementRes_obj_flabby hd K) U⟩

/-! ### 6. Stalkwise Split-Exactness, Quasi-Isomorphisms, K-Flatness, and Main Proof -/

private def sheafFinProdStalkToHom {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X) (x : X.Pt) :
    AbHom (stalkAb (sheafFinProd m F).toPresheaf x) (finProdAb m fun q => stalkAb (F q).toPresheaf x) where
  toFun := Quot.lift (fun rep q => (germ (F q).toPresheaf x rep.hx).toFun (rep.s q)) (by
    intro pa pb ⟨W, hxW, h1, h2, heq⟩
    funext q
    exact Quot.sound ⟨W, hxW, h1, h2, congrFun heq q⟩)
  map_add a b := by
    induction a using Quot.ind with
    | _ pa => induction b using Quot.ind with
      | _ pb => funext q; rfl

private theorem sheafFinProdStalkToHom_inj {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X) (x : X.Pt)
    (a b : (stalkAb (sheafFinProd m F).toPresheaf x).Carrier)
    (heq : (sheafFinProdStalkToHom m F x).toFun a = (sheafFinProdStalkToHom m F x).toFun b) :
    a = b := by
  induction a using Quot.ind with
  | _ pa => induction b using Quot.ind with
    | _ pb =>
      have hstalk : ∀ q : Fin m, ∃ (W : OpenSet X) (hxW : W.1 x) (h1 : OpenLe W pa.U) (h2 : OpenLe W pb.U),
          ((F q).res h1).toFun (pa.s q) = ((F q).res h2).toFun (pb.s q) := fun q =>
        (stalkAb_eq_iff (F q).toPresheaf x ⟨pa.U, pa.hx, pa.s q⟩ ⟨pb.U, pb.hx, pb.s q⟩).mp (congrFun heq q)
      let W_q : Fin m → Σ U : OpenSet X, PLift (U.1 x) := fun q =>
        ⟨Classical.choose (hstalk q), ⟨Classical.choose (Classical.choose_spec (hstalk q))⟩⟩
      let opens : List (Σ U : OpenSet X, PLift (U.1 x)) :=
        ⟨pa.U, ⟨pa.hx⟩⟩ :: ⟨pb.U, ⟨pb.hx⟩⟩ :: (List.finRange m).map W_q
      let Wpair := openFinInter x opens
      apply Quot.sound
      refine ⟨Wpair.1, Wpair.2.1,
        openFinInter_le x opens ⟨pa.U, ⟨pa.hx⟩⟩ (List.mem_cons_self ..),
        openFinInter_le x opens ⟨pb.U, ⟨pb.hx⟩⟩ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
        funext fun q => ?_⟩
      have hWq : OpenLe Wpair.1 (W_q q).1 :=
        openFinInter_le x opens (W_q q)
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩)))
      rcases Classical.choose_spec (Classical.choose_spec (hstalk q)) with ⟨h1q, h2q, heqq⟩
      have e1 := congrArg (fun u => u.toFun (pa.s q)) ((F q).res_comp h1q hWq)
      have e2 := congrArg (fun u => u.toFun (pb.s q)) ((F q).res_comp h2q hWq)
      dsimp only [abComp] at e1 e2
      exact e1.symm.trans ((congrArg ((F q).res hWq).toFun heqq).trans e2)

private def sheafFinProdStalkInvFun {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X) (x : X.Pt)
    (g : (finProdAb m fun q => stalkAb (F q).toPresheaf x).Carrier) :
    (stalkAb (sheafFinProd m F).toPresheaf x).Carrier :=
  let rep : ∀ q : Fin m, GermRep (F q).toPresheaf x := fun q => Classical.choose (Quot.exists_rep (g q))
  let opens : List (Σ U : OpenSet X, PLift (U.1 x)) :=
    (List.finRange m).map fun q => ⟨(rep q).U, ⟨(rep q).hx⟩⟩
  let Wpair := openFinInter x opens
  Quot.mk (StalkRel (sheafFinProd m F).toPresheaf x)
    ⟨Wpair.1, Wpair.2.1, fun q =>
      ((F q).res (openFinInter_le x opens ⟨(rep q).U, ⟨(rep q).hx⟩⟩
        (List.mem_map.mpr ⟨q, List.mem_finRange q, rfl⟩))).toFun (rep q).s⟩

private theorem sheafFinProdStalk_right_inv {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X) (x : X.Pt)
    (g : (finProdAb m fun q => stalkAb (F q).toPresheaf x).Carrier) :
    (sheafFinProdStalkToHom m F x).toFun (sheafFinProdStalkInvFun m F x g) = g := by
  funext q
  dsimp only [sheafFinProdStalkToHom, sheafFinProdStalkInvFun]
  rw [← stalkAb_res_eq (F q).toPresheaf x _ _ _]
  exact Classical.choose_spec (Quot.exists_rep (g q))

private def sheafFinProdStalkIso {X : TopSpace} (m : Nat) (F : Fin m → Sheaf X) (x : X.Pt) :
    AbIso (stalkAb (sheafFinProd m F).toPresheaf x) (finProdAb m fun q => stalkAb (F q).toPresheaf x) where
  toHom := sheafFinProdStalkToHom m F x
  invHom := {
    toFun := sheafFinProdStalkInvFun m F x
    map_add g₁ g₂ := sheafFinProdStalkToHom_inj m F x _ _ (by
      rw [sheafFinProdStalk_right_inv, (sheafFinProdStalkToHom m F x).map_add,
        sheafFinProdStalk_right_inv, sheafFinProdStalk_right_inv])
  }
  left_inv a := sheafFinProdStalkToHom_inj m F x _ _ (sheafFinProdStalk_right_inv m F x _)
  right_inv g := sheafFinProdStalk_right_inv m F x g

private theorem tensorAbMap_comp {A₁ A₂ A₃ B₁ B₂ B₃ : AbGroup}
    (f₂ : AbHom A₂ A₃) (f₁ : AbHom A₁ A₂) (g₂ : AbHom B₂ B₃) (g₁ : AbHom B₁ B₂)
    (z : (tensorAb A₁ B₁).Carrier) :
    (tensorAbMap f₂ g₂).toFun ((tensorAbMap f₁ g₁).toFun z) =
    (tensorAbMap (abComp f₂ f₁) (abComp g₂ g₁)).toFun z := by
  induction z using Quot.ind with
  | _ l =>
    change Quot.mk (TensorRel A₃ B₃) ((l.map _).map _) = Quot.mk (TensorRel A₃ B₃) (l.map _)
    rw [List.map_map]; rfl

private theorem tensorAbMap_id {A B : AbGroup} (z : (tensorAb A B).Carrier) :
    (tensorAbMap (abId A) (abId B)).toFun z = z := by
  induction z using Quot.ind with
  | _ l =>
    change Quot.mk (TensorRel A B) (l.map fun p => (p.1, p.2.1, p.2.2)) = Quot.mk (TensorRel A B) l
    have hmap : (l.map fun p : Bool × A.Carrier × B.Carrier => (p.1, p.2.1, p.2.2)) = l := by
      induction l with
      | nil => rfl
      | cons p xs ih => rcases p with ⟨s, a, b⟩; exact congrArg (List.cons (s, a, b)) ih
    rw [hmap]

private theorem tensorAb_zero_right_elem (A B : AbGroup) (s : Bool) (a : A.Carrier) :
    Quot.mk (TensorRel A B) [(s, a, B.zero)] = (tensorAb A B).zero := by
  let g : (tensorAb A B).Carrier := Quot.mk (TensorRel A B) [(s, a, B.zero)]
  have h1 : (tensorAb A B).add g g = g := by
    have hadd : (Quot.mk (TensorRel A B) [(s, a, B.add B.zero B.zero)] : (tensorAb A B).Carrier) =
        (tensorAb A B).add g g :=
      Quot.sound (TensorRel.add_right s a B.zero B.zero)
    rw [B.zero_add] at hadd
    exact hadd.symm
  have h2 := congrArg (fun t => (tensorAb A B).add t ((tensorAb A B).neg g)) h1
  rw [(tensorAb A B).add_assoc, (tensorAb A B).add_neg, ab_add_zero] at h2
  exact h2

private theorem tensorAbMap_zero_right {A A' B C : AbGroup} (f : AbHom A A')
    (z : (tensorAb A B).Carrier) :
    (tensorAbMap f (abZero B C)).toFun z = (tensorAb A' C).zero := by
  induction z using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨s, a, b⟩
      let g1 : (tensorAb A B).Carrier := Quot.mk (TensorRel A B) [(s, a, b)]
      let g2 : (tensorAb A B).Carrier := Quot.mk (TensorRel A B) xs
      have hcons : (Quot.mk (TensorRel A B) ((s, a, b) :: xs) : (tensorAb A B).Carrier) =
          (tensorAb A B).add g1 g2 := rfl
      rw [hcons, (tensorAbMap f (abZero B C)).map_add, ih, ab_add_zero]
      exact tensorAb_zero_right_elem A' C s (f.toFun a)

private theorem tensorAbMap_add_right {A A' B C : AbGroup} (f : AbHom A A')
    (g₁ g₂ h : AbHom B C) (hsum : ∀ b, C.add (g₁.toFun b) (g₂.toFun b) = h.toFun b)
    (z : (tensorAb A B).Carrier) :
    (tensorAb A' C).add ((tensorAbMap f g₁).toFun z) ((tensorAbMap f g₂).toFun z) =
    (tensorAbMap f h).toFun z := by
  induction z using Quot.ind with
  | _ l =>
    induction l with
    | nil => exact (tensorAb A' C).zero_add _
    | cons p xs ih =>
      rcases p with ⟨s, a, b⟩
      let g1 : (tensorAb A B).Carrier := Quot.mk (TensorRel A B) [(s, a, b)]
      let g2 : (tensorAb A B).Carrier := Quot.mk (TensorRel A B) xs
      have hcons : (Quot.mk (TensorRel A B) ((s, a, b) :: xs) : (tensorAb A B).Carrier) =
          (tensorAb A B).add g1 g2 := rfl
      rw [hcons, (tensorAbMap f g₁).map_add, (tensorAbMap f g₂).map_add, (tensorAbMap f h).map_add]
      let T := tensorAb A' C
      have h4 : ∀ u v w y : T.Carrier, T.add (T.add u v) (T.add w y) = T.add (T.add u w) (T.add v y) := by
        intro u v w y
        rw [T.add_assoc u v, ← T.add_assoc v w y, T.add_comm v w, T.add_assoc w v y, ← T.add_assoc u w]
      rw [h4, ih]
      apply congrArg (fun t => T.add t _)
      have hsing : T.add (Quot.mk (TensorRel A' C) [(s, f.toFun a, g₁.toFun b)])
          (Quot.mk (TensorRel A' C) [(s, f.toFun a, g₂.toFun b)]) =
          Quot.mk (TensorRel A' C) [(s, f.toFun a, C.add (g₁.toFun b) (g₂.toFun b))] :=
        (Quot.sound (TensorRel.add_right s (f.toFun a) (g₁.toFun b) (g₂.toFun b))).symm
      exact hsing.trans (by rw [hsum b]; rfl)

private theorem tensor_godement_unit_inj {X : TopSpace} (M : AbGroup) (F : Sheaf X) (x : X.Pt)
    (z : (tensorAb M (stalkAb F.toPresheaf x)).Carrier)
    (hz : (tensorAbMap (abId M) (stalkMap (godementUnit F) x)).toFun z =
      (tensorAb M (stalkAb (godement F).toPresheaf x)).zero) :
    z = (tensorAb M (stalkAb F.toPresheaf x)).zero := by
  have h := congrArg (tensorAbMap (abId M) (godementRetr F x)).toFun hz
  rw [abHom_map_zero, tensorAbMap_comp] at h
  have hcomp : abComp (godementRetr F x) (stalkMap (godementUnit F) x) = abId (stalkAb F.toPresheaf x) :=
    abHom_ext fun a => godementRetr_unit F x a
  have hid : abComp (abId M) (abId M) = abId M := abHom_ext fun _ => rfl
  rw [hcomp, hid, tensorAbMap_id] at h
  exact h

private theorem tensor_godement_proj_surj {X : TopSpace} (M : AbGroup) (F : Sheaf X) (x : X.Pt)
    (c : (tensorAb M (stalkAb (godementCoker F).toPresheaf x)).Carrier) :
    ∃ b : (tensorAb M (stalkAb (godement F).toPresheaf x)).Carrier,
      (tensorAbMap (abId M) (stalkMap (godementCokerProj F) x)).toFun b = c := by
  refine ⟨(tensorAbMap (abId M) (godementCokerSec F x)).toFun c, ?_⟩
  rw [tensorAbMap_comp]
  have hcomp : abComp (stalkMap (godementCokerProj F) x) (godementCokerSec F x) =
      abId (stalkAb (godementCoker F).toPresheaf x) :=
    abHom_ext fun a => godementCokerProj_sec F x a
  have hid : abComp (abId M) (abId M) = abId M := abHom_ext fun _ => rfl
  rw [hcomp, hid, tensorAbMap_id]

private theorem tensor_godement_ses_exact {X : TopSpace} (M : AbGroup) (F : Sheaf X) (x : X.Pt)
    (b : (tensorAb M (stalkAb (godement F).toPresheaf x)).Carrier)
    (hb : (tensorAbMap (abId M) (stalkMap (godementCokerProj F) x)).toFun b =
      (tensorAb M (stalkAb (godementCoker F).toPresheaf x)).zero) :
    ∃ a : (tensorAb M (stalkAb F.toPresheaf x)).Carrier,
      (tensorAbMap (abId M) (stalkMap (godementUnit F) x)).toFun a = b := by
  refine ⟨(tensorAbMap (abId M) (godementRetr F x)).toFun b, ?_⟩
  have hdecomp := tensorAbMap_add_right (abId M)
    (abComp (stalkMap (godementUnit F) x) (godementRetr F x))
    (abComp (godementCokerSec F x) (stalkMap (godementCokerProj F) x))
    (abId (stalkAb (godement F).toPresheaf x))
    (fun u => godement_split_decomp F x u) b
  rw [tensorAbMap_id] at hdecomp
  have hid : abComp (abId M) (abId M) = abId M := abHom_ext fun _ => rfl
  have h1 : (tensorAbMap (abId M) (abComp (stalkMap (godementUnit F) x) (godementRetr F x))).toFun b =
      (tensorAbMap (abId M) (stalkMap (godementUnit F) x)).toFun
        ((tensorAbMap (abId M) (godementRetr F x)).toFun b) := by
    rw [tensorAbMap_comp, hid]
  have h2 : (tensorAbMap (abId M) (abComp (godementCokerSec F x) (stalkMap (godementCokerProj F) x))).toFun b =
      (tensorAb M (stalkAb (godement F).toPresheaf x)).zero := by
    rw [← hid, ← tensorAbMap_comp, hb, abHom_map_zero]
  rw [h1, h2, ab_add_zero] at hdecomp
  exact hdecomp

/-- Augmented column objects `0 → F → G^0(F) → ⋯ → G^d(F) → 0`. -/
private def augColObj {X : TopSpace} (d : Nat) (F : Sheaf X) (q : Fin (d + 2)) : Sheaf X :=
  if hq : q.val = 0 then F else godTerm d ⟨q.val - 1, by omega⟩ F

private def augColMap {X : TopSpace} (d : Nat) (q : Fin (d + 2)) {F G : Sheaf X}
    (f : SheafHom F G) : SheafHom (augColObj d F q) (augColObj d G q) :=
  if hq : q.val = 0 then
    castSheafHom (by dsimp only [augColObj]; simp only [hq, ↓reduceDIte])
      (by dsimp only [augColObj]; simp only [hq, ↓reduceDIte]) f
  else
    castSheafHom (by dsimp only [augColObj]; simp only [hq, ↓reduceDIte])
      (by dsimp only [augColObj]; simp only [hq, ↓reduceDIte])
      (godTermMap d ⟨q.val - 1, by omega⟩ f)

private theorem augColMap_comp {X : TopSpace} (d : Nat) (q : Fin (d + 2)) {F G H : Sheaf X}
    (g : SheafHom G H) (f : SheafHom F G) :
    sheafComp (augColMap d q g) (augColMap d q f) = augColMap d q (sheafComp g f) := by
  dsimp only [augColMap]
  by_cases hq : q.val = 0
  · rw [dif_pos hq, dif_pos hq, dif_pos hq, castSheafHom_comp]
  · rw [dif_neg hq, dif_neg hq, dif_neg hq, castSheafHom_comp, godTermMap_comp]

private theorem augColMap_zero {X : TopSpace} (d : Nat) (q : Fin (d + 2)) (F G : Sheaf X) :
    augColMap d q (sheafZero F G) = sheafZero (augColObj d F q) (augColObj d G q) := by
  dsimp only [augColMap]
  by_cases hq : q.val = 0
  · rw [dif_pos hq, castSheafHom_zero]
  · rw [dif_neg hq, godTermMap_zero, castSheafHom_zero]

private def augColDiff {X : TopSpace} (d : Nat) (q : Fin (d + 1)) (F : Sheaf X) :
    SheafHom (augColObj d F q.castSucc) (augColObj d F q.succ) :=
  if hq : q.val = 0 then
    castSheafHom
      (by dsimp only [augColObj]; rw [dif_pos (by simp only [Fin.val_castSucc]; exact hq)])
      (by
        dsimp only [augColObj]
        rw [dif_neg (by simp only [Fin.val_succ]; omega)]
        exact congrArg (fun r => godTerm d r F) (Fin.ext (by simp only [Fin.val_succ]; omega)))
      (godAug d F)
  else
    castSheafHom
      (by
        dsimp only [augColObj]
        rw [dif_neg (by simp only [Fin.val_castSucc]; exact hq)]
        exact congrArg (fun r => godTerm d r F) (Fin.ext (by simp only [Fin.val_castSucc])))
      (by
        dsimp only [augColObj]
        rw [dif_neg (by simp only [Fin.val_succ]; omega)]
        exact congrArg (fun r => godTerm d r F) (Fin.ext (by simp only [Fin.val_succ]; omega)))
      (godDiff d ⟨q.val - 1, by omega⟩ F)

private theorem augColDiff_nat {X : TopSpace} (d : Nat) (q : Fin (d + 1)) {F G : Sheaf X}
    (f : SheafHom F G) :
    sheafComp (augColMap d q.succ f) (augColDiff d q F) =
    sheafComp (augColDiff d q G) (augColMap d q.castSucc f) := by
  dsimp only [augColDiff, augColMap]
  have hqs : q.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
  rw [dif_neg hqs]
  by_cases hq : q.val = 0
  · have hqc : q.castSucc.val = 0 := by simp only [Fin.val_castSucc]; exact hq
    rw [dif_pos hq, dif_pos hq, dif_pos hqc]
    have hr : (⟨q.succ.val - 1, by omega⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    have hgen : ∀ (r : Fin (d + 1)) (er : r = ⟨0, Nat.zero_lt_succ d⟩)
        (AF0 AG0 AF1 AG1 : Sheaf X)
        (eF0 : F = AF0) (eG0 : G = AG0)
        (eF1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = AF1)
        (eG1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ G = AG1)
        (eF1' : godTerm d r F = AF1) (eG1' : godTerm d r G = AG1),
        sheafComp (castSheafHom eF1' eG1' (godTermMap d r f)) (castSheafHom eF0 eF1 (godAug d F)) =
        sheafComp (castSheafHom eG0 eG1 (godAug d G)) (castSheafHom eF0 eG0 f) := by
      intro r er AF0 AG0 AF1 AG1 eF0 eG0 eF1 eG1 eF1' eG1'
      subst er; cases eF0; cases eG0; cases eF1; cases eG1
      exact godAug_nat d f
    exact hgen _ hr _ _ _ _ _ _ _ _ _ _
  · have hqc : q.castSucc.val ≠ 0 := by simp only [Fin.val_castSucc]; exact hq
    rw [dif_neg hq, dif_neg hq, dif_neg hqc]
    let r0 : Fin d := ⟨q.val - 1, by omega⟩
    have hr1 : (⟨q.castSucc.val - 1, by omega⟩ : Fin (d + 1)) = r0.castSucc :=
      Fin.ext (by simp only [Fin.val_castSucc, r0])
    have hr2 : (⟨q.succ.val - 1, by omega⟩ : Fin (d + 1)) = r0.succ :=
      Fin.ext (by simp only [Fin.val_succ, r0]; omega)
    have hgen : ∀ (r1 r2 : Fin (d + 1)) (e1 : r1 = r0.castSucc) (e2 : r2 = r0.succ)
        (AF0 AG0 AF1 AG1 : Sheaf X)
        (eF0 : godTerm d r0.castSucc F = AF0) (eG0 : godTerm d r0.castSucc G = AG0)
        (eF0' : godTerm d r1 F = AF0) (eG0' : godTerm d r1 G = AG0)
        (eF1 : godTerm d r0.succ F = AF1) (eG1 : godTerm d r0.succ G = AG1)
        (eF1' : godTerm d r2 F = AF1) (eG1' : godTerm d r2 G = AG1),
        sheafComp (castSheafHom eF1' eG1' (godTermMap d r2 f)) (castSheafHom eF0 eF1 (godDiff d r0 F)) =
        sheafComp (castSheafHom eG0 eG1 (godDiff d r0 G)) (castSheafHom eF0' eG0' (godTermMap d r1 f)) := by
      intro r1 r2 e1 e2 AF0 AG0 AF1 AG1 eF0 eG0 eF0' eG0' eF1 eG1 eF1' eG1'
      subst e1; subst e2; cases eF0; cases eG0; cases eF1; cases eG1
      exact godDiff_nat d r0 f
    exact hgen _ _ hr1 hr2 _ _ _ _ _ _ _ _ _ _ _ _

private theorem augColDiff_comp {X : TopSpace} (d : Nat) (k : Nat) (hk : k + 1 < d + 1) (F : Sheaf X) :
    sheafComp (augColDiff d ⟨k + 1, hk⟩ F) (augColDiff d ⟨k, Nat.lt_of_succ_lt hk⟩ F) =
    sheafZero (augColObj d F ⟨k, Nat.lt_trans (Nat.lt_of_succ_lt hk) (Nat.lt_succ_self (d + 1))⟩)
      (augColObj d F ⟨k + 2, Nat.succ_lt_succ hk⟩) := by
  dsimp only [augColDiff]
  have hk1 : k + 1 ≠ 0 := by omega
  rw [dif_neg hk1]
  by_cases hk0 : k = 0
  · subst hk0
    rw [dif_pos rfl]
    have hd : 0 < d := by omega
    have hgen : ∀ (A0 A1 A2 : Sheaf X)
        (e0 : F = A0)
        (e1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = A1)
        (e1' : godTerm d (⟨0, hd⟩ : Fin d).castSucc F = A1)
        (e2 : godTerm d (⟨0, hd⟩ : Fin d).succ F = A2),
        sheafComp (castSheafHom e1' e2 (godDiff d ⟨0, hd⟩ F)) (castSheafHom e0 e1 (godAug d F)) =
        sheafZero A0 A2 := by
      intro A0 A1 A2 e0 e1 e1' e2
      cases e0; cases e1; cases e2
      exact godDiff_aug d hd F
    exact hgen _ _ _ _ _ _ _
  · rw [dif_neg hk0]
    have hlt : k - 1 + 1 < d := by omega
    have hr1 : (⟨k - 1, by omega⟩ : Fin d) = ⟨k - 1, Nat.lt_of_succ_lt hlt⟩ := Fin.ext rfl
    have hr2 : (⟨k + 1 - 1, by omega⟩ : Fin d) = ⟨k - 1 + 1, hlt⟩ := Fin.ext (by dsimp only; omega)
    have hgen : ∀ (r1 r2 : Fin d)
        (e1 : r1 = ⟨k - 1, Nat.lt_of_succ_lt hlt⟩) (e2 : r2 = ⟨k - 1 + 1, hlt⟩)
        (A0 A1 A2 : Sheaf X)
        (eA0 : godTerm d r1.castSucc F = A0) (eA1 : godTerm d r1.succ F = A1)
        (eA1' : godTerm d r2.castSucc F = A1) (eA2 : godTerm d r2.succ F = A2),
        sheafComp (castSheafHom eA1' eA2 (godDiff d r2 F)) (castSheafHom eA0 eA1 (godDiff d r1 F)) =
        sheafZero A0 A2 := by
      intro r1 r2 e1 e2 A0 A1 A2 eA0 eA1 eA1' eA2
      subst e1; subst e2; cases eA0; cases eA1; cases eA2
      exact godDiff_comp d (k - 1) hlt F
    exact hgen _ _ hr1 hr2 _ _ _ _ _ _ _

private theorem stalkMap_castSheafHom {X : TopSpace} {F₁ F₂ G₁ G₂ : Sheaf X}
    (hF : F₁ = F₂) (hG : G₁ = G₂) (f : SheafHom F₁ G₁) (x : X.Pt)
    (a : (stalkAb F₁.toPresheaf x).Carrier) :
    (stalkMap (castSheafHom hF hG f) x).toFun (hF ▸ a) = hG ▸ ((stalkMap f x).toFun a) := by
  cases hF; cases hG; rfl

private theorem godement_col_inj {X : TopSpace} (d : Nat) (F : Sheaf X) (x : X.Pt)
    (a : (stalkAb (augColObj d F ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x).Carrier)
    (ha : (stalkMap (augColDiff d ⟨0, Nat.zero_lt_succ d⟩ F) x).toFun a =
      (stalkAb (augColObj d F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩).toPresheaf x).zero) :
    a = (stalkAb (augColObj d F ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x).zero := by
  dsimp only [augColDiff] at ha
  rw [dif_pos rfl] at ha
  have hgen : ∀ (A0 A1 : Sheaf X) (e0 : F = A0) (e1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = A1)
      (u : (stalkAb A0.toPresheaf x).Carrier),
      (stalkMap (castSheafHom e0 e1 (godAug d F)) x).toFun u = (stalkAb A1.toPresheaf x).zero →
      u = (stalkAb A0.toPresheaf x).zero := by
    intro A0 A1 e0 e1 u hu
    cases e0; cases e1
    dsimp only [castSheafHom, godAug] at hu
    by_cases hd : 0 < d
    · rw [dif_pos hd] at hu
      have hgen2 : ∀ (T : Sheaf X) (eT : godement F = T),
          (stalkMap (castSheafHom rfl eT (godementUnit F)) x).toFun u = (stalkAb T.toPresheaf x).zero →
          u = (stalkAb F.toPresheaf x).zero := by
        intro T eT hu'; cases eT
        exact godementUnit_injective F x u _ (hu'.trans (abHom_map_zero _).symm)
      exact hgen2 _ _ hu
    · rw [dif_neg hd] at hu
      have hgen2 : ∀ (T : Sheaf X) (eT : F = T),
          (stalkMap (castSheafHom rfl eT (sheafId F)) x).toFun u = (stalkAb T.toPresheaf x).zero →
          u = (stalkAb F.toPresheaf x).zero := by
        intro T eT hu'; cases eT
        dsimp only [castSheafHom] at hu'; rw [stalkMap_id] at hu'; exact hu'
      exact hgen2 _ _ hu
  exact hgen _ _ _ _ a ha

private theorem godement_col_exact {X : TopSpace} (d : Nat) (F : Sheaf X) (x : X.Pt)
    (q : Fin (d + 1)) (y : (stalkAb (augColObj d F q.succ).toPresheaf x).Carrier)
    (hy : ∀ (hq' : q.val + 1 < d + 1),
      (stalkMap (augColDiff d ⟨q.val + 1, hq'⟩ F) x).toFun
        ((show augColObj d F q.succ = augColObj d F (⟨q.val + 1, hq'⟩ : Fin (d + 1)).castSucc from rfl) ▸ y) =
      (stalkAb (augColObj d F ⟨q.val + 2, Nat.succ_lt_succ hq'⟩).toPresheaf x).zero) :
    ∃ a : (stalkAb (augColObj d F q.castSucc).toPresheaf x).Carrier,
      (stalkMap (augColDiff d q F) x).toFun a = y := by
  have hker_proj : ∀ (r : Fin d) (G : Sheaf X) (e0 : godement (iterCoker r.val F) = G)
      (w : (stalkAb G.toPresheaf x).Carrier),
      (stalkMap (godDiff d r F) x).toFun
        ((show G = godTerm d r.castSucc F by
          dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_castSucc]; exact r.2)]; exact e0.symm) ▸ w) =
      (stalkAb (godTerm d r.succ F).toPresheaf x).zero →
      (stalkMap (godementCokerProj (iterCoker r.val F)) x).toFun (e0.symm ▸ w) =
      (stalkAb (godementCoker (iterCoker r.val F)).toPresheaf x).zero := by
    intro r G e0 w hw
    cases e0
    dsimp only [godDiff] at hw
    by_cases hr' : r.val + 1 < d
    · rw [dif_pos hr'] at hw
      have hgen : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
          (eT1 : godement (iterCoker (r.val + 1) F) = T1),
          (stalkMap (castSheafHom eT0 eT1 (sheafComp (godementUnit (iterCoker (r.val + 1) F))
            (godementCokerProj (iterCoker r.val F)))) x).toFun (eT0 ▸ w) = (stalkAb T1.toPresheaf x).zero →
          (stalkMap (godementCokerProj (iterCoker r.val F)) x).toFun w =
          (stalkAb (godementCoker (iterCoker r.val F)).toPresheaf x).zero := by
        intro T0 T1 eT0 eT1 hw'; cases eT0; cases eT1
        dsimp only [castSheafHom] at hw'
        change (stalkMap (sheafComp (godementUnit (godementCoker (iterCoker r.val F))) (godementCokerProj (iterCoker r.val F))) x).toFun w = _ at hw'
        rw [← stalkMap_comp] at hw'
        exact godementUnit_injective (iterCoker (r.val + 1) F) x _ _ (hw'.trans (abHom_map_zero _).symm)
      exact hgen _ _ _ _ hw
    · rw [dif_neg hr'] at hw
      have hgen : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
          (eT1 : godementCoker (iterCoker r.val F) = T1),
          (stalkMap (castSheafHom eT0 eT1 (godementCokerProj (iterCoker r.val F))) x).toFun (eT0 ▸ w) =
          (stalkAb T1.toPresheaf x).zero →
          (stalkMap (godementCokerProj (iterCoker r.val F)) x).toFun w =
          (stalkAb (godementCoker (iterCoker r.val F)).toPresheaf x).zero := by
        intro T0 T1 eT0 eT1 hw'; cases eT0; cases eT1; exact hw'
      exact hgen _ _ _ _ hw
  by_cases hq0 : q.val = 0
  · dsimp only [augColDiff]
    rw [dif_pos hq0]
    by_cases hd : 0 < d
    · have hq1 : q.val + 1 < d + 1 := by omega
      have hy1 := hy hq1
      dsimp only [augColDiff] at hy1
      rw [dif_neg (by omega)] at hy1
      have hgen : ∀ (A0 A1 A2 : Sheaf X)
          (e0 : F = A0) (e1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = A1)
          (e1' : godTerm d (⟨0, hd⟩ : Fin d).castSucc F = A1)
          (e2 : godTerm d (⟨0, hd⟩ : Fin d).succ F = A2)
          (w : (stalkAb A1.toPresheaf x).Carrier),
          (stalkMap (castSheafHom e1' e2 (godDiff d ⟨0, hd⟩ F)) x).toFun w = (stalkAb A2.toPresheaf x).zero →
          ∃ a : (stalkAb A0.toPresheaf x).Carrier,
            (stalkMap (castSheafHom e0 e1 (godAug d F)) x).toFun a = w := by
        intro A0 A1 A2 e0 e1 e1' e2 w hw
        cases e0; cases e1; cases e2
        dsimp only [castSheafHom] at hw ⊢
        have hproj0 : (stalkMap (godementCokerProj F) x).toFun
            ((show godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = godement F by
              dsimp only [godTerm]; rw [if_pos hd]; rfl) ▸ w) =
            (stalkAb (godementCoker F).toPresheaf x).zero :=
          hker_proj ⟨0, hd⟩ (godTerm d ⟨0, Nat.zero_lt_succ d⟩ F)
            (by dsimp only [godTerm]; rw [if_pos hd]) w hw
        rcases (godement_ses_exact F x).2 _ hproj0 with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        dsimp only [godAug]; rw [dif_pos hd]
        have hgen2 : ∀ (T : Sheaf X) (eT : godement F = T) (v : (stalkAb T.toPresheaf x).Carrier),
            (stalkMap (godementUnit F) x).toFun a = eT.symm ▸ v →
            (stalkMap (castSheafHom rfl eT (godementUnit F)) x).toFun a = v := by
          intro T eT v hv; cases eT; exact hv
        exact hgen2 _ _ w ha
      have hr0 : (⟨q.val + 1 - 1, by omega⟩ : Fin d) = ⟨0, hd⟩ := Fin.ext (by dsimp only; omega)
      have hhy : ∀ (r : Fin d) (er : r = ⟨0, hd⟩)
          (A2 : Sheaf X) (e1' : godTerm d r.castSucc F = augColObj d F q.succ) (e2 : godTerm d r.succ F = A2),
          (stalkMap (castSheafHom e1' e2 (godDiff d r F)) x).toFun y = (stalkAb A2.toPresheaf x).zero →
          ∃ a : (stalkAb (augColObj d F q.castSucc).toPresheaf x).Carrier,
            (stalkMap (castSheafHom
              (by dsimp only [augColObj]; rw [dif_pos (by simp only [Fin.val_castSucc]; exact hq0)])
              (by dsimp only [augColObj]; rw [dif_neg (by simp only [Fin.val_succ]; omega)]
                  exact congrArg (fun u => godTerm d u F) (Fin.ext (by simp only [Fin.val_succ]; omega)))
              (godAug d F)) x).toFun a = y := by
        intro r er A2 e1' e2 hw
        subst er
        exact hgen _ _ _ _ _ e1' e2 y hw
      exact hhy _ hr0 _ _ _ hy1
    · have hgen : ∀ (A0 A1 : Sheaf X) (e0 : F = A0) (e1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = A1)
          (w : (stalkAb A1.toPresheaf x).Carrier),
          ∃ a : (stalkAb A0.toPresheaf x).Carrier,
            (stalkMap (castSheafHom e0 e1 (godAug d F)) x).toFun a = w := by
        intro A0 A1 e0 e1 w
        cases e0; cases e1
        dsimp only [castSheafHom, godAug]; rw [dif_neg hd]
        have hgen2 : ∀ (T : Sheaf X) (eT : F = T) (v : (stalkAb T.toPresheaf x).Carrier),
            ∃ a : (stalkAb F.toPresheaf x).Carrier,
              (stalkMap (castSheafHom rfl eT (sheafId F)) x).toFun a = v := by
          intro T eT v; cases eT; exact ⟨v, stalkMap_id F x v⟩
        exact hgen2 _ _ w
      exact hgen _ _ _ _ y
  · dsimp only [augColDiff]
    rw [dif_neg hq0]
    let r : Fin d := ⟨q.val - 1, by omega⟩
    by_cases hr' : r.val + 1 < d
    · have hq1 : q.val + 1 < d + 1 := by simp only [r] at hr'; omega
      have hy1 := hy hq1
      dsimp only [augColDiff] at hy1
      rw [dif_neg (by omega)] at hy1
      let r1 : Fin d := ⟨r.val + 1, hr'⟩
      have hr1_eq : (⟨q.val + 1 - 1, by omega⟩ : Fin d) = r1 := Fin.ext (by simp only [r1, r]; omega)
      have hgen : ∀ (r' : Fin d) (er' : r' = r1)
          (A0 A1 A2 : Sheaf X)
          (e0 : godTerm d r.castSucc F = A0)
          (e1 : godTerm d r.succ F = A1)
          (e1' : godTerm d r'.castSucc F = A1)
          (e2 : godTerm d r'.succ F = A2)
          (w : (stalkAb A1.toPresheaf x).Carrier),
          (stalkMap (castSheafHom e1' e2 (godDiff d r' F)) x).toFun w = (stalkAb A2.toPresheaf x).zero →
          ∃ a : (stalkAb A0.toPresheaf x).Carrier,
            (stalkMap (castSheafHom e0 e1 (godDiff d r F)) x).toFun a = w := by
        intro r' er' A0 A1 A2 e0 e1 e1' e2 w hw
        subst er'; cases e0; cases e1; cases e2
        dsimp only [castSheafHom] at hw ⊢
        have hproj0 : (stalkMap (godementCokerProj (iterCoker r1.val F)) x).toFun
            ((show godTerm d r.succ F = godement (iterCoker r1.val F) by
              dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_succ]; exact hr')]
              exact congrArg (fun k => godement (iterCoker k F)) (by simp only [Fin.val_succ, r1])) ▸ w) =
            (stalkAb (godementCoker (iterCoker r1.val F)).toPresheaf x).zero :=
          hker_proj r1 (godTerm d r.succ F)
            (by dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_succ]; exact hr')]
                exact congrArg (fun k => godement (iterCoker k F)) (by simp only [Fin.val_succ, r1])) w hw
        rcases (godement_ses_exact (iterCoker (r.val + 1) F) x).2 _ hproj0 with ⟨c, hc⟩
        rcases godementCokerProj_surjective (iterCoker r.val F) x c with ⟨b, hb⟩
        have eG0 : godement (iterCoker r.val F) = godTerm d r.castSucc F := by
          dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_castSucc]; exact r.2)]; rfl
        refine ⟨eG0 ▸ b, ?_⟩
        dsimp only [godDiff]; rw [dif_pos hr']
        have hgen2 : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
            (eT1 : godement (iterCoker (r.val + 1) F) = T1) (v : (stalkAb T1.toPresheaf x).Carrier),
            (stalkMap (godementUnit (iterCoker (r.val + 1) F)) x).toFun
              ((stalkMap (godementCokerProj (iterCoker r.val F)) x).toFun b) = eT1.symm ▸ v →
            (stalkMap (castSheafHom eT0 eT1
              (sheafComp (godementUnit (iterCoker (r.val + 1) F))
                (godementCokerProj (iterCoker r.val F)))) x).toFun (eT0 ▸ b) = v := by
          intro T0 T1 eT0 eT1 v hv; cases eT0; cases eT1; dsimp only [castSheafHom]
          change (stalkMap (sheafComp (godementUnit (godementCoker (iterCoker r.val F))) (godementCokerProj (iterCoker r.val F))) x).toFun b = v
          rw [← stalkMap_comp]; exact hv
        exact hgen2 _ _ _ _ w (by rw [hb]; exact hc)
      exact hgen _ hr1_eq _ _ _ _ _ _ _ y hy1
    · have hgen : ∀ (A0 A1 : Sheaf X)
          (e0 : godTerm d r.castSucc F = A0) (e1 : godTerm d r.succ F = A1)
          (w : (stalkAb A1.toPresheaf x).Carrier),
          ∃ a : (stalkAb A0.toPresheaf x).Carrier,
            (stalkMap (castSheafHom e0 e1 (godDiff d r F)) x).toFun a = w := by
        intro A0 A1 e0 e1 w
        cases e0; cases e1
        dsimp only [castSheafHom, godDiff]; rw [dif_neg hr']
        have hgen2 : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
            (eT1 : godementCoker (iterCoker r.val F) = T1) (v : (stalkAb T1.toPresheaf x).Carrier),
            ∃ a : (stalkAb T0.toPresheaf x).Carrier,
              (stalkMap (castSheafHom eT0 eT1 (godementCokerProj (iterCoker r.val F))) x).toFun a = v := by
          intro T0 T1 eT0 eT1 v; cases eT0; cases eT1
          exact godementCokerProj_surjective (iterCoker r.val F) x v
        exact hgen2 _ _ _ _ w
      exact hgen _ _ _ _ y

private theorem tensor_godement_col_inj {X : TopSpace} (M : AbGroup) (d : Nat) (F : Sheaf X) (x : X.Pt)
    (a : (tensorAb M (stalkAb (augColObj d F ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).Carrier)
    (ha : (tensorAbMap (abId M) (stalkMap (augColDiff d ⟨0, Nat.zero_lt_succ d⟩ F) x)).toFun a =
      (tensorAb M (stalkAb (augColObj d F ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ d)⟩).toPresheaf x)).zero) :
    a = (tensorAb M (stalkAb (augColObj d F ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).zero := by
  dsimp only [augColDiff] at ha
  rw [dif_pos rfl] at ha
  have hgen : ∀ (A0 A1 : Sheaf X) (e0 : F = A0) (e1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = A1)
      (u : (tensorAb M (stalkAb A0.toPresheaf x)).Carrier),
      (tensorAbMap (abId M) (stalkMap (castSheafHom e0 e1 (godAug d F)) x)).toFun u =
        (tensorAb M (stalkAb A1.toPresheaf x)).zero →
      u = (tensorAb M (stalkAb A0.toPresheaf x)).zero := by
    intro A0 A1 e0 e1 u hu
    cases e0; cases e1
    dsimp only [castSheafHom, godAug] at hu
    by_cases hd : 0 < d
    · rw [dif_pos hd] at hu
      have hgen2 : ∀ (T : Sheaf X) (eT : godement F = T),
          (tensorAbMap (abId M) (stalkMap (castSheafHom rfl eT (godementUnit F)) x)).toFun u =
            (tensorAb M (stalkAb T.toPresheaf x)).zero →
          u = (tensorAb M (stalkAb F.toPresheaf x)).zero := by
        intro T eT hu'; cases eT
        exact tensor_godement_unit_inj M F x u hu'
      exact hgen2 _ _ hu
    · rw [dif_neg hd] at hu
      have hgen2 : ∀ (T : Sheaf X) (eT : F = T),
          (tensorAbMap (abId M) (stalkMap (castSheafHom rfl eT (sheafId F)) x)).toFun u =
            (tensorAb M (stalkAb T.toPresheaf x)).zero →
          u = (tensorAb M (stalkAb F.toPresheaf x)).zero := by
        intro T eT hu'; cases eT
        dsimp only [castSheafHom] at hu'
        have hid : stalkMap (sheafId F) x = abId (stalkAb F.toPresheaf x) := abHom_ext fun v => stalkMap_id F x v
        rw [hid, tensorAbMap_id] at hu'; exact hu'
      exact hgen2 _ _ hu
  exact hgen _ _ _ _ a ha

private theorem tensor_godement_col_exact {X : TopSpace} (M : AbGroup) (d : Nat) (F : Sheaf X) (x : X.Pt)
    (q : Fin (d + 1)) (y : (tensorAb M (stalkAb (augColObj d F q.succ).toPresheaf x)).Carrier)
    (hy : ∀ (hq' : q.val + 1 < d + 1),
      (tensorAbMap (abId M) (stalkMap (augColDiff d ⟨q.val + 1, hq'⟩ F) x)).toFun
        ((show augColObj d F q.succ = augColObj d F (⟨q.val + 1, hq'⟩ : Fin (d + 1)).castSucc from rfl) ▸ y) =
      (tensorAb M (stalkAb (augColObj d F ⟨q.val + 2, Nat.succ_lt_succ hq'⟩).toPresheaf x)).zero) :
    ∃ a : (tensorAb M (stalkAb (augColObj d F q.castSucc).toPresheaf x)).Carrier,
      (tensorAbMap (abId M) (stalkMap (augColDiff d q F) x)).toFun a = y := by
  have hker_proj : ∀ (r : Fin d) (G : Sheaf X) (e0 : godement (iterCoker r.val F) = G)
      (w : (tensorAb M (stalkAb G.toPresheaf x)).Carrier),
      (tensorAbMap (abId M) (stalkMap (godDiff d r F) x)).toFun
        ((show G = godTerm d r.castSucc F by
          dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_castSucc]; exact r.2)]; exact e0.symm) ▸ w) =
      (tensorAb M (stalkAb (godTerm d r.succ F).toPresheaf x)).zero →
      (tensorAbMap (abId M) (stalkMap (godementCokerProj (iterCoker r.val F)) x)).toFun (e0.symm ▸ w) =
      (tensorAb M (stalkAb (godementCoker (iterCoker r.val F)).toPresheaf x)).zero := by
    intro r G e0 w hw
    cases e0
    dsimp only [godDiff] at hw
    by_cases hr' : r.val + 1 < d
    · rw [dif_pos hr'] at hw
      have hgen : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
          (eT1 : godement (iterCoker (r.val + 1) F) = T1),
          (tensorAbMap (abId M) (stalkMap (castSheafHom eT0 eT1 (sheafComp (godementUnit (iterCoker (r.val + 1) F))
            (godementCokerProj (iterCoker r.val F)))) x)).toFun (eT0 ▸ w) =
            (tensorAb M (stalkAb T1.toPresheaf x)).zero →
          (tensorAbMap (abId M) (stalkMap (godementCokerProj (iterCoker r.val F)) x)).toFun w =
          (tensorAb M (stalkAb (godementCoker (iterCoker r.val F)).toPresheaf x)).zero := by
        intro T0 T1 eT0 eT1 hw'; cases eT0; cases eT1
        dsimp only [castSheafHom] at hw'
        have hcomp : stalkMap (sheafComp (godementUnit (godementCoker (iterCoker r.val F)))
            (godementCokerProj (iterCoker r.val F))) x =
            abComp (stalkMap (godementUnit (godementCoker (iterCoker r.val F))) x)
              (stalkMap (godementCokerProj (iterCoker r.val F)) x) :=
          abHom_ext fun v => (stalkMap_comp _ _ x v).symm
        have hid : abComp (abId M) (abId M) = abId M := abHom_ext fun _ => rfl
        change (tensorAbMap (abId M) (stalkMap (sheafComp (godementUnit (godementCoker (iterCoker r.val F)))
            (godementCokerProj (iterCoker r.val F))) x)).toFun w = _ at hw'
        rw [hcomp, ← hid, ← tensorAbMap_comp] at hw'
        exact tensor_godement_unit_inj M (iterCoker (r.val + 1) F) x _ hw'
      exact hgen _ _ _ _ hw
    · rw [dif_neg hr'] at hw
      have hgen : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
          (eT1 : godementCoker (iterCoker r.val F) = T1),
          (tensorAbMap (abId M) (stalkMap (castSheafHom eT0 eT1 (godementCokerProj (iterCoker r.val F))) x)).toFun (eT0 ▸ w) =
            (tensorAb M (stalkAb T1.toPresheaf x)).zero →
          (tensorAbMap (abId M) (stalkMap (godementCokerProj (iterCoker r.val F)) x)).toFun w =
          (tensorAb M (stalkAb (godementCoker (iterCoker r.val F)).toPresheaf x)).zero := by
        intro T0 T1 eT0 eT1 hw'; cases eT0; cases eT1; exact hw'
      exact hgen _ _ _ _ hw
  by_cases hq0 : q.val = 0
  · dsimp only [augColDiff]
    rw [dif_pos hq0]
    by_cases hd : 0 < d
    · have hq1 : q.val + 1 < d + 1 := by omega
      have hy1 := hy hq1
      dsimp only [augColDiff] at hy1
      rw [dif_neg (by omega)] at hy1
      have hgen : ∀ (A0 A1 A2 : Sheaf X)
          (e0 : F = A0) (e1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = A1)
          (e1' : godTerm d (⟨0, hd⟩ : Fin d).castSucc F = A1)
          (e2 : godTerm d (⟨0, hd⟩ : Fin d).succ F = A2)
          (w : (tensorAb M (stalkAb A1.toPresheaf x)).Carrier),
          (tensorAbMap (abId M) (stalkMap (castSheafHom e1' e2 (godDiff d ⟨0, hd⟩ F)) x)).toFun w =
            (tensorAb M (stalkAb A2.toPresheaf x)).zero →
          ∃ a : (tensorAb M (stalkAb A0.toPresheaf x)).Carrier,
            (tensorAbMap (abId M) (stalkMap (castSheafHom e0 e1 (godAug d F)) x)).toFun a = w := by
        intro A0 A1 A2 e0 e1 e1' e2 w hw
        cases e0; cases e1; cases e2
        dsimp only [castSheafHom] at hw ⊢
        have hproj0 := hker_proj ⟨0, hd⟩ (godTerm d ⟨0, Nat.zero_lt_succ d⟩ F)
          (by dsimp only [godTerm]; rw [if_pos hd]) w hw
        rcases tensor_godement_ses_exact M F x _ hproj0 with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        dsimp only [godAug]; rw [dif_pos hd]
        have hgen2 : ∀ (T : Sheaf X) (eT : godement F = T) (v : (tensorAb M (stalkAb T.toPresheaf x)).Carrier),
            (tensorAbMap (abId M) (stalkMap (godementUnit F) x)).toFun a = eT.symm ▸ v →
            (tensorAbMap (abId M) (stalkMap (castSheafHom rfl eT (godementUnit F)) x)).toFun a = v := by
          intro T eT v hv; cases eT; exact hv
        exact hgen2 _ _ w ha
      have hr0 : (⟨q.val + 1 - 1, by omega⟩ : Fin d) = ⟨0, hd⟩ := Fin.ext (by dsimp only; omega)
      have hhy : ∀ (r : Fin d) (er : r = ⟨0, hd⟩)
          (A2 : Sheaf X) (e1' : godTerm d r.castSucc F = augColObj d F q.succ) (e2 : godTerm d r.succ F = A2),
          (tensorAbMap (abId M) (stalkMap (castSheafHom e1' e2 (godDiff d r F)) x)).toFun y =
            (tensorAb M (stalkAb A2.toPresheaf x)).zero →
          ∃ a : (tensorAb M (stalkAb (augColObj d F q.castSucc).toPresheaf x)).Carrier,
            (tensorAbMap (abId M) (stalkMap (castSheafHom
              (by dsimp only [augColObj]; rw [dif_pos (by simp only [Fin.val_castSucc]; exact hq0)])
              (by dsimp only [augColObj]; rw [dif_neg (by simp only [Fin.val_succ]; omega)]
                  exact congrArg (fun u => godTerm d u F) (Fin.ext (by simp only [Fin.val_succ]; omega)))
              (godAug d F)) x)).toFun a = y := by
        intro r er A2 e1' e2 hw; subst er; exact hgen _ _ _ _ _ e1' e2 y hw
      exact hhy _ hr0 _ _ _ hy1
    · have hgen : ∀ (A0 A1 : Sheaf X) (e0 : F = A0) (e1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ F = A1)
          (w : (tensorAb M (stalkAb A1.toPresheaf x)).Carrier),
          ∃ a : (tensorAb M (stalkAb A0.toPresheaf x)).Carrier,
            (tensorAbMap (abId M) (stalkMap (castSheafHom e0 e1 (godAug d F)) x)).toFun a = w := by
        intro A0 A1 e0 e1 w
        cases e0; cases e1
        dsimp only [castSheafHom, godAug]; rw [dif_neg hd]
        have hgen2 : ∀ (T : Sheaf X) (eT : F = T) (v : (tensorAb M (stalkAb T.toPresheaf x)).Carrier),
            ∃ a : (tensorAb M (stalkAb F.toPresheaf x)).Carrier,
              (tensorAbMap (abId M) (stalkMap (castSheafHom rfl eT (sheafId F)) x)).toFun a = v := by
          intro T eT v; cases eT
          have hid : stalkMap (sheafId F) x = abId (stalkAb F.toPresheaf x) := abHom_ext fun u => stalkMap_id F x u
          exact ⟨v, by dsimp only [castSheafHom]; rw [hid, tensorAbMap_id]⟩
        exact hgen2 _ _ w
      exact hgen _ _ _ _ y
  · dsimp only [augColDiff]
    rw [dif_neg hq0]
    let r : Fin d := ⟨q.val - 1, by omega⟩
    by_cases hr' : r.val + 1 < d
    · have hq1 : q.val + 1 < d + 1 := by simp only [r] at hr'; omega
      have hy1 := hy hq1
      dsimp only [augColDiff] at hy1
      rw [dif_neg (by omega)] at hy1
      let r1 : Fin d := ⟨r.val + 1, hr'⟩
      have hr1_eq : (⟨q.val + 1 - 1, by omega⟩ : Fin d) = r1 := Fin.ext (by simp only [r1, r]; omega)
      have hgen : ∀ (r' : Fin d) (er' : r' = r1)
          (A0 A1 A2 : Sheaf X)
          (e0 : godTerm d r.castSucc F = A0)
          (e1 : godTerm d r.succ F = A1)
          (e1' : godTerm d r'.castSucc F = A1)
          (e2 : godTerm d r'.succ F = A2)
          (w : (tensorAb M (stalkAb A1.toPresheaf x)).Carrier),
          (tensorAbMap (abId M) (stalkMap (castSheafHom e1' e2 (godDiff d r' F)) x)).toFun w =
            (tensorAb M (stalkAb A2.toPresheaf x)).zero →
          ∃ a : (tensorAb M (stalkAb A0.toPresheaf x)).Carrier,
            (tensorAbMap (abId M) (stalkMap (castSheafHom e0 e1 (godDiff d r F)) x)).toFun a = w := by
        intro r' er' A0 A1 A2 e0 e1 e1' e2 w hw
        subst er'; cases e0; cases e1; cases e2
        dsimp only [castSheafHom] at hw ⊢
        have hproj0 := hker_proj r1 (godTerm d r.succ F)
          (by dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_succ]; exact hr')]
              exact congrArg (fun k => godement (iterCoker k F)) (by simp only [Fin.val_succ, r1])) w hw
        rcases tensor_godement_ses_exact M (iterCoker (r.val + 1) F) x _ hproj0 with ⟨c, hc⟩
        rcases tensor_godement_proj_surj M (iterCoker r.val F) x c with ⟨b, hb⟩
        have eG0 : godement (iterCoker r.val F) = godTerm d r.castSucc F := by
          dsimp only [godTerm]; rw [if_pos (by simp only [Fin.val_castSucc]; exact r.2)]; rfl
        refine ⟨eG0 ▸ b, ?_⟩
        dsimp only [godDiff]; rw [dif_pos hr']
        have hgen2 : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
            (eT1 : godement (iterCoker (r.val + 1) F) = T1) (v : (tensorAb M (stalkAb T1.toPresheaf x)).Carrier),
            (tensorAbMap (abId M) (stalkMap (godementUnit (iterCoker (r.val + 1) F)) x)).toFun
              ((tensorAbMap (abId M) (stalkMap (godementCokerProj (iterCoker r.val F)) x)).toFun b) = eT1.symm ▸ v →
            (tensorAbMap (abId M) (stalkMap (castSheafHom eT0 eT1
              (sheafComp (godementUnit (iterCoker (r.val + 1) F))
                (godementCokerProj (iterCoker r.val F)))) x)).toFun (eT0 ▸ b) = v := by
          intro T0 T1 eT0 eT1 v hv; cases eT0; cases eT1
          dsimp only [castSheafHom]
          have hcomp : stalkMap (sheafComp (godementUnit (godementCoker (iterCoker r.val F)))
              (godementCokerProj (iterCoker r.val F))) x =
              abComp (stalkMap (godementUnit (godementCoker (iterCoker r.val F))) x)
                (stalkMap (godementCokerProj (iterCoker r.val F)) x) :=
            abHom_ext fun u => (stalkMap_comp _ _ x u).symm
          have hid : abComp (abId M) (abId M) = abId M := abHom_ext fun _ => rfl
          change (tensorAbMap (abId M) (stalkMap (sheafComp (godementUnit (godementCoker (iterCoker r.val F)))
              (godementCokerProj (iterCoker r.val F))) x)).toFun b = v
          rw [hcomp, ← hid, ← tensorAbMap_comp]; exact hv
        exact hgen2 _ _ _ _ w (by rw [hb]; exact hc)
      exact hgen _ hr1_eq _ _ _ _ _ _ _ y hy1
    · have hgen : ∀ (A0 A1 : Sheaf X)
          (e0 : godTerm d r.castSucc F = A0) (e1 : godTerm d r.succ F = A1)
          (w : (tensorAb M (stalkAb A1.toPresheaf x)).Carrier),
          ∃ a : (tensorAb M (stalkAb A0.toPresheaf x)).Carrier,
            (tensorAbMap (abId M) (stalkMap (castSheafHom e0 e1 (godDiff d r F)) x)).toFun a = w := by
        intro A0 A1 e0 e1 w
        cases e0; cases e1
        dsimp only [castSheafHom, godDiff]; rw [dif_neg hr']
        have hgen2 : ∀ (T0 T1 : Sheaf X) (eT0 : godement (iterCoker r.val F) = T0)
            (eT1 : godementCoker (iterCoker r.val F) = T1) (v : (tensorAb M (stalkAb T1.toPresheaf x)).Carrier),
            ∃ a : (tensorAb M (stalkAb T0.toPresheaf x)).Carrier,
              (tensorAbMap (abId M) (stalkMap (castSheafHom eT0 eT1 (godementCokerProj (iterCoker r.val F))) x)).toFun a = v := by
          intro T0 T1 eT0 eT1 v; cases eT0; cases eT1
          exact tensor_godement_proj_surj M (iterCoker r.val F) x v
        exact hgen2 _ _ _ _ w
      exact hgen _ _ _ _ y

private theorem natSign_succ_neg (G : AbGroup) (k : Nat) (v : G.Carrier) :
    natSign G (k + 1) (G.neg v) = natSign G k v := by
  dsimp only [natSign]
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k + 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h1, ab_neg_neg]
  · have h1 : (k + 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1]

private def abNegHom (G : AbGroup) : AbHom G G where
  toFun v := G.neg v
  map_add a b := ab_neg_add_dist G a b

private def godementAugDC {X : TopSpace} (d : Nat) (K : SheafComplex X) (x : X.Pt) :
    FinDoubleComplex (d + 1) where
  obj p q := stalkAb (augColObj d (K.obj (p + 1)) q).toPresheaf x
  dh p q := abComp (abNegHom _) (stalkMap (augColMap d q (K.d (p + 1))) x)
  dv p q := stalkMap (augColDiff d q (K.obj (p + 1))) x
  dh_comp p q := abHom_ext fun a => by
    dsimp only [abComp, abZero, abNegHom]
    rw [abHom_map_neg, ab_neg_neg, stalkMap_comp, augColMap_comp, K.d_comp (p + 1),
      augColMap_zero, stalkMap_zero]
  dv_comp p k hk := abHom_ext fun a => by
    dsimp only [abComp, abZero]
    rw [stalkMap_comp, augColDiff_comp, stalkMap_zero]
  comm p q := abHom_ext fun a => by
    dsimp only [abComp, abNegHom]
    rw [abHom_map_neg, stalkMap_comp, stalkMap_comp, augColDiff_nat]

/-- The augmentation `godementAug d K : K → godementRes d K` is a quasi-isomorphism. -/
private theorem godementAug_quasiIso {X : TopSpace} (d : Nat) (K : SheafComplex X) :
    QuasiIso (godementAug d K) := by
  intro x
  let D := godementAugDC d K x
  have hD_acyc : AbComplexAcyclic (totComplex D) :=
    totComplex_acyclic_of_exact_cols D
      (fun p a ha => godement_col_inj d (K.obj (p + 1)) x a (ha (Nat.zero_lt_succ d)))
      (fun p q y hy => godement_col_exact d (K.obj (p + 1)) x q y (fun hq' => hy hq'))
  let castStalk : ∀ {F G : Sheaf X} (h : F = G),
      AbHom (stalkAb F.toPresheaf x) (stalkAb G.toPresheaf x) :=
    fun h => { toFun v := h ▸ v, map_add a b := by cases h; rfl }
  have h0eq : ∀ n : Int, augColObj d (K.obj (n - ((0 : Nat) : Int) + 1)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ =
      K.obj (n + 1) := fun n => by
    dsimp only [augColObj]; rw [dif_pos rfl]; exact congrArg K.obj (by omega)
  have hreq : ∀ (n : Int) (r : Fin (d + 1)),
      augColObj d (K.obj (n - (r.succ.val : Int) + 1)) r.succ = godTerm d r (K.obj (n - (r.val : Int))) := fun n r => by
    dsimp only [augColObj]
    rw [dif_neg (by simp only [Fin.val_succ]; omega)]
    have heq1 : (⟨r.succ.val - 1, by omega⟩ : Fin (d + 1)) = r := Fin.ext (by simp only [Fin.val_succ]; omega)
    have heq2 : n - (r.succ.val : Int) + 1 = n - (r.val : Int) := by simp only [Fin.val_succ]; omega
    rw [heq1, heq2]
  let toF : ∀ n, AbHom ((totComplex D).obj n) ((abCone (stalkComplexMor (godementAug d K) x)).obj n) := fun n => {
    toFun f :=
      ((castStalk (h0eq n)).toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩),
       (sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).invHom.toFun
         (fun r => (castStalk (hreq n r)).toFun (f r.succ)))
    map_add f g := Prod.ext
      ((castStalk (h0eq n)).map_add _ _)
      (by
        have hadd := (sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).invHom.map_add
          (fun r => (castStalk (hreq n r)).toFun (f r.succ))
          (fun r => (castStalk (hreq n r)).toFun (g r.succ))
        exact (congrArg (sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).invHom.toFun
          (funext fun r => (castStalk (hreq n r)).map_add (f r.succ) (g r.succ))).trans hadd)
  }
  let invF : ∀ n, AbHom ((abCone (stalkComplexMor (godementAug d K) x)).obj n) ((totComplex D).obj n) := fun n => {
    toFun p q :=
      if hq : q.val = 0 then
        have hq0 : q = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hq
        hq0 ▸ ((castStalk (h0eq n).symm).toFun p.1)
      else
        let r : Fin (d + 1) := ⟨q.val - 1, by omega⟩
        have hqr : r.succ = q := Fin.ext (by simp only [Fin.val_succ, r]; omega)
        hqr ▸ ((castStalk (hreq n r).symm).toFun
          ((sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).toHom.toFun p.2 r))
    map_add p₁ p₂ := funext fun q => by
      dsimp only [totComplex, finProdAb, abCone, abProd, stalkComplex, godementRes]
      by_cases hq : q.val = 0
      · rw [dif_pos hq, dif_pos hq, dif_pos hq]
        have hq0 : q = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hq
        have hgen : ∀ (q' : Fin (d + 2)) (eq' : q' = ⟨0, Nat.zero_lt_succ (d + 1)⟩)
            (u v : (D.obj (n - ((0 : Nat) : Int)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).Carrier),
            (eq' ▸ ((D.obj (n - ((0 : Nat) : Int)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).add u v) :
              (D.obj (n - (q'.val : Int)) q').Carrier) =
            (D.obj (n - (q'.val : Int)) q').add (eq' ▸ u) (eq' ▸ v) := by
          intro q' eq' u v; subst eq'; rfl
        rw [(castStalk (h0eq n).symm).map_add]; exact hgen q hq0 _ _
      · rw [dif_neg hq, dif_neg hq, dif_neg hq]
        let r : Fin (d + 1) := ⟨q.val - 1, by omega⟩
        have hqr : r.succ = q := Fin.ext (by simp only [Fin.val_succ, r]; omega)
        have hgen : ∀ (q' : Fin (d + 2)) (eq' : r.succ = q')
            (u v : (D.obj (n - (r.succ.val : Int)) r.succ).Carrier),
            (eq' ▸ ((D.obj (n - (r.succ.val : Int)) r.succ).add u v) :
              (D.obj (n - (q'.val : Int)) q').Carrier) =
            (D.obj (n - (q'.val : Int)) q').add (eq' ▸ u) (eq' ▸ v) := by
          intro q' eq' u v; subst eq'; rfl
        have hadd_f : (sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).toHom.toFun
            ((stalkAb (sheafFinProd (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int))))).toPresheaf x).add p₁.2 p₂.2) r =
            (stalkAb (godTerm d r (K.obj (n - (r.val : Int)))).toPresheaf x).add
              ((sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).toHom.toFun p₁.2 r)
              ((sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).toHom.toFun p₂.2 r) :=
          congrFun ((sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).toHom.map_add p₁.2 p₂.2) r
        rw [hadd_f]
        exact ((congrArg (fun t => hqr ▸ t) ((castStalk (hreq n r).symm).map_add _ _)).trans (hgen q hqr _ _))
  }
  have hleft : ∀ n f, (invF n).toFun ((toF n).toFun f) = f := fun n f => funext fun q => by
    dsimp only [toF, invF]
    by_cases hq : q.val = 0
    · rw [dif_pos hq]
      have hq0 : q = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hq
      subst hq0
      dsimp only [castStalk]
      have hgen : ∀ (A B : Sheaf X) (e : A = B) (v : (stalkAb A.toPresheaf x).Carrier),
          (e.symm ▸ (e ▸ v) : (stalkAb A.toPresheaf x).Carrier) = v := by intro _ _ e _; cases e; rfl
      exact hgen _ _ (h0eq n) _
    · rw [dif_neg hq]
      let r : Fin (d + 1) := ⟨q.val - 1, by omega⟩
      have hqr : r.succ = q := Fin.ext (by simp only [Fin.val_succ, r]; omega)
      have hri := congrFun ((sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).right_inv
        (fun r => (castStalk (hreq n r)).toFun (f r.succ))) r
      dsimp only at hri
      rw [hri]
      dsimp only [castStalk]
      have hgen : ∀ (A B : Sheaf X) (e : A = B) (v : (stalkAb A.toPresheaf x).Carrier),
          (e.symm ▸ (e ▸ v) : (stalkAb A.toPresheaf x).Carrier) = v := by intro _ _ e _; cases e; rfl
      have hgen2 : ∀ (q₁ q₂ : Fin (d + 2)) (eq : q₁ = q₂),
          (eq ▸ f q₁ : (D.obj (n - (q₂.val : Int)) q₂).Carrier) = f q₂ := by
        intro q₁ q₂ eq; cases eq; rfl
      exact (congrArg (fun t => hqr ▸ t) (hgen _ _ (hreq n r) (f r.succ))).trans (hgen2 r.succ q hqr)
  have hright : ∀ n p, (toF n).toFun ((invF n).toFun p) = p := fun n ⟨p1, p2⟩ => Prod.ext
    (by
      dsimp only [stalkComplex, godementRes] at p1 p2
      dsimp only [toF, invF, D, godementAugDC]
      rw [dif_pos rfl]
      dsimp only [castStalk]
      have hgen : ∀ (A B : Sheaf X) (e : A = B) (v : (stalkAb B.toPresheaf x).Carrier),
          (e ▸ (e.symm ▸ v) : (stalkAb B.toPresheaf x).Carrier) = v := by intro _ _ e _; cases e; rfl
      exact hgen _ _ (h0eq n) p1)
    (by
      have hfn : (fun r : Fin (d + 1) => (castStalk (hreq n r)).toFun ((invF n).toFun (p1, p2) r.succ)) =
          (sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).toHom.toFun p2 := by
        dsimp only [stalkComplex, godementRes] at p1 p2
        dsimp only [invF, D, godementAugDC]
        funext r
        rw [dif_neg (by simp only [Fin.val_succ]; omega)]
        have hr_eq : (⟨r.succ.val - 1, by omega⟩ : Fin (d + 1)) = r := Fin.ext (by simp only [Fin.val_succ]; omega)
        have hgen : ∀ (r' : Fin (d + 1)) (er : r' = r) (hqr : r'.succ = r.succ),
            (castStalk (hreq n r)).toFun
              (hqr ▸ ((castStalk (hreq n r').symm).toFun
                ((sheafFinProdStalkIso (d + 1) (fun u => godTerm d u (K.obj (n - (u.val : Int)))) x).toHom.toFun p2 r'))) =
            (sheafFinProdStalkIso (d + 1) (fun u => godTerm d u (K.obj (n - (u.val : Int)))) x).toHom.toFun p2 r := by
          intro r' er hqr; subst er
          dsimp only [castStalk]
          have hgen2 : ∀ (A B : Sheaf X) (e : A = B) (v : (stalkAb B.toPresheaf x).Carrier),
              (e ▸ (e.symm ▸ v) : (stalkAb B.toPresheaf x).Carrier) = v := by intro _ _ e _; cases e; rfl
          exact hgen2 _ _ (hreq n r') _
        exact hgen _ hr_eq (Fin.ext (by simp only [Fin.val_succ]; omega))
      change (sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).invHom.toFun
        (fun r => (castStalk (hreq n r)).toFun ((invF n).toFun (p1, p2) r.succ)) = p2
      rw [hfn]
      exact (sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).left_inv p2)
  have hcomm_to : ∀ n, abComp ((abCone (stalkComplexMor (godementAug d K) x)).d n) (toF n) =
      abComp (toF (n + 1)) ((totComplex D).d n) := fun n => abHom_ext fun f => Prod.ext
    (by
      dsimp only [abComp, toF, abCone, stalkComplex, stalkComplexMor, totComplex, D, godementAugDC, abNegHom]
      rw [dif_pos rfl]
      dsimp only [natSign, castObj, castStalk]
      rw [if_pos rfl]
      have hgen : ∀ (p₁ p₂ k : Int) (hp : p₁ + 1 = p₂) (ek : p₁ + 1 = k)
          (e0 : augColObj d (K.obj (p₁ + 1)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj k)
          (e1 : augColObj d (K.obj (p₂ + 1)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (k + 1))
          (u : (stalkAb (augColObj d (K.obj (p₁ + 1)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x).Carrier),
          (stalkAb (K.obj (k + 1)).toPresheaf x).neg ((stalkMap (K.d k) x).toFun (e0 ▸ u)) =
          e1 ▸ (hp ▸ ((stalkAb (augColObj d (K.obj (p₁ + 1 + 1)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x).neg
            ((stalkMap (augColMap d ⟨0, Nat.zero_lt_succ (d + 1)⟩ (K.d (p₁ + 1))) x).toFun u))) := by
        intro p₁ p₂ k hp ek e0 e1 u
        cases hp; cases ek
        dsimp only [augColMap]; rw [dif_pos rfl]
        have hgen2 : ∀ (B0 B1 : Sheaf X) (eb0 : K.obj (p₁ + 1) = B0) (eb1 : K.obj (p₁ + 1 + 1) = B1)
            (e0' : B0 = K.obj (p₁ + 1)) (e1' : B1 = K.obj (p₁ + 1 + 1))
            (v : (stalkAb B0.toPresheaf x).Carrier),
            (stalkAb (K.obj (p₁ + 1 + 1)).toPresheaf x).neg ((stalkMap (K.d (p₁ + 1)) x).toFun (e0' ▸ v)) =
            e1' ▸ ((stalkAb B1.toPresheaf x).neg
              ((stalkMap (castSheafHom eb0 eb1 (K.d (p₁ + 1))) x).toFun v)) := by
          intro B0 B1 eb0 eb1 e0' e1' v; cases eb0; cases eb1; rfl
        exact hgen2 _ _ _ _ e0 e1 u
      exact hgen (n - ((0 : Nat) : Int)) (n + 1 - ((0 : Nat) : Int)) (n + 1) (by omega) (by omega)
        (h0eq n) (h0eq (n + 1)) (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))
    (by
      apply sheafFinProdStalkToHom_inj (d + 1) _ x
      have hadd := (sheafFinProdStalkToHom (d + 1) (fun q => godTerm d q (K.obj (n + 1 - (q.val : Int)))) x).map_add
        ((stalkMap ((godementAug d K).f (n + 1)) x).toFun ((castStalk (h0eq n)).toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
        ((stalkMap ((godementRes d K).d n) x).toFun
          ((sheafFinProdStalkIso (d + 1) (fun r => godTerm d r (K.obj (n - (r.val : Int)))) x).invHom.toFun
            (fun r => (castStalk (hreq n r)).toFun (f r.succ))))
      have hrhs : (sheafFinProdStalkToHom (d + 1) (fun q => godTerm d q (K.obj (n + 1 - (q.val : Int)))) x).toFun
          ((sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (n + 1 - (q.val : Int)))) x).invHom.toFun
            (fun r => (castStalk (hreq (n + 1) r)).toFun (((totComplex D).d n).toFun f r.succ))) =
          fun r => (castStalk (hreq (n + 1) r)).toFun (((totComplex D).d n).toFun f r.succ) :=
        sheafFinProdStalk_right_inv (d + 1) _ x _
      refine Eq.trans hadd (Eq.trans ?_ hrhs.symm)
      funext r
      dsimp only [finProdAb, totComplex, D, godementAugDC]
      have hrs_ne : r.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
      rw [dif_neg hrs_ne]
      have haug_r : (sheafFinProdStalkToHom (d + 1) _ x).toFun
          ((stalkMap ((godementAug d K).f (n + 1)) x).toFun ((castStalk (h0eq n)).toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))) r =
          if hr0 : r.val = 0 then
            (castStalk (show godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj (n + 1)) =
              godTerm d r (K.obj (n + 1 - (r.val : Int))) by
                have h1 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = r := Fin.ext hr0.symm
                have h2 : n + 1 = n + 1 - (r.val : Int) := by omega
                rw [h1, ← h2])).toFun
              ((stalkMap (godAug d (K.obj (n + 1))) x).toFun ((castStalk (h0eq n)).toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
          else (stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x).zero := by
        generalize (castStalk (h0eq n)).toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩) = u
        induction u using Quot.ind with
        | _ pu =>
          change (germ (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x pu.hx).toFun
            (if hq : r.val = 0 then
              castGodTerm d K pu.U (by omega) (Fin.ext (by simp only; omega)) (((godAug d (K.obj (n + 1))).app pu.U).toFun pu.s)
            else ((godTerm d r (K.obj (n + 1 - (r.val : Int)))).sec pu.U).zero) = _
          by_cases hr0 : r.val = 0
          · rw [dif_pos hr0, dif_pos hr0]
            dsimp only [castStalk, castGodTerm]
            have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂) (r₁ r₂ : Fin (d + 1)) (hr : r₁ = r₂)
                (s : ((godTerm d r₁ (K.obj p₁)).sec pu.U).Carrier),
                (germ (godTerm d r₂ (K.obj p₂)).toPresheaf x pu.hx).toFun (hr ▸ (hp ▸ s)) =
                (show godTerm d r₁ (K.obj p₁) = godTerm d r₂ (K.obj p₂) by subst hp; subst hr; rfl) ▸
                  ((germ (godTerm d r₁ (K.obj p₁)).toPresheaf x pu.hx).toFun s) := by
              intro _ _ hp _ _ hr _; cases hp; cases hr; rfl
            exact hgen (n + 1) (n + 1 - (r.val : Int)) (by omega) ⟨0, Nat.zero_lt_succ d⟩ r (Fin.ext hr0.symm) _
          · rw [dif_neg hr0, dif_neg hr0]
            exact abHom_map_zero (germ (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x pu.hx)
      have hres_r : ∀ (g : (finProdAb (d + 1) fun q => stalkAb (godTerm d q (K.obj (n - (q.val : Int)))).toPresheaf x).Carrier),
          (sheafFinProdStalkToHom (d + 1) _ x).toFun
            ((stalkMap ((godementRes d K).d n) x).toFun ((sheafFinProdStalkIso (d + 1) _ x).invHom.toFun g)) r =
          let hterm := natSign (stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x) r.val
            ((castStalk (show godTerm d r (K.obj (n - (r.val : Int) + 1)) =
              godTerm d r (K.obj (n + 1 - (r.val : Int))) from congrArg (fun k => godTerm d r (K.obj k)) (by omega))).toFun
              ((stalkMap (godTermMap d r (K.d (n - (r.val : Int)))) x).toFun (g r)))
          if hr0 : r.val = 0 then hterm
          else
            let r' : Fin d := ⟨r.val - 1, by omega⟩
            let vterm := (castStalk (show godTerm d r'.succ (K.obj (n + 1 - (r.val : Int))) =
              godTerm d r (K.obj (n + 1 - (r.val : Int))) from
                congrArg (fun q => godTerm d q (K.obj (n + 1 - (r.val : Int))))
                  (Fin.ext (by simp only [Fin.val_succ, r']; omega)))).toFun
              ((stalkMap (godDiff d r' (K.obj (n + 1 - (r.val : Int)))) x).toFun
                ((castStalk (show godTerm d r'.castSucc (K.obj (n - (r'.castSucc.val : Int))) =
                  godTerm d r'.castSucc (K.obj (n + 1 - (r.val : Int))) from
                    congrArg (fun k => godTerm d r'.castSucc (K.obj k))
                      (by simp only [Fin.val_castSucc, r']; omega))).toFun (g r'.castSucc)))
            (stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x).add hterm vterm := by
        intro g
        have hrep : ∃ a, (sheafFinProdStalkIso (d + 1) _ x).invHom.toFun g = a ∧
            (sheafFinProdStalkToHom (d + 1) _ x).toFun a = g :=
          ⟨_, rfl, sheafFinProdStalk_right_inv (d + 1) _ x g⟩
        rcases hrep with ⟨a, ha1, ha2⟩
        rw [ha1, ← ha2]
        induction a using Quot.ind with
        | _ pa =>
          have hgerm_cast : ∀ {p₁ p₂ : Int} {q₁ q₂ : Fin (d + 1)} (hp : p₁ = p₂) (hq : q₁ = q₂)
              (s : ((godTerm d q₁ (K.obj p₁)).sec pa.U).Carrier),
              (germ (godTerm d q₂ (K.obj p₂)).toPresheaf x pa.hx).toFun (castGodTerm d K pa.U hp hq s) =
              (castStalk (show godTerm d q₁ (K.obj p₁) = godTerm d q₂ (K.obj p₂) by subst hp; subst hq; rfl)).toFun
                ((germ (godTerm d q₁ (K.obj p₁)).toPresheaf x pa.hx).toFun s) := by
            intro _ _ _ _ hp hq _; cases hp; cases hq; rfl
          change (germ (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x pa.hx).toFun
            (let hterm := natSign ((godTerm d r (K.obj (n + 1 - (r.val : Int)))).sec pa.U) r.val
              (castGodTerm d K pa.U (by omega) rfl
                (((godTermMap d r (K.d (n - (r.val : Int)))).app pa.U).toFun (pa.s r)))
             if hq : r.val = 0 then hterm
             else
               let q' : Fin d := ⟨r.val - 1, by omega⟩
               let vterm := castGodTerm d K pa.U rfl (Fin.ext (by simp only [Fin.val_succ, q']; omega))
                 (((godDiff d q' (K.obj (n + 1 - (r.val : Int)))).app pa.U).toFun
                   (castGodTerm d K pa.U (by simp only [Fin.val_castSucc, q']; omega) rfl (pa.s q'.castSucc)))
               ((godTerm d r (K.obj (n + 1 - (r.val : Int)))).sec pa.U).add hterm vterm) = _
          by_cases hr0 : r.val = 0
          · rw [dif_pos hr0, dif_pos hr0]
            rw [natSign_hom, hgerm_cast]; rfl
          · rw [dif_neg hr0, dif_neg hr0]
            rw [(germ _ x pa.hx).map_add, natSign_hom, hgerm_cast, hgerm_cast]
            dsimp only [castStalk]
            have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂) (r' : Fin d)
                (s : ((godTerm d r'.castSucc (K.obj p₁)).sec pa.U).Carrier),
                (germ (godTerm d r'.succ (K.obj p₂)).toPresheaf x pa.hx).toFun
                  (((godDiff d r' (K.obj p₂)).app pa.U).toFun (castGodTerm d K pa.U hp rfl s)) =
                (stalkMap (godDiff d r' (K.obj p₂)) x).toFun
                  ((show godTerm d r'.castSucc (K.obj p₁) = godTerm d r'.castSucc (K.obj p₂) by subst hp; rfl) ▸
                    ((germ (godTerm d r'.castSucc (K.obj p₁)).toPresheaf x pa.hx).toFun s)) := by
              intro _ _ hp _ _; cases hp; rfl
            rw [hgen]; rfl
      change (stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x).add
          ((sheafFinProdStalkToHom (d + 1) (fun q => godTerm d q (K.obj (n + 1 - (q.val : Int)))) x).toFun
            ((stalkMap ((godementAug d K).f (n + 1)) x).toFun ((castStalk (h0eq n)).toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))) r)
          ((sheafFinProdStalkToHom (d + 1) (fun q => godTerm d q (K.obj (n + 1 - (q.val : Int)))) x).toFun
            ((stalkMap ((godementRes d K).d n) x).toFun
              ((sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (n - (q.val : Int)))) x).invHom.toFun
                (fun r => (castStalk (hreq n r)).toFun (f r.succ)))) r) = _
      refine (congrArg₂ (stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x).add haug_r (hres_r _)).trans ?_
      refine Eq.trans ?_ ((castStalk (hreq (n + 1) r)).map_add _ _).symm
      have hhor_eq : natSign (stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x) r.val
            ((castStalk (show godTerm d r (K.obj (n - (r.val : Int) + 1)) =
              godTerm d r (K.obj (n + 1 - (r.val : Int))) from congrArg (fun k => godTerm d r (K.obj k)) (by omega))).toFun
              ((stalkMap (godTermMap d r (K.d (n - (r.val : Int)))) x).toFun ((castStalk (hreq n r)).toFun (f r.succ)))) =
          (castStalk (hreq (n + 1) r)).toFun
            (natSign (stalkAb (augColObj d (K.obj (n + 1 - (r.succ.val : Int) + 1)) r.succ).toPresheaf x) r.succ.val
              (castObj D (by omega) rfl
                ((stalkAb (augColObj d (K.obj (n - (r.succ.val : Int) + 1 + 1)) r.succ).toPresheaf x).neg
                  ((stalkMap (augColMap d r.succ (K.d (n - (r.succ.val : Int) + 1))) x).toFun (f r.succ))))) := by
        dsimp only [castStalk, castObj]
        have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ + 1 = p₂)
            (k₁ : Int) (ek1 : p₁ + 1 = k₁)
            (A0 A1 : Sheaf X) (e0 : augColObj d (K.obj (p₁ + 1)) r.succ = A0)
            (e1 : augColObj d (K.obj (p₂ + 1)) r.succ = A1)
            (eT0 : godTerm d r (K.obj k₁) = A0) (eT1 : godTerm d r (K.obj (k₁ + 1)) = A1)
            (u : (stalkAb (augColObj d (K.obj (p₁ + 1)) r.succ).toPresheaf x).Carrier),
            natSign (stalkAb A1.toPresheaf x) r.val
              ((stalkMap (castSheafHom eT0 eT1 (godTermMap d r (K.d k₁))) x).toFun (e0 ▸ u)) =
            e1 ▸ (natSign (stalkAb (augColObj d (K.obj (p₂ + 1)) r.succ).toPresheaf x) r.succ.val
              (hp ▸ ((stalkAb (augColObj d (K.obj (p₁ + 1 + 1)) r.succ).toPresheaf x).neg
                ((stalkMap (augColMap d r.succ (K.d (p₁ + 1))) x).toFun u)))) := by
          intro p₁ p₂ hp k₁ ek1 A0 A1 e0 e1 eT0 eT1 u
          cases hp; cases ek1; cases eT0; cases eT1
          simp only [Fin.val_succ]
          rw [natSign_succ_neg]
          dsimp only [augColMap]; rw [dif_neg hrs_ne]
          have hreq' : (⟨r.succ.val - 1, by omega⟩ : Fin (d + 1)) = r := Fin.ext (by simp only [Fin.val_succ]; omega)
          have hgen2 : ∀ (r' : Fin (d + 1)) (er : r' = r) (B0 B1 : Sheaf X)
              (eb0 : godTerm d r' (K.obj (p₁ + 1)) = B0) (eb1 : godTerm d r' (K.obj (p₁ + 1 + 1)) = B1)
              (eB0 : B0 = godTerm d r (K.obj (p₁ + 1))) (eB1 : B1 = godTerm d r (K.obj (p₁ + 1 + 1)))
              (v : (stalkAb B0.toPresheaf x).Carrier),
              natSign (stalkAb (godTerm d r (K.obj (p₁ + 1 + 1))).toPresheaf x) r.val
                ((stalkMap (godTermMap d r (K.d (p₁ + 1))) x).toFun (eB0 ▸ v)) =
              eB1 ▸ (natSign (stalkAb B1.toPresheaf x) r.val
                ((stalkMap (castSheafHom eb0 eb1 (godTermMap d r' (K.d (p₁ + 1)))) x).toFun v)) := by
            intro r' er B0 B1 eb0 eb1 eB0 eB1 v; subst er; cases eb0; cases eb1; rfl
          exact hgen2 _ hreq' _ _ _ _ e0 e1 u
        have hstep : (show godTerm d r (K.obj (n - (r.val : Int) + 1)) =
            godTerm d r (K.obj (n + 1 - (r.val : Int))) from congrArg (fun k => godTerm d r (K.obj k)) (by omega)) ▸
            ((stalkMap (godTermMap d r (K.d (n - (r.val : Int)))) x).toFun ((hreq n r) ▸ f r.succ)) =
            (stalkMap (castSheafHom rfl (congrArg (fun k => godTerm d r (K.obj k)) (by omega))
              (godTermMap d r (K.d (n - (r.val : Int))))) x).toFun ((hreq n r) ▸ f r.succ) :=
          (stalkMap_castSheafHom rfl (congrArg (fun k => godTerm d r (K.obj k)) (by omega)) _ x _).symm
        refine (congrArg (natSign (stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x) r.val) hstep).trans ?_
        exact hgen (n - (r.succ.val : Int)) (n + 1 - (r.succ.val : Int)) (by omega)
          (n - (r.val : Int)) (by simp only [Fin.val_succ]; omega)
          (godTerm d r (K.obj (n - (r.val : Int)))) (godTerm d r (K.obj (n + 1 - (r.val : Int))))
          (hreq n r) (hreq (n + 1) r) rfl (congrArg (fun k => godTerm d r (K.obj k)) (by omega)) (f r.succ)
      by_cases hr0 : r.val = 0
      · rw [dif_pos hr0, dif_pos hr0, hhor_eq]
        rw [(stalkAb (godTerm d r (K.obj (n + 1 - (r.val : Int)))).toPresheaf x).add_comm]
        congr 1
        dsimp only [castStalk, castObj]
        have hq0_eq : (⟨r.succ.val - 1, by omega⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ :=
          Fin.ext (by simp only [Fin.val_succ]; omega)
        have hgen : ∀ (q' : Fin (d + 1)) (eq' : q' = ⟨0, Nat.zero_lt_succ d⟩)
            (r₁ : Fin (d + 2)) (hq's : q'.succ = r₁)
            (p₀ p₁ p₂ : Int) (hp : p₁ = p₂) (hp0 : p₀ = p₁) (hp2 : p₂ + 1 = n + 1)
            (A1 : Sheaf X)
            (e0 : augColObj d (K.obj (p₀ + 1)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (n + 1))
            (e1 : augColObj d (K.obj (p₂ + 1)) r₁ = A1)
            (eG : godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj (n + 1)) = A1)
            (u0 : (stalkAb (augColObj d (K.obj (p₀ + 1)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x).Carrier)
            (u1 : (stalkAb (augColObj d (K.obj (p₁ + 1)) q'.castSucc).toPresheaf x).Carrier)
            (hu : HEq u0 u1),
            eG ▸ ((stalkMap (godAug d (K.obj (n + 1))) x).toFun (e0 ▸ u0)) =
            e1 ▸ (hq's ▸ ((stalkMap (augColDiff d q' (K.obj (p₂ + 1))) x).toFun (hp ▸ u1))) := by
          intro q' eq' r₁ hq's p₀ p₁ p₂ hp hp0 hp2 A1 e0 e1 eG u0 u1 hu
          subst eq'; subst hq's; subst hp; subst hp0; cases eG; cases hu
          dsimp only [augColDiff]; rw [dif_pos rfl]
          have hgen2 : ∀ (k : Int) (hk : k = n + 1) (B0 B1 : Sheaf X)
              (eb0 : K.obj k = B0) (eb1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj k) = B1)
              (eB0 : B0 = K.obj (n + 1)) (eB1 : B1 = godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj (n + 1)))
              (v : (stalkAb B0.toPresheaf x).Carrier),
              (stalkMap (godAug d (K.obj (n + 1))) x).toFun (eB0 ▸ v) =
              eB1 ▸ ((stalkMap (castSheafHom eb0 eb1 (godAug d (K.obj k))) x).toFun v) := by
            intro k hk B0 B1 eb0 eb1 eB0 eB1 v; subst hk; cases eb0; cases eb1; rfl
          exact hgen2 (p₀ + 1) hp2 _ _ _ _ e0 e1 u0
        exact hgen ⟨r.succ.val - 1, by omega⟩ hq0_eq r.succ (Fin.ext (by simp only [Fin.val_succ]; omega))
          (n - ((0 : Nat) : Int)) (n - ((⟨r.succ.val - 1, by omega⟩ : Fin (d + 1)).castSucc.val : Int))
          (n + 1 - (r.succ.val : Int))
          (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
          (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)
          (by simp only [Fin.val_succ]; omega)
          (godTerm d r (K.obj (n + 1 - (r.val : Int))))
          (h0eq n) (hreq (n + 1) r)
          (by have h1 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = r := Fin.ext hr0.symm
              have h2 : n + 1 = n + 1 - (r.val : Int) := by omega
              rw [h1, ← h2])
          (f ⟨0, Nat.zero_lt_succ (d + 1)⟩) (f (⟨r.succ.val - 1, by omega⟩ : Fin (d + 1)).castSucc)
          ((show ∀ (q₁ q₂ : Fin (d + 2)), q₁ = q₂ → HEq (f q₁) (f q₂) from fun q₁ q₂ hc => by subst hc; exact HEq.rfl)
            ⟨0, Nat.zero_lt_succ (d + 1)⟩ (⟨r.succ.val - 1, by omega⟩ : Fin (d + 1)).castSucc
            (Fin.ext (by simp only [Fin.val_castSucc, Fin.val_succ]; omega)))
      · rw [dif_neg hr0, dif_neg hr0, (stalkAb _ x).zero_add]
        dsimp only [abComp, abNegHom]
        rw [hhor_eq]
        congr 1
        dsimp only [castStalk, castObj]
        let r' : Fin d := ⟨r.val - 1, by omega⟩
        let q' : Fin (d + 1) := ⟨r.succ.val - 1, by omega⟩
        have hq'_ne : q'.val ≠ 0 := by simp only [q', Fin.val_succ]; omega
        have hq'_eq : (⟨q'.val - 1, by omega⟩ : Fin d) = r' := Fin.ext (by simp only [q', r', Fin.val_succ]; omega)
        have hqc_eq : q'.castSucc = r'.castSucc.succ := Fin.ext (by simp only [q', r', Fin.val_castSucc, Fin.val_succ]; omega)
        have hgen : ∀ (p₁ p₂ p₃ p₄ : Int) (hp : p₁ = p₂) (ep2 : p₂ + 1 = p₃) (ep1 : p₁ + 1 = p₄)
            (r₁ : Fin (d + 2)) (hq's : q'.succ = r₁)
            (e1 : augColObj d (K.obj (p₂ + 1)) r₁ = godTerm d r (K.obj p₃))
            (e0 : augColObj d (K.obj (p₁ + 1)) q'.castSucc = godTerm d r'.castSucc (K.obj p₄))
            (eT : godTerm d r'.succ (K.obj p₃) = godTerm d r (K.obj p₃))
            (eS : godTerm d r'.castSucc (K.obj p₄) = godTerm d r'.castSucc (K.obj p₃))
            (u : (stalkAb (augColObj d (K.obj (p₁ + 1)) q'.castSucc).toPresheaf x).Carrier),
            eT ▸ ((stalkMap (godDiff d r' (K.obj p₃)) x).toFun (eS ▸ (e0 ▸ u))) =
            e1 ▸ (hq's ▸ ((stalkMap (augColDiff d q' (K.obj (p₂ + 1))) x).toFun (hp ▸ u))) := by
          intro p₁ p₂ p₃ p₄ hp ep2 ep1 r₁ hq's e1 e0 eT eS u
          cases hp; cases ep2; cases ep1; cases hq's
          dsimp only [augColDiff]; rw [dif_neg hq'_ne]
          have hgen2 : ∀ (r'' : Fin d) (er'' : r'' = r')
              (B0 B1 : Sheaf X)
              (eb0 : godTerm d r''.castSucc (K.obj (p₁ + 1)) = B0)
              (eb1 : godTerm d r''.succ (K.obj (p₁ + 1)) = B1)
              (eB0 : B0 = godTerm d r'.castSucc (K.obj (p₁ + 1)))
              (eB1 : B1 = godTerm d r (K.obj (p₁ + 1)))
              (v : (stalkAb B0.toPresheaf x).Carrier),
              eT ▸ ((stalkMap (godDiff d r' (K.obj (p₁ + 1))) x).toFun (eB0 ▸ v)) =
              eB1 ▸ ((stalkMap (castSheafHom eb0 eb1 (godDiff d r'' (K.obj (p₁ + 1)))) x).toFun v) := by
            intro r'' er'' B0 B1 eb0 eb1 eB0 eB1 v
            subst er''; cases eb0; cases eb1; rfl
          exact hgen2 _ hq'_eq _ _ _ _ e0 e1 u
        have hf_cast : (castStalk (hreq n r'.castSucc)).toFun (f r'.castSucc.succ) =
            (castStalk (show augColObj d (K.obj (n - (q'.castSucc.val : Int) + 1)) q'.castSucc =
              godTerm d r'.castSucc (K.obj (n - (r'.castSucc.val : Int))) by rw [hqc_eq]; exact hreq n r'.castSucc)).toFun
              (f q'.castSucc) :=
          (show ∀ (q₁ q₂ : Fin (d + 2)) (hq : q₁ = q₂)
              (e : augColObj d (K.obj (n - (q₂.val : Int) + 1)) q₂ = godTerm d r'.castSucc (K.obj (n - (r'.castSucc.val : Int)))),
              (castStalk e).toFun (f q₂) = (castStalk (hq ▸ e)).toFun (f q₁) from
            fun q₁ q₂ hq e => by subst hq; rfl) q'.castSucc r'.castSucc.succ hqc_eq (hreq n r'.castSucc)
        dsimp only [castStalk] at hf_cast
        rw [hf_cast]
        exact hgen (n - (q'.castSucc.val : Int)) (n + 1 - (r.succ.val : Int))
          (n + 1 - (r.val : Int)) (n - (r'.castSucc.val : Int))
          (by simp only [q', Fin.val_castSucc, Fin.val_succ]; omega)
          (by simp only [Fin.val_succ]; omega)
          (by simp only [q', r', Fin.val_castSucc, Fin.val_succ]; omega)
          r.succ (Fin.ext (by simp only [q', Fin.val_succ]; omega))
          (hreq (n + 1) r)
          (by rw [hqc_eq]; exact hreq n r'.castSucc)
          (congrArg (fun q => godTerm d q (K.obj (n + 1 - (r.val : Int)))) (Fin.ext (by simp only [Fin.val_succ, r']; omega)))
          (congrArg (fun k => godTerm d r'.castSucc (K.obj k)) (by simp only [Fin.val_castSucc, r']; omega))
          (f q'.castSucc))
  let toM : AbComplexMor (totComplex D) (abCone (stalkComplexMor (godementAug d K) x)) := ⟨toF, hcomm_to⟩
  let invM : AbComplexMor (abCone (stalkComplexMor (godementAug d K) x)) (totComplex D) := {
    f := invF
    comm n := abHom_ext fun p => by
      dsimp only [abComp]
      have h1 := hleft (n + 1) (((totComplex D).d n).toFun ((invF n).toFun p))
      have h2 := congrArg (fun m => m.toFun ((invF n).toFun p)) (hcomm_to n)
      dsimp only [abComp] at h2
      rw [hright n p] at h2
      rw [← h1, ← h2]
  }
  let iso : AbComplexIso (totComplex D) (abCone (stalkComplexMor (godementAug d K) x)) :=
    ⟨toM, invM, hleft, hright⟩
  exact (abComplexQuasiIso_iff_cone_acyclic (stalkComplexMor (godementAug d K) x)).mpr
    (abComplexAcyclic_of_iso iso hD_acyc)

/-! ### 6D. Tensoring with `A` Preserves `godementAug` Quasi-Isomorphisms & K-Flatness -/

private def listSum {α : Type} (G : AbGroup) (l : List α) (f : α → G.Carrier) : G.Carrier :=
  l.foldr (fun a acc => G.add (f a) acc) G.zero

private theorem listSum_cons {α : Type} (G : AbGroup) (a : α) (xs : List α) (f : α → G.Carrier) :
    listSum G (a :: xs) f = G.add (f a) (listSum G xs f) := rfl

private theorem listSum_zero {α : Type} (G : AbGroup) (l : List α) (f : α → G.Carrier)
    (hf : ∀ a ∈ l, f a = G.zero) : listSum G l f = G.zero := by
  induction l with
  | nil => rfl
  | cons a xs ih =>
    rw [listSum_cons, hf a (List.mem_cons_self ..), G.zero_add]
    exact ih (fun b hb => hf b (List.mem_cons_of_mem a hb))

private theorem listSum_add {α : Type} (G : AbGroup) (l : List α) (f g : α → G.Carrier) :
    listSum G l (fun a => G.add (f a) (g a)) = G.add (listSum G l f) (listSum G l g) := by
  induction l with
  | nil => exact (G.zero_add G.zero).symm
  | cons a xs ih =>
    rw [listSum_cons, listSum_cons, listSum_cons, ih]
    have h4 : ∀ u v w y : G.Carrier, G.add (G.add u v) (G.add w y) = G.add (G.add u w) (G.add v y) := by
      intro u v w y
      rw [G.add_assoc u v, ← G.add_assoc v w y, G.add_comm v w, G.add_assoc w v y, ← G.add_assoc u w]
    exact h4 _ _ _ _

private theorem listSum_hom {α : Type} {G H : AbGroup} (φ : AbHom G H) (l : List α) (f : α → G.Carrier) :
    φ.toFun (listSum G l f) = listSum H l (fun a => φ.toFun (f a)) := by
  induction l with
  | nil => exact abHom_map_zero φ
  | cons a xs ih =>
    rw [listSum_cons, listSum_cons, φ.map_add, ih]

private theorem listSum_single {α : Type} (G : AbGroup) (l : List α) (f : α → G.Carrier) (a₀ : α)
    (hnodup : l.Nodup) (hmem : a₀ ∈ l) (hzero : ∀ a ∈ l, a ≠ a₀ → f a = G.zero) :
    listSum G l f = f a₀ := by
  induction l with
  | nil => cases hmem
  | cons a xs ih =>
    rw [listSum_cons]
    rcases List.nodup_cons.mp hnodup with ⟨hna, hnd⟩
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [listSum_zero G xs f (fun b hb => hzero b (List.mem_cons_of_mem a₀ hb) (fun h => hna (h ▸ hb))), ab_add_zero]
    · have hne : a ≠ a₀ := fun h => hna (h ▸ hmem')
      rw [hzero a (List.mem_cons_self ..) hne, G.zero_add]
      exact ih hnd hmem' (fun b hb hbne => hzero b (List.mem_cons_of_mem a hb) hbne)

private theorem listSum_tensor_right {α : Type} (M B : AbGroup) (s : Bool) (m₀ : M.Carrier)
    (l : List α) (f : α → B.Carrier) :
    listSum (tensorAb M B) l (fun a => Quot.mk (TensorRel M B) [(s, m₀, f a)]) =
    Quot.mk (TensorRel M B) [(s, m₀, listSum B l f)] := by
  induction l with
  | nil => exact (tensorAb_zero_right_elem M B s m₀).symm
  | cons a xs ih =>
    change (tensorAb M B).add (Quot.mk (TensorRel M B) [(s, m₀, f a)])
      (listSum (tensorAb M B) xs (fun a => Quot.mk (TensorRel M B) [(s, m₀, f a)])) =
      Quot.mk (TensorRel M B) [(s, m₀, B.add (f a) (listSum B xs f))]
    rw [ih]
    exact (Quot.sound (TensorRel.add_right s m₀ (f a) (listSum B xs f))).symm

private def finProdProj (m : Nat) (B : Fin m → AbGroup) (q : Fin m) :
    AbHom (finProdAb m B) (B q) where
  toFun g := g q
  map_add _ _ := rfl

private def finProdIncl (m : Nat) (B : Fin m → AbGroup) (q : Fin m) :
    AbHom (B q) (finProdAb m B) where
  toFun v q' := if h : q = q' then h ▸ v else (B q').zero
  map_add a b := funext fun q' => by
    dsimp only [finProdAb]
    by_cases h : q = q'
    · subst h; rw [dif_pos rfl, dif_pos rfl, dif_pos rfl]
    · rw [dif_neg h, dif_neg h, dif_neg h]; exact ((B q').zero_add _).symm

/-- Canonical isomorphism `M ⊗_ℤ (∏_{q : Fin m} B_q) ≅ ∏_{q : Fin m} (M ⊗_ℤ B_q)`. -/
private def tensorFinProdIso (M : AbGroup) (m : Nat) (B : Fin m → AbGroup) :
    AbIso (tensorAb M (finProdAb m B)) (finProdAb m fun q => tensorAb M (B q)) where
  toHom := {
    toFun z q := (tensorAbMap (abId M) (finProdProj m B q)).toFun z
    map_add z₁ z₂ := funext fun q => (tensorAbMap (abId M) (finProdProj m B q)).map_add z₁ z₂
  }
  invHom := {
    toFun g := listSum (tensorAb M (finProdAb m B)) (List.finRange m)
      (fun q => (tensorAbMap (abId M) (finProdIncl m B q)).toFun (g q))
    map_add g₁ g₂ := by
      dsimp only [finProdAb]
      rw [← listSum_add]
      congr 1; funext q
      exact (tensorAbMap (abId M) (finProdIncl m B q)).map_add (g₁ q) (g₂ q)
  }
  left_inv z := by
    induction z using Quot.ind with
    | _ l =>
      induction l with
      | nil =>
        change listSum (tensorAb M (finProdAb m B)) (List.finRange m)
          (fun q => (tensorAbMap (abId M) (finProdIncl m B q)).toFun (tensorAb M (B q)).zero) = _
        exact listSum_zero _ _ _ (fun q _ => abHom_map_zero _)
      | cons p xs ih =>
        rcases p with ⟨s, m₀, b⟩
        let g1 : (tensorAb M (finProdAb m B)).Carrier := Quot.mk (TensorRel M (finProdAb m B)) [(s, m₀, b)]
        let g2 : (tensorAb M (finProdAb m B)).Carrier := Quot.mk (TensorRel M (finProdAb m B)) xs
        have hcons : (Quot.mk (TensorRel M (finProdAb m B)) ((s, m₀, b) :: xs) :
            (tensorAb M (finProdAb m B)).Carrier) = (tensorAb M (finProdAb m B)).add g1 g2 := rfl
        have hstep : listSum (tensorAb M (finProdAb m B)) (List.finRange m)
            (fun q => (tensorAbMap (abId M) (finProdIncl m B q)).toFun
              ((tensorAbMap (abId M) (finProdProj m B q)).toFun ((tensorAb M (finProdAb m B)).add g1 g2))) =
            (tensorAb M (finProdAb m B)).add
              (listSum (tensorAb M (finProdAb m B)) (List.finRange m)
                (fun q => (tensorAbMap (abId M) (finProdIncl m B q)).toFun
                  ((tensorAbMap (abId M) (finProdProj m B q)).toFun g1)))
              (listSum (tensorAb M (finProdAb m B)) (List.finRange m)
                (fun q => (tensorAbMap (abId M) (finProdIncl m B q)).toFun
                  ((tensorAbMap (abId M) (finProdProj m B q)).toFun g2))) := by
          rw [← listSum_add]
          exact congrArg (listSum (tensorAb M (finProdAb m B)) (List.finRange m)) (funext fun q => by
            rw [(tensorAbMap (abId M) (finProdProj m B q)).map_add,
              (tensorAbMap (abId M) (finProdIncl m B q)).map_add])
        change listSum (tensorAb M (finProdAb m B)) (List.finRange m)
          (fun q => (tensorAbMap (abId M) (finProdIncl m B q)).toFun
            ((tensorAbMap (abId M) (finProdProj m B q)).toFun (Quot.mk (TensorRel M (finProdAb m B)) ((s, m₀, b) :: xs)))) = _
        have ih' : listSum (tensorAb M (finProdAb m B)) (List.finRange m)
            (fun q => (tensorAbMap (abId M) (finProdIncl m B q)).toFun
              ((tensorAbMap (abId M) (finProdProj m B q)).toFun g2)) = g2 := ih
        rw [hcons, hstep, ih']
        apply congrArg (fun t => (tensorAb M (finProdAb m B)).add t g2)
        have hsing : listSum (tensorAb M (finProdAb m B)) (List.finRange m)
            (fun q => Quot.mk (TensorRel M (finProdAb m B)) [(s, m₀, (finProdIncl m B q).toFun (b q))]) =
            Quot.mk (TensorRel M (finProdAb m B))
              [(s, m₀, listSum (finProdAb m B) (List.finRange m) (fun q => (finProdIncl m B q).toFun (b q)))] :=
          listSum_tensor_right M (finProdAb m B) s m₀ (List.finRange m) (fun q => (finProdIncl m B q).toFun (b q))
        have hsum_b : listSum (finProdAb m B) (List.finRange m) (fun q => (finProdIncl m B q).toFun (b q)) = b := by
          funext q₀
          have heval := listSum_hom (finProdProj m B q₀) (List.finRange m) (fun q => (finProdIncl m B q).toFun (b q))
          dsimp only [finProdProj] at heval
          rw [heval]
          have h1 := listSum_single (B q₀) (List.finRange m)
            (fun q => (finProdIncl m B q).toFun (b q) q₀) q₀
            (List.nodup_finRange m) (List.mem_finRange q₀)
            (fun q _ hne => by dsimp only [finProdIncl]; rw [dif_neg hne])
          rw [h1]; dsimp only [finProdIncl]; rw [dif_pos rfl]
        exact hsing.trans (by rw [hsum_b])
  right_inv g := funext fun q₀ => by
    dsimp only
    rw [listSum_hom (tensorAbMap (abId M) (finProdProj m B q₀))]
    have h1 := listSum_single (tensorAb M (B q₀)) (List.finRange m)
      (fun q => (tensorAbMap (abId M) (finProdProj m B q₀)).toFun
        ((tensorAbMap (abId M) (finProdIncl m B q)).toFun (g q))) q₀
      (List.nodup_finRange m) (List.mem_finRange q₀)
      (fun q _ hne => by
        rw [tensorAbMap_comp]
        have hzero : abComp (finProdProj m B q₀) (finProdIncl m B q) = abZero (B q) (B q₀) :=
          abHom_ext fun v => by dsimp only [abComp, abZero, finProdProj, finProdIncl]; rw [dif_neg hne]
        rw [hzero, tensorAbMap_zero_right])
    rw [h1, tensorAbMap_comp]
    have hid1 : abComp (abId M) (abId M) = abId M := abHom_ext fun _ => rfl
    have hid2 : abComp (finProdProj m B q₀) (finProdIncl m B q₀) = abId (B q₀) :=
      abHom_ext fun v => by dsimp only [abComp, abId, finProdProj, finProdIncl]; rw [dif_pos rfl]
    rw [hid1, hid2, tensorAbMap_id]

/-- Canonical isomorphism `⨁_{r ∈ I} (∏_{q : Fin m} C r q) ≅ ∏_{q : Fin m} (⨁_{r ∈ I} C r q)`. -/
private def directSumFinProdIso (I : Type) (m : Nat) (C : I → Fin m → AbGroup) :
    AbIso (directSumAb I fun r => finProdAb m (C r))
      (finProdAb m fun q => directSumAb I fun r => C r q) where
  toHom := {
    toFun g q := ⟨fun r => g.1 r q,
      ⟨Classical.choose g.2, fun r hr => congrFun (Classical.choose_spec g.2 r hr) q⟩⟩
    map_add _ _ := funext fun _ => Subtype.ext rfl
  }
  invHom := {
    toFun h := ⟨fun r q => (h q).1 r,
      ⟨(List.finRange m).flatMap (fun q => Classical.choose (h q).2),
       fun r hr => funext fun q =>
         Classical.choose_spec (h q).2 r (fun hm => hr (List.mem_flatMap.mpr ⟨q, List.mem_finRange q, hm⟩))⟩⟩
    map_add _ _ := Subtype.ext rfl
  }
  left_inv _ := Subtype.ext rfl
  right_inv _ := funext fun _ => Subtype.ext rfl

private theorem intSignAction_zero (G : AbGroup) (k : Int) :
    intSignAction G k G.zero = G.zero := by
  dsimp only [intSignAction]
  by_cases h : k % 2 = 0
  · rw [if_pos h]
  · rw [if_neg h, ab_neg_zero]

private theorem intSignAction_add (G : AbGroup) (k : Int) (a b : G.Carrier) :
    intSignAction G k (G.add a b) = G.add (intSignAction G k a) (intSignAction G k b) := by
  dsimp only [intSignAction]
  by_cases h : k % 2 = 0
  · simp only [if_pos h]
  · simp only [if_neg h]; exact ab_neg_add_dist G a b

private theorem intSignAction_neg (G : AbGroup) (k : Int) (a : G.Carrier) :
    intSignAction G k (G.neg a) = G.neg (intSignAction G k a) := by
  dsimp only [intSignAction]
  by_cases h : k % 2 = 0
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem intSignAction_hom {G H : AbGroup} (φ : AbHom G H) (k : Int) (a : G.Carrier) :
    φ.toFun (intSignAction G k a) = intSignAction H k (φ.toFun a) := by
  dsimp only [intSignAction]
  by_cases h : k % 2 = 0
  · simp only [if_pos h]
  · simp only [if_neg h]; exact abHom_map_neg φ a

private theorem intSignAction_invol (G : AbGroup) (k : Int) (a : G.Carrier) :
    intSignAction G k (intSignAction G k a) = a := by
  dsimp only [intSignAction]
  by_cases h : k % 2 = 0
  · simp only [if_pos h]
  · simp only [if_neg h]; exact ab_neg_neg G a

private theorem intSignAction_sub_one (G : AbGroup) (k : Int) (a : G.Carrier) :
    intSignAction G (k - 1) a = G.neg (intSignAction G k a) := by
  dsimp only [intSignAction]
  by_cases h : k % 2 = 0
  · have h1 : ¬ ((k - 1) % 2 = 0) := by omega
    rw [if_pos h, if_neg h1]
  · have h1 : (k - 1) % 2 = 0 := by omega
    rw [if_neg h, if_pos h1, ab_neg_neg]

private def colSign {d : Nat} (G : AbGroup) (q : Fin (d + 2)) (v : G.Carrier) : G.Carrier :=
  if q.val = 0 then G.neg v else natSign G q.val v

private theorem colSign_zero {d : Nat} (G : AbGroup) (q : Fin (d + 2)) :
    colSign G q G.zero = G.zero := by
  dsimp only [colSign]
  by_cases h : q.val = 0
  · rw [if_pos h, ab_neg_zero]
  · rw [if_neg h, natSign_zero]

private theorem natSign_neg (G : AbGroup) (k : Nat) (a : G.Carrier) :
    natSign G k (G.neg a) = G.neg (natSign G k a) := by
  dsimp only [natSign]
  by_cases h : k % 2 = 0
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem colSign_add {d : Nat} (G : AbGroup) (q : Fin (d + 2)) (a b : G.Carrier) :
    colSign G q (G.add a b) = G.add (colSign G q a) (colSign G q b) := by
  dsimp only [colSign]
  by_cases h : q.val = 0
  · simp only [if_pos h]; exact ab_neg_add_dist G a b
  · simp only [if_neg h]; exact natSign_add G q.val a b

private theorem colSign_neg {d : Nat} (G : AbGroup) (q : Fin (d + 2)) (a : G.Carrier) :
    colSign G q (G.neg a) = G.neg (colSign G q a) := by
  dsimp only [colSign]
  by_cases h : q.val = 0
  · simp only [if_pos h]
  · simp only [if_neg h]; exact natSign_neg G q.val a

private theorem colSign_hom {d : Nat} {G H : AbGroup} (φ : AbHom G H) (q : Fin (d + 2)) (a : G.Carrier) :
    φ.toFun (colSign G q a) = colSign H q (φ.toFun a) := by
  dsimp only [colSign]
  by_cases h : q.val = 0
  · simp only [if_pos h]; exact abHom_map_neg φ a
  · simp only [if_neg h]; exact natSign_hom φ q.val a

private theorem natSign_colSign_succ {d : Nat} (G : AbGroup) (r : Fin (d + 1)) (v : G.Carrier) :
    natSign G r.succ.val (colSign G r.succ v) = v := by
  dsimp only [colSign, natSign]
  have hne : r.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
  simp only [if_neg hne]
  by_cases h : r.succ.val % 2 = 0
  · simp only [if_pos h]
  · simp only [if_neg h]; exact ab_neg_neg G v

private theorem colSign_step_neg {d : Nat} (G : AbGroup) (q : Fin (d + 1)) (hq : q.val ≠ 0) (v : G.Carrier) :
    colSign G q.succ v = G.neg (colSign G q.castSucc v) := by
  dsimp only [colSign, natSign]
  simp only [Fin.val_succ, Fin.val_castSucc]
  have hne1 : q.val + 1 ≠ 0 := by omega
  simp only [if_neg hne1, if_neg hq]
  by_cases h : q.val % 2 = 0
  · have h1 : ¬ ((q.val + 1) % 2 = 0) := by omega
    simp only [if_pos h, if_neg h1]
  · have h1 : (q.val + 1) % 2 = 0 := by omega
    simp only [if_neg h, if_pos h1]
    exact (ab_neg_neg G v).symm

private def castTensorStalk {X : TopSpace} (x : X.Pt) {F₁ F₂ G₁ G₂ : Sheaf X}
    (hF : F₁ = F₂) (hG : G₁ = G₂) :
    AbHom (tensorAb (stalkAb F₁.toPresheaf x) (stalkAb G₁.toPresheaf x))
      (tensorAb (stalkAb F₂.toPresheaf x) (stalkAb G₂.toPresheaf x)) where
  toFun v := hG ▸ (hF ▸ v)
  map_add _ _ := by cases hF; cases hG; rfl

private theorem castTensorStalk_colSign {X : TopSpace} (x : X.Pt) {d : Nat}
    {F₁ F₂ G₁ G₂ : Sheaf X} (hF : F₁ = F₂) (hG : G₁ = G₂) (q : Fin (d + 2))
    (u : (tensorAb (stalkAb F₁.toPresheaf x) (stalkAb G₁.toPresheaf x)).Carrier) :
    (castTensorStalk x hF hG).toFun (colSign _ q u) =
    colSign _ q ((castTensorStalk x hF hG).toFun u) := by
  cases hF; cases hG; rfl

private theorem castTensorStalk_intSign {X : TopSpace} (x : X.Pt)
    {F₁ F₂ G₁ G₂ : Sheaf X} (hF : F₁ = F₂) (hG : G₁ = G₂) (k : Int)
    (u : (tensorAb (stalkAb F₁.toPresheaf x) (stalkAb G₁.toPresheaf x)).Carrier) :
    (castTensorStalk x hF hG).toFun (intSignAction _ k u) =
    intSignAction _ k ((castTensorStalk x hF hG).toFun u) := by
  cases hF; cases hG; rfl

private theorem castTensorStalk_neg {X : TopSpace} (x : X.Pt)
    {F₁ F₂ G₁ G₂ : Sheaf X} (hF : F₁ = F₂) (hG : G₁ = G₂)
    (u : (tensorAb (stalkAb F₁.toPresheaf x) (stalkAb G₁.toPresheaf x)).Carrier) :
    (castTensorStalk x hF hG).toFun ((tensorAb _ _).neg u) =
    (tensorAb _ _).neg ((castTensorStalk x hF hG).toFun u) := by
  cases hF; cases hG; rfl

private theorem castTensorStalk_natSign {X : TopSpace} (x : X.Pt)
    {F₁ F₂ G₁ G₂ : Sheaf X} (hF : F₁ = F₂) (hG : G₁ = G₂) (k : Nat)
    (u : (tensorAb (stalkAb F₁.toPresheaf x) (stalkAb G₁.toPresheaf x)).Carrier) :
    (castTensorStalk x hF hG).toFun (natSign _ k u) =
    natSign _ k ((castTensorStalk x hF hG).toFun u) := by
  cases hF; cases hG; rfl

private theorem castTensorStalk_symm_left {X : TopSpace} (x : X.Pt)
    {F P Q : Sheaf X} (e : P = Q)
    (u : (tensorAb (stalkAb F.toPresheaf x) (stalkAb P.toPresheaf x)).Carrier) :
    (castTensorStalk x rfl e.symm).toFun ((castTensorStalk x rfl e).toFun u) = u := by
  cases e; rfl

private theorem castTensorStalk_symm_right {X : TopSpace} (x : X.Pt)
    {F P Q : Sheaf X} (e : P = Q)
    (u : (tensorAb (stalkAb F.toPresheaf x) (stalkAb Q.toPresheaf x)).Carrier) :
    (castTensorStalk x rfl e).toFun ((castTensorStalk x rfl e.symm).toFun u) = u := by
  cases e; rfl

private def tenDC_T {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (p r : Int) (q : Fin (d + 2)) : AbGroup :=
  tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj (p + 1 - r)) q).toPresheaf x)

private def tenDC_dh {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (p : Int) (q : Fin (d + 2)) :
    AbHom (directSumAb Int fun r => tenDC_T d A K x p r q)
      (directSumAb Int fun r => tenDC_T d A K x (p + 1) r q) where
  toFun g := ⟨fun r =>
    let tA := colSign (tenDC_T d A K x (p + 1) r q) q
      ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
          (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
        ((tensorAbMap (stalkMap (A.d (r - 1)) x)
            (abId (stalkAb (augColObj d (K.obj (p + 1 - (r - 1))) q).toPresheaf x))).toFun (g.1 (r - 1))))
    let tK := (tenDC_T d A K x (p + 1) r q).neg (intSignAction (tenDC_T d A K x (p + 1) r q) r
      ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
        ((tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
            (stalkMap (augColMap d q (K.d (p + 1 - r))) x)).toFun (g.1 r))))
    (tenDC_T d A K x (p + 1) r q).add tA tK,
    by
      rcases g.2 with ⟨l, hl⟩
      refine ⟨l ++ l.map (· + 1), fun r hr => ?_⟩
      have hr1 : r ∉ l := fun hm => hr (List.mem_append_left _ hm)
      have hr2 : r - 1 ∉ l := fun hm => hr (List.mem_append_right _ (List.mem_map.mpr ⟨r - 1, hm, Int.sub_add_cancel r 1⟩))
      dsimp only
      rw [hl (r - 1) hr2, hl r hr1]
      dsimp only [tenDC_T]
      rw [abHom_map_zero, abHom_map_zero, abHom_map_zero, abHom_map_zero,
        colSign_zero, intSignAction_zero, ab_neg_zero, AbGroup.zero_add]⟩
  map_add g₁ g₂ := Subtype.ext (funext fun r => by
    dsimp only [directSumAb, tenDC_T]
    rw [(tensorAbMap _ _).map_add, (castTensorStalk _ _ _).map_add, colSign_add,
      (tensorAbMap _ _).map_add, (castTensorStalk _ _ _).map_add, intSignAction_add, ab_neg_add_dist]
    let G := tenDC_T d A K x (p + 1) r q
    have h4 : ∀ a b c e : G.Carrier, G.add (G.add a b) (G.add c e) = G.add (G.add a c) (G.add b e) := by
      intro a b c e
      rw [G.add_assoc a b, ← G.add_assoc b c e, G.add_comm b c, G.add_assoc c b e, ← G.add_assoc a c]
    exact h4 _ _ _ _)

private def tenDC_dv {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (p : Int) (q : Fin (d + 1)) :
    AbHom (directSumAb Int fun r => tenDC_T d A K x p r q.castSucc)
      (directSumAb Int fun r => tenDC_T d A K x p r q.succ) where
  toFun g := ⟨fun r =>
    let raw := (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
      (stalkMap (augColDiff d q (K.obj (p + 1 - r))) x)).toFun (g.1 r)
    if q.val = 0 then raw else intSignAction (tenDC_T d A K x p r q.succ) r raw,
    by
      rcases g.2 with ⟨l, hl⟩
      refine ⟨l, fun r hr => ?_⟩
      dsimp only
      rw [hl r hr]
      dsimp only [tenDC_T]
      rw [abHom_map_zero]
      by_cases hq : q.val = 0
      · simp only [if_pos hq]
      · simp only [if_neg hq]; exact intSignAction_zero _ r⟩
  map_add g₁ g₂ := Subtype.ext (funext fun r => by
    dsimp only [directSumAb, tenDC_T]
    rw [(tensorAbMap _ _).map_add]
    by_cases hq : q.val = 0
    · simp only [if_pos hq]
    · simp only [if_neg hq, intSignAction_add])

private theorem tensorAbMap_zero_left {A B C D : AbGroup} (g : AbHom C D)
    (z : (tensorAb A C).Carrier) :
    (tensorAbMap (abZero A B) g).toFun z = (tensorAb B D).zero := by
  induction z using Quot.ind with
  | _ l =>
    induction l with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨s, a0, b0⟩
      let u1 : (tensorAb A C).Carrier := Quot.mk (TensorRel A C) [(s, a0, b0)]
      let u2 : (tensorAb A C).Carrier := Quot.mk (TensorRel A C) xs
      have hcons : (Quot.mk (TensorRel A C) ((s, a0, b0) :: xs) : (tensorAb A C).Carrier) =
          (tensorAb A C).add u1 u2 := rfl
      rw [hcons, (tensorAbMap _ _).map_add, ih, ab_add_zero]
      let w : (tensorAb B D).Carrier := Quot.mk (TensorRel B D) [(s, B.zero, g.toFun b0)]
      have h1 : (tensorAb B D).add w w = w := by
        have hadd : (Quot.mk (TensorRel B D) [(s, B.add B.zero B.zero, g.toFun b0)] : (tensorAb B D).Carrier) =
            (tensorAb B D).add w w := Quot.sound (TensorRel.add_left s B.zero B.zero (g.toFun b0))
        rw [B.zero_add] at hadd; exact hadd.symm
      have h2 := congrArg (fun t => (tensorAb B D).add t ((tensorAb B D).neg w)) h1
      rw [(tensorAb B D).add_assoc, (tensorAb B D).add_neg, ab_add_zero] at h2
      exact h2

private theorem tenDC_dh_comp {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (p : Int) (q : Fin (d + 2)) :
    abComp (tenDC_dh d A K x (p + 1) q) (tenDC_dh d A K x p q) = abZero _ _ := by
  apply abHom_ext; intro g; apply Subtype.ext; funext r
  dsimp only [abComp, abZero, tenDC_dh]
  let G := tenDC_T d A K x (p + 1 + 1) r q
  dsimp only [tenDC_T]
  rw [AbHom.map_add, AbHom.map_add, colSign_add,
    AbHom.map_add, AbHom.map_add, intSignAction_add, ab_neg_add_dist]
  have hT1 : colSign G q ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
      (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
      ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun
        (colSign (tenDC_T d A K x (p + 1) (r - 1) q) q
          ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel (r - 1) 1))
            (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
            ((tensorAbMap (stalkMap (A.d (r - 1 - 1)) x) (abId _)).toFun (g.1 (r - 1 - 1))))))) = G.zero := by
    dsimp only [G, tenDC_T]
    rw [colSign_hom, castTensorStalk_colSign]
    have hgen : ∀ (a b c : Int) (h1 : a + 1 = b) (h2 : b + 1 = c)
        (k₁ k₂ k₃ : Int) (ek1 : k₁ = k₂) (ek2 : k₂ = k₃)
        (u : (tensorAb (stalkAb (A.obj a).toPresheaf x) (stalkAb (augColObj d (K.obj k₁) q).toPresheaf x)).Carrier),
        (castTensorStalk x (congrArg A.obj h2) (congrArg (fun k => augColObj d (K.obj k) q) ek2)).toFun
          ((tensorAbMap (stalkMap (A.d b) x) (abId _)).toFun
            ((castTensorStalk x (congrArg A.obj h1) (congrArg (fun k => augColObj d (K.obj k) q) ek1)).toFun
              ((tensorAbMap (stalkMap (A.d a) x) (abId _)).toFun u))) =
        (tensorAb (stalkAb (A.obj c).toPresheaf x) (stalkAb (augColObj d (K.obj k₃) q).toPresheaf x)).zero := by
      intro a b c h1 h2 k₁ k₂ k₃ ek1 ek2 u
      cases h1; cases h2; cases ek1; cases ek2
      dsimp only [castTensorStalk]
      rw [tensorAbMap_comp]
      have hdd : abComp (stalkMap (A.d (a + 1)) x) (stalkMap (A.d a) x) = abZero _ _ :=
        abHom_ext fun v => by dsimp only [abComp, abZero]; rw [stalkMap_comp, A.d_comp a, stalkMap_zero]
      rw [hdd, tensorAbMap_zero_left]
    rw [hgen (r - 1 - 1) (r - 1) r (Int.sub_add_cancel (r - 1) 1) (Int.sub_add_cancel r 1)
      (p + 1 - (r - 1 - 1)) (p + 1 + 1 - (r - 1)) (p + 1 + 1 + 1 - r) (by omega) (by omega) (g.1 (r - 1 - 1)),
      colSign_zero, colSign_zero]
  have hT4 : G.neg (intSignAction G r ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
      ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d (p + 1 + 1 - r))) x)).toFun
        ((tenDC_T d A K x (p + 1) r q).neg (intSignAction (tenDC_T d A K x (p + 1) r q) r
          ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
            ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d (p + 1 - r))) x)).toFun (g.1 r)))))))) = G.zero := by
    dsimp only [G, tenDC_T]
    rw [abHom_map_neg, intSignAction_hom, castTensorStalk_neg, castTensorStalk_intSign,
      intSignAction_neg, ab_neg_neg, intSignAction_invol]
    have hgen : ∀ (k₁ k₂ k₃ : Int) (e1 : k₁ + 1 = k₂) (e2 : k₂ + 1 = k₃)
        (u : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj k₁) q).toPresheaf x)).Carrier),
        (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) e2)).toFun
          ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d k₂)) x)).toFun
            ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) e1)).toFun
              ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d k₁)) x)).toFun u))) =
        (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj k₃) q).toPresheaf x)).zero := by
      intro k₁ k₂ k₃ e1 e2 u; cases e1; cases e2
      dsimp only [castTensorStalk]
      rw [tensorAbMap_comp]
      have hdd : abComp (stalkMap (augColMap d q (K.d (k₁ + 1))) x) (stalkMap (augColMap d q (K.d k₁)) x) = abZero _ _ :=
        abHom_ext fun v => by
          dsimp only [abComp, abZero]
          rw [stalkMap_comp, augColMap_comp, K.d_comp k₁, augColMap_zero, stalkMap_zero]
      rw [hdd, tensorAbMap_zero_right]
    exact hgen (p + 1 - r) (p + 1 + 1 - r) (p + 1 + 1 + 1 - r) (by omega) (by omega) (g.1 r)
  have hT23 : G.add
      (colSign G q ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
        (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
        ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun
          ((tenDC_T d A K x (p + 1) (r - 1) q).neg (intSignAction (tenDC_T d A K x (p + 1) (r - 1) q) (r - 1)
            ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
              ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d (p + 1 - (r - 1)))) x)).toFun (g.1 (r - 1)))))))))
      (G.neg (intSignAction G r ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
        ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d (p + 1 + 1 - r))) x)).toFun
          (colSign (tenDC_T d A K x (p + 1) r q) q ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
            (congrArg (fun k => augColObj d (K.obj k) q) (by omega))).toFun
            ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun (g.1 (r - 1))))))))) = G.zero := by
    dsimp only [G, tenDC_T]
    rw [abHom_map_neg, intSignAction_hom, castTensorStalk_neg, castTensorStalk_intSign,
      colSign_neg, colSign_hom, colSign_hom]
    have hcomm : ∀ (a b : Int) (hab : a + 1 = b) (k₁ k₂ k₃ k₄ : Int)
        (e1 : k₁ + 1 = k₂) (e2 : k₂ = k₄) (e3 : k₁ = k₃) (e4 : k₃ + 1 = k₄)
        (u : (tensorAb (stalkAb (A.obj a).toPresheaf x) (stalkAb (augColObj d (K.obj k₁) q).toPresheaf x)).Carrier),
        (castTensorStalk x (congrArg A.obj hab) (congrArg (fun k => augColObj d (K.obj k) q) e2)).toFun
          ((tensorAbMap (stalkMap (A.d a) x) (abId _)).toFun
            ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) e1)).toFun
              ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d k₁)) x)).toFun u))) =
        (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q) e4)).toFun
          ((tensorAbMap (abId _) (stalkMap (augColMap d q (K.d k₃)) x)).toFun
            ((castTensorStalk x (congrArg A.obj hab) (congrArg (fun k => augColObj d (K.obj k) q) e3)).toFun
              ((tensorAbMap (stalkMap (A.d a) x) (abId _)).toFun u))) := by
      intro a b hab k₁ k₂ k₃ k₄ e1 e2 e3 e4 u
      cases hab; cases e1; cases e3; cases e4
      dsimp only [castTensorStalk]
      rw [tensorAbMap_comp, tensorAbMap_comp]; rfl
    rw [hcomm (r - 1) r (Int.sub_add_cancel r 1)
      (p + 1 - (r - 1)) (p + 1 + 1 - (r - 1)) (p + 1 + 1 - r) (p + 1 + 1 + 1 - r)
      (by omega) (by omega) (by omega) (by omega) (g.1 (r - 1))]
    rw [intSignAction_sub_one, colSign_neg, ab_neg_neg]
    have hswap : ∀ v : G.Carrier, intSignAction G r (colSign G q v) = colSign G q (intSignAction G r v) := fun v => by
      dsimp only [intSignAction]
      by_cases h : r % 2 = 0
      · simp only [if_pos h]
      · simp only [if_neg h, colSign_neg]
    exact (congrArg (fun t => G.add t _) (hswap _).symm).trans (G.add_neg _)
  dsimp only [G, tenDC_T] at hT1 hT4 hT23
  change (tensorAb _ _).add ((tensorAb _ _).add _ _) ((tensorAb _ _).add _ _) = (tensorAb _ _).zero
  rw [hT1, AbGroup.zero_add, hT4, ab_add_zero]
  exact hT23

private theorem tenDC_dv_comp {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (p : Int) (k : Nat) (hk : k + 1 < d + 1) :
    abComp (tenDC_dv d A K x p ⟨k + 1, hk⟩) (tenDC_dv d A K x p ⟨k, Nat.lt_of_succ_lt hk⟩) = abZero _ _ := by
  apply abHom_ext; intro g; apply Subtype.ext; funext r
  dsimp only [abComp, abZero, tenDC_dv]
  have hk1 : k + 1 ≠ 0 := by omega
  change (if k + 1 = 0 then _ else intSignAction _ r _) = _
  rw [if_neg hk1]
  have hkill : (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
      (stalkMap (augColDiff d ⟨k + 1, hk⟩ (K.obj (p + 1 - r))) x)).toFun
      ((tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
        (stalkMap (augColDiff d ⟨k, Nat.lt_of_succ_lt hk⟩ (K.obj (p + 1 - r))) x)).toFun (g.1 r)) =
      (tenDC_T d A K x p r (⟨k + 1, hk⟩ : Fin (d + 1)).succ).zero := by
    have hcomp := tensorAbMap_comp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _)
      (stalkMap (augColDiff d ⟨k + 1, hk⟩ (K.obj (p + 1 - r))) x)
      (stalkMap (augColDiff d ⟨k, Nat.lt_of_succ_lt hk⟩ (K.obj (p + 1 - r))) x) (g.1 r)
    have hdd : abComp (stalkMap (augColDiff d ⟨k + 1, hk⟩ (K.obj (p + 1 - r))) x)
        (stalkMap (augColDiff d ⟨k, Nat.lt_of_succ_lt hk⟩ (K.obj (p + 1 - r))) x) = abZero _ _ :=
      abHom_ext fun v => by dsimp only [abComp, abZero]; rw [stalkMap_comp, augColDiff_comp, stalkMap_zero]; rfl
    rw [hdd] at hcomp
    exact hcomp.trans (tensorAbMap_zero_right _ _)
  dsimp only [tenDC_T] at hkill ⊢
  by_cases hk0 : k = 0
  · rw [if_pos hk0, hkill, intSignAction_zero]; rfl
  · rw [if_neg hk0]
    have hhom := intSignAction_hom (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
      (stalkMap (augColDiff d ⟨k + 1, hk⟩ (K.obj (p + 1 - r))) x)) r
      ((tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
        (stalkMap (augColDiff d ⟨k, Nat.lt_of_succ_lt hk⟩ (K.obj (p + 1 - r))) x)).toFun (g.1 r))
    exact (congrArg (intSignAction _ r) (hhom.trans (congrArg (intSignAction _ r) hkill))).trans
      (by rw [intSignAction_zero, intSignAction_zero]; rfl)

private theorem tenDC_comm {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (p : Int) (q : Fin (d + 1)) :
    abComp (tenDC_dh d A K x p q.succ) (tenDC_dv d A K x p q) =
    abComp (tenDC_dv d A K x (p + 1) q) (tenDC_dh d A K x p q.castSucc) := by
  apply abHom_ext; intro g; apply Subtype.ext; funext r
  dsimp only [abComp, tenDC_dh, tenDC_dv]
  let G := tenDC_T d A K x (p + 1) r q.succ
  have hA_comm : ∀ (u : (tenDC_T d A K x p (r - 1) q.castSucc).Carrier),
      (castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
        (congrArg (fun k => augColObj d (K.obj k) q.succ) (by omega))).toFun
        ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun
          ((tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj (p + 1 - (r - 1)))) x)).toFun u)) =
      (tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj (p + 1 + 1 - r))) x)).toFun
        ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
          (congrArg (fun k => augColObj d (K.obj k) q.castSucc) (by omega))).toFun
          ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun u)) := by
    intro u
    have hgen : ∀ (a b : Int) (hab : a + 1 = b) (k₁ k₂ : Int) (ek : k₁ = k₂)
        (v : (tensorAb (stalkAb (A.obj a).toPresheaf x) (stalkAb (augColObj d (K.obj k₁) q.castSucc).toPresheaf x)).Carrier),
        (castTensorStalk x (congrArg A.obj hab) (congrArg (fun k => augColObj d (K.obj k) q.succ) ek)).toFun
          ((tensorAbMap (stalkMap (A.d a) x) (abId _)).toFun
            ((tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj k₁)) x)).toFun v)) =
        (tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj k₂)) x)).toFun
          ((castTensorStalk x (congrArg A.obj hab) (congrArg (fun k => augColObj d (K.obj k) q.castSucc) ek)).toFun
            ((tensorAbMap (stalkMap (A.d a) x) (abId _)).toFun v)) := by
      intro a b hab k₁ k₂ ek v; cases hab; cases ek
      dsimp only [castTensorStalk]
      rw [tensorAbMap_comp, tensorAbMap_comp]; rfl
    exact hgen (r - 1) r (Int.sub_add_cancel r 1) (p + 1 - (r - 1)) (p + 1 + 1 - r) (by omega) u
  have hK_comm : ∀ (u : (tenDC_T d A K x p r q.castSucc).Carrier),
      (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q.succ) (by omega))).toFun
        ((tensorAbMap (abId _) (stalkMap (augColMap d q.succ (K.d (p + 1 - r))) x)).toFun
          ((tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj (p + 1 - r))) x)).toFun u)) =
      (tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj (p + 1 + 1 - r))) x)).toFun
        ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q.castSucc) (by omega))).toFun
          ((tensorAbMap (abId _) (stalkMap (augColMap d q.castSucc (K.d (p + 1 - r))) x)).toFun u)) := by
    intro u
    have hgen : ∀ (k₁ k₂ : Int) (ek : k₁ + 1 = k₂)
        (v : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj k₁) q.castSucc).toPresheaf x)).Carrier),
        (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q.succ) ek)).toFun
          ((tensorAbMap (abId _) (stalkMap (augColMap d q.succ (K.d k₁)) x)).toFun
            ((tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj k₁)) x)).toFun v)) =
        (tensorAbMap (abId _) (stalkMap (augColDiff d q (K.obj k₂)) x)).toFun
          ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) q.castSucc) ek)).toFun
            ((tensorAbMap (abId _) (stalkMap (augColMap d q.castSucc (K.d k₁)) x)).toFun v)) := by
      intro k₁ k₂ ek v; cases ek
      dsimp only [castTensorStalk]
      rw [tensorAbMap_comp, tensorAbMap_comp]
      have hnat : abComp (stalkMap (augColMap d q.succ (K.d k₁)) x) (stalkMap (augColDiff d q (K.obj k₁)) x) =
          abComp (stalkMap (augColDiff d q (K.obj (k₁ + 1))) x) (stalkMap (augColMap d q.castSucc (K.d k₁)) x) :=
        abHom_ext fun w => by dsimp only [abComp]; rw [stalkMap_comp, stalkMap_comp, augColDiff_nat]
      rw [hnat]
    exact hgen (p + 1 - r) (p + 1 + 1 - r) (by omega) u
  dsimp only [tenDC_T]
  by_cases hq0 : q.val = 0
  · rw [if_pos hq0, if_pos hq0, if_pos hq0, AbHom.map_add]
    have hcs : ∀ v : G.Carrier, colSign G q.succ v = colSign G q.castSucc v := fun v => by
      dsimp only [colSign, natSign]
      simp only [Fin.val_succ, Fin.val_castSucc, hq0]; rfl
    rw [hA_comm, hK_comm, abHom_map_neg, intSignAction_hom, colSign_hom]
    congr 1; exact hcs _
  · rw [if_neg hq0, if_neg hq0, if_neg hq0, AbHom.map_add, intSignAction_add]
    congr 1
    · rw [intSignAction_hom, castTensorStalk_intSign, hA_comm, intSignAction_sub_one, colSign_neg,
        colSign_step_neg _ q hq0, ab_neg_neg, colSign_hom]
      dsimp only [intSignAction]
      by_cases h : r % 2 = 0
      · simp only [if_pos h]
      · simp only [if_neg h, colSign_neg]
    · rw [intSignAction_hom, castTensorStalk_intSign, hK_comm, intSignAction_invol,
        abHom_map_neg, intSignAction_hom, intSignAction_neg, intSignAction_invol]

private def tenDoubleComplex {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt) :
    FinDoubleComplex (d + 1) where
  obj p q := directSumAb Int fun r => tenDC_T d A K x p r q
  dh p q := tenDC_dh d A K x p q
  dv p q := tenDC_dv d A K x p q
  dh_comp p q := tenDC_dh_comp d A K x p q
  dv_comp p k hk := tenDC_dv_comp d A K x p k hk
  comm p q := (tenDC_comm d A K x p q).symm

private theorem tenDoubleComplex_acyclic {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt) :
    AbComplexAcyclic (totComplex (tenDoubleComplex d A K x)) :=
  totComplex_acyclic_of_exact_cols (tenDoubleComplex d A K x)
    (fun p g hg => Subtype.ext (funext fun r => by
      have h0 := congrFun (congrArg Subtype.val (hg (Nat.zero_lt_succ d))) r
      dsimp only [tenDoubleComplex, tenDC_dv, tenDC_T] at h0
      rw [if_pos rfl] at h0
      exact tensor_godement_col_inj (stalkAb (A.obj r).toPresheaf x) d (K.obj (p + 1 - r)) x (g.1 r) h0))
    (fun p q g hg => by
      have hex : ∀ r : Int, ∃ a : (tenDC_T d A K x p r q.castSucc).Carrier,
          (if q.val = 0 then
            (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
              (stalkMap (augColDiff d q (K.obj (p + 1 - r))) x)).toFun a
          else
            intSignAction (tenDC_T d A K x p r q.succ) r
              ((tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
                (stalkMap (augColDiff d q (K.obj (p + 1 - r))) x)).toFun a)) = g.1 r := fun r => by
        have hy : ∀ (hq' : q.val + 1 < d + 1),
            (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
              (stalkMap (augColDiff d ⟨q.val + 1, hq'⟩ (K.obj (p + 1 - r))) x)).toFun
              ((show augColObj d (K.obj (p + 1 - r)) q.succ =
                  augColObj d (K.obj (p + 1 - r)) (⟨q.val + 1, hq'⟩ : Fin (d + 1)).castSucc from rfl) ▸ g.1 r) =
            (tenDC_T d A K x p r ⟨q.val + 2, Nat.succ_lt_succ hq'⟩).zero := fun hq' => by
          have h1 := congrFun (congrArg Subtype.val (hg hq')) r
          dsimp only [tenDoubleComplex, tenDC_dv, castObj, tenDC_T] at h1
          have hne0 : q.val + 1 ≠ 0 := by omega
          rw [if_neg hne0] at h1
          have h2 := congrArg (intSignAction (tenDC_T d A K x p r (⟨q.val + 1, hq'⟩ : Fin (d + 1)).succ) r) h1
          dsimp only [tenDC_T, directSumAb] at h2
          rw [intSignAction_invol] at h2
          exact h2.trans (intSignAction_zero _ r)
        by_cases hq0 : q.val = 0
        · rcases tensor_godement_col_exact (stalkAb (A.obj r).toPresheaf x) d (K.obj (p + 1 - r)) x q (g.1 r) hy with ⟨a, ha⟩
          exact ⟨a, by dsimp only [tenDC_T]; rw [if_pos hq0]; exact ha⟩
        · have hy' : ∀ (hq' : q.val + 1 < d + 1),
              (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
                (stalkMap (augColDiff d ⟨q.val + 1, hq'⟩ (K.obj (p + 1 - r))) x)).toFun
                ((show augColObj d (K.obj (p + 1 - r)) q.succ =
                    augColObj d (K.obj (p + 1 - r)) (⟨q.val + 1, hq'⟩ : Fin (d + 1)).castSucc from rfl) ▸
                  intSignAction (tenDC_T d A K x p r q.succ) r (g.1 r)) =
              (tenDC_T d A K x p r ⟨q.val + 2, Nat.succ_lt_succ hq'⟩).zero := fun hq' => by
            have hhom := intSignAction_hom (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
              (stalkMap (augColDiff d ⟨q.val + 1, hq'⟩ (K.obj (p + 1 - r))) x)) r (g.1 r)
            exact hhom.trans ((congrArg (intSignAction _ r) (hy hq')).trans (intSignAction_zero _ r))
          rcases tensor_godement_col_exact (stalkAb (A.obj r).toPresheaf x) d (K.obj (p + 1 - r)) x q
            (intSignAction (tenDC_T d A K x p r q.succ) r (g.1 r)) hy' with ⟨a, ha⟩
          exact ⟨a, by dsimp only [tenDC_T]; rw [if_neg hq0, ha]; dsimp only [tenDC_T]; exact intSignAction_invol _ r (g.1 r)⟩
      rcases g.2 with ⟨l, hl⟩
      refine ⟨⟨fun r => if r ∈ l then Classical.choose (hex r) else (tenDC_T d A K x p r q.castSucc).zero,
        ⟨l, fun r hr => by dsimp only; rw [if_neg hr]⟩⟩, Subtype.ext (funext fun r => ?_)⟩
      dsimp only [tenDoubleComplex, tenDC_dv]
      by_cases hr : r ∈ l
      · simp only [if_pos hr]; exact Classical.choose_spec (hex r)
      · simp only [if_neg hr]
        rw [hl r hr]
        dsimp only [tenDC_T]
        rw [abHom_map_zero]
        by_cases hq0 : q.val = 0
        · simp only [if_pos hq0]
        · simp only [if_neg hq0]; exact intSignAction_zero _ r)

private theorem tenDC_h0eq {X : TopSpace} (d : Nat) (K : SheafComplex X) (n r : Int) :
    augColObj d (K.obj (n - ((0 : Nat) : Int) + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (n + 1 - r) := by
  dsimp only [augColObj]; rw [dif_pos rfl]; exact congrArg K.obj (by omega)

private theorem tenDC_hreq {X : TopSpace} (d : Nat) (K : SheafComplex X) (n r : Int) (j : Fin (d + 1)) :
    augColObj d (K.obj (n - (j.succ.val : Int) + 1 - r)) j.succ = godTerm d j (K.obj (n - r - (j.val : Int))) := by
  dsimp only [augColObj]
  rw [dif_neg (by simp only [Fin.val_succ]; omega)]
  have heq1 : (⟨j.succ.val - 1, by omega⟩ : Fin (d + 1)) = j := Fin.ext (by simp only [Fin.val_succ]; omega)
  have heq2 : n - (j.succ.val : Int) + 1 - r = n - r - (j.val : Int) := by simp only [Fin.val_succ]; omega
  rw [heq1, heq2]

private def tenIso0 {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt) (n : Int) :
    AbIso ((tenDoubleComplex d A K x).obj (n - ((0 : Nat) : Int)) ⟨0, Nat.zero_lt_succ (d + 1)⟩)
      ((stalkComplex (complexTensor A K) x).obj (n + 1)) :=
  let dsIso := stalkDirectSumIso Int (fun r => sheafTensor (A.obj r) (K.obj (n + 1 - r))) x
  let toH : AbHom ((tenDoubleComplex d A K x).obj (n - ((0 : Nat) : Int)) ⟨0, Nat.zero_lt_succ (d + 1)⟩)
      (directSumAb Int fun r => stalkAb (sheafTensor (A.obj r) (K.obj (n + 1 - r))).toPresheaf x) := {
    toFun g := ⟨fun r => (stalkTensorIso (A.obj r) (K.obj (n + 1 - r)) x).invHom.toFun
      ((castTensorStalk x rfl (tenDC_h0eq d K n r)).toFun (g.1 r)),
      ⟨Classical.choose g.2, fun r hr => by
        dsimp only [tenDoubleComplex, tenDC_T]
        rw [Classical.choose_spec g.2 r hr]
        dsimp only [tenDoubleComplex, tenDC_T]
        rw [abHom_map_zero, abHom_map_zero]⟩⟩
    map_add g₁ g₂ := Subtype.ext (funext fun r => by
      dsimp only [directSumAb, tenDoubleComplex, tenDC_T]
      rw [(castTensorStalk x rfl (tenDC_h0eq d K n r)).map_add, (stalkTensorIso _ _ x).invHom.map_add])
  }
  let invH : AbHom (directSumAb Int fun r => stalkAb (sheafTensor (A.obj r) (K.obj (n + 1 - r))).toPresheaf x)
      ((tenDoubleComplex d A K x).obj (n - ((0 : Nat) : Int)) ⟨0, Nat.zero_lt_succ (d + 1)⟩) := {
    toFun g := ⟨fun r => (castTensorStalk x rfl (tenDC_h0eq d K n r).symm).toFun
      ((stalkTensorIso (A.obj r) (K.obj (n + 1 - r)) x).toHom.toFun (g.1 r)),
      ⟨Classical.choose g.2, fun r hr => by
        dsimp only [tenDoubleComplex, tenDC_T]
        rw [Classical.choose_spec g.2 r hr]
        dsimp only
        rw [abHom_map_zero, abHom_map_zero]⟩⟩
    map_add g₁ g₂ := Subtype.ext (funext fun r => by
      dsimp only [directSumAb, tenDoubleComplex, tenDC_T]
      rw [(stalkTensorIso _ _ x).toHom.map_add, (castTensorStalk x rfl (tenDC_h0eq d K n r).symm).map_add])
  }
  {
    toHom := abComp dsIso.invHom toH
    invHom := abComp invH dsIso.toHom
    left_inv g := Subtype.ext (funext fun r => by
      dsimp only [abComp, toH, invH]
      have hr1 := congrFun (congrArg Subtype.val (dsIso.right_inv (toH.toFun g))) r
      dsimp only [toH] at hr1
      rw [hr1, (stalkTensorIso _ _ x).right_inv]
      exact castTensorStalk_symm_left x (tenDC_h0eq d K n r) (g.1 r))
    right_inv a := by
      dsimp only [abComp]
      have h1 : toH.toFun (invH.toFun (dsIso.toHom.toFun a)) = dsIso.toHom.toFun a :=
        Subtype.ext (funext fun r => by
          dsimp only [toH, invH]
          rw [castTensorStalk_symm_right, (stalkTensorIso _ _ x).left_inv])
      rw [h1]; exact dsIso.left_inv a
  }

private def tenIsoR {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt) (n : Int) :
    AbIso (finProdAb (d + 1) fun j => (tenDoubleComplex d A K x).obj (n - (j.succ.val : Int)) j.succ)
      ((stalkComplex (complexTensor A (godementRes d K)) x).obj n) :=
  let dsIso := stalkDirectSumIso Int (fun r => sheafTensor (A.obj r) ((godementRes d K).obj (n - r))) x
  let fpIso := directSumFinProdIso Int (d + 1)
    (fun r j => tensorAb (stalkAb (A.obj r).toPresheaf x)
      (stalkAb (godTerm d j (K.obj (n - r - (j.val : Int)))).toPresheaf x))
  let termIso : ∀ r : Int,
      AbIso (stalkAb (sheafTensor (A.obj r) ((godementRes d K).obj (n - r))).toPresheaf x)
        (finProdAb (d + 1) fun j => tensorAb (stalkAb (A.obj r).toPresheaf x)
          (stalkAb (godTerm d j (K.obj (n - r - (j.val : Int)))).toPresheaf x)) := fun r =>
    let i1 := stalkTensorIso (A.obj r) ((godementRes d K).obj (n - r)) x
    let i2 := sheafFinProdStalkIso (d + 1) (fun j => godTerm d j (K.obj (n - r - (j.val : Int)))) x
    let i3 := tensorFinProdIso (stalkAb (A.obj r).toPresheaf x) (d + 1)
      (fun j => stalkAb (godTerm d j (K.obj (n - r - (j.val : Int)))).toPresheaf x)
    {
      toHom := abComp i3.toHom (abComp (tensorAbMap (abId _) i2.toHom) i1.toHom)
      invHom := abComp i1.invHom (abComp (tensorAbMap (abId _) i2.invHom) i3.invHom)
      left_inv a := by
        dsimp only [abComp]
        rw [i3.left_inv]
        have hcomp := tensorAbMap_comp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _) i2.invHom i2.toHom (i1.toHom.toFun a)
        have h1 : abComp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _) = abId _ := abHom_ext fun _ => rfl
        have h2 : abComp i2.invHom i2.toHom = abId _ := abHom_ext fun v => i2.left_inv v
        rw [h1, h2] at hcomp
        exact (congrArg i1.invHom.toFun (hcomp.trans (tensorAbMap_id (i1.toHom.toFun a)))).trans (i1.left_inv a)
      right_inv b := by
        dsimp only [abComp]
        rw [i1.right_inv]
        have hcomp := tensorAbMap_comp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _) i2.toHom i2.invHom (i3.invHom.toFun b)
        have h1 : abComp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _) = abId _ := abHom_ext fun _ => rfl
        have h2 : abComp i2.toHom i2.invHom = abId _ := abHom_ext fun v => i2.right_inv v
        rw [h1, h2, tensorAbMap_id] at hcomp
        exact (congrArg i3.toHom.toFun hcomp).trans (i3.right_inv b)
    }
  let castFp : AbIso (finProdAb (d + 1) fun j => (tenDoubleComplex d A K x).obj (n - (j.succ.val : Int)) j.succ)
      (finProdAb (d + 1) fun j => directSumAb Int fun r =>
        tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (godTerm d j (K.obj (n - r - (j.val : Int)))).toPresheaf x)) := {
    toHom := {
      toFun f j := ⟨fun r => (castTensorStalk x rfl (tenDC_hreq d K n r j)).toFun ((f j).1 r),
        ⟨Classical.choose (f j).2, fun r hr => by
          dsimp only [tenDoubleComplex, tenDC_T]
          rw [Classical.choose_spec (f j).2 r hr]
          dsimp only [tenDoubleComplex, tenDC_T]
          exact abHom_map_zero _⟩⟩
      map_add _ _ := funext fun j => Subtype.ext (funext fun r => (castTensorStalk x rfl (tenDC_hreq d K n r j)).map_add _ _)
    }
    invHom := {
      toFun f j := ⟨fun r => (castTensorStalk x rfl (tenDC_hreq d K n r j).symm).toFun ((f j).1 r),
        ⟨Classical.choose (f j).2, fun r hr => by
          dsimp only [tenDoubleComplex, tenDC_T]
          rw [Classical.choose_spec (f j).2 r hr]
          dsimp only
          exact abHom_map_zero _⟩⟩
      map_add _ _ := funext fun j => Subtype.ext (funext fun r => (castTensorStalk x rfl (tenDC_hreq d K n r j).symm).map_add _ _)
    }
    left_inv f := funext fun j => Subtype.ext (funext fun r => castTensorStalk_symm_left x (tenDC_hreq d K n r j) ((f j).1 r))
    right_inv f := funext fun j => Subtype.ext (funext fun r => castTensorStalk_symm_right x (tenDC_hreq d K n r j) ((f j).1 r))
  }
  let toMid : AbHom (directSumAb Int fun r => finProdAb (d + 1) fun j =>
        tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (godTerm d j (K.obj (n - r - (j.val : Int)))).toPresheaf x))
      (directSumAb Int fun r => stalkAb (sheafTensor (A.obj r) ((godementRes d K).obj (n - r))).toPresheaf x) := {
    toFun g := ⟨fun r => (termIso r).invHom.toFun (g.1 r),
      ⟨Classical.choose g.2, fun r hr => by dsimp only; rw [Classical.choose_spec g.2 r hr, abHom_map_zero]⟩⟩
    map_add _ _ := Subtype.ext (funext fun r => (termIso r).invHom.map_add _ _)
  }
  let invMid : AbHom (directSumAb Int fun r => stalkAb (sheafTensor (A.obj r) ((godementRes d K).obj (n - r))).toPresheaf x)
      (directSumAb Int fun r => finProdAb (d + 1) fun j =>
        tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (godTerm d j (K.obj (n - r - (j.val : Int)))).toPresheaf x)) := {
    toFun g := ⟨fun r => (termIso r).toHom.toFun (g.1 r),
      ⟨Classical.choose g.2, fun r hr => by dsimp only; rw [Classical.choose_spec g.2 r hr, abHom_map_zero]⟩⟩
    map_add _ _ := Subtype.ext (funext fun r => (termIso r).toHom.map_add _ _)
  }
  {
    toHom := abComp dsIso.invHom (abComp toMid (abComp fpIso.invHom castFp.toHom))
    invHom := abComp castFp.invHom (abComp fpIso.toHom (abComp invMid dsIso.toHom))
    left_inv f := by
      dsimp only [abComp]
      rw [dsIso.right_inv]
      have hmid : invMid.toFun (toMid.toFun (fpIso.invHom.toFun (castFp.toHom.toFun f))) =
          fpIso.invHom.toFun (castFp.toHom.toFun f) :=
        Subtype.ext (funext fun r => (termIso r).right_inv _)
      rw [hmid, fpIso.right_inv, castFp.left_inv]
    right_inv a := by
      dsimp only [abComp]
      rw [castFp.right_inv, fpIso.left_inv]
      have hmid : toMid.toFun (invMid.toFun (dsIso.toHom.toFun a)) = dsIso.toHom.toFun a :=
        Subtype.ext (funext fun r => (termIso r).left_inv _)
      rw [hmid]; exact dsIso.left_inv a
  }

private theorem stalk_complexTensor_d {X : TopSpace} (A B : SheafComplex X) (x : X.Pt) (m : Int)
    (a : (stalkAb ((complexTensor A B).obj m).toPresheaf x).Carrier) (r : Int) :
    (stalkTensorIso (A.obj r) (B.obj (m + 1 - r)) x).toHom.toFun
      (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (B.obj (m + 1 - r'))) x).toHom.toFun
        ((stalkMap ((complexTensor A B).d m) x).toFun a)).1 r) =
    (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (B.obj (m + 1 - r)).toPresheaf x)).add
      ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) (congrArg B.obj (by omega))).toFun
        ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun
          ((stalkTensorIso (A.obj (r - 1)) (B.obj (m - (r - 1))) x).toHom.toFun
            (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (B.obj (m - r'))) x).toHom.toFun a).1 (r - 1)))))
      (intSignAction _ r
        ((castTensorStalk x rfl (congrArg B.obj (by omega))).toFun
          ((tensorAbMap (abId _) (stalkMap (B.d (m - r)) x)).toFun
            ((stalkTensorIso (A.obj r) (B.obj (m - r)) x).toHom.toFun
              (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (B.obj (m - r'))) x).toHom.toFun a).1 r))))) := by
  have hnat_ds := sheafifyStalkIso_nat (complexTensorPreD A B m) x a
  have hpre_eq : ((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (B.obj (m + 1 - r'))) x).toHom.toFun
      ((stalkMap ((complexTensor A B).d m) x).toFun a)).1 r =
      ((directSumPresheafStalkIso Int (fun r' => sheafTensor (A.obj r') (B.obj (m + 1 - r'))) x).toHom.toFun
        ((stalkMap (complexTensorPreD A B m) x).toFun
          ((sheafifyStalkIso (directSumPresheaf Int fun r' => sheafTensor (A.obj r') (B.obj (m - r'))) x).toHom.toFun a))).1 r := by
    change ((directSumPresheafStalkIso Int _ x).toHom.toFun
      ((sheafifyStalkIso _ x).toHom.toFun ((stalkMap (sheafifyMap (complexTensorPreD A B m)) x).toFun a))).1 r = _
    rw [hnat_ds]
  rw [hpre_eq]
  dsimp only [stalkDirectSumIso, abComp]
  generalize (sheafifyStalkIso (directSumPresheaf Int fun r' => sheafTensor (A.obj r') (B.obj (m - r'))) x).toHom.toFun a = b
  induction b using Quot.ind with
  | _ pb =>
    dsimp only [directSumPresheafStalkIso, directSumPresheafStalkToHom, complexTensorPreD]
    have hgerm_add := (germ (sheafTensor (A.obj r) (B.obj (m + 1 - r))).toPresheaf x pb.hx).map_add
      (castTensorLeft A.obj (B.obj (m + 1 - r)) pb.U (Int.sub_add_cancel r 1)
        (((sheafTensorMap (A.d (r - 1)) (sheafId (B.obj (m + 1 - r)))).app pb.U).toFun
          ((show m - (r - 1) = m + 1 - r by omega) ▸ pb.s.1 (r - 1))))
      ((intSignHom ((sheafTensor (A.obj r) (B.obj (m + 1 - r))).sec pb.U) r).toFun
        ((show m - r + 1 = m + 1 - r by omega) ▸
          (((sheafTensorMap (sheafId (A.obj r)) (B.d (m - r))).app pb.U).toFun (pb.s.1 r))))
    change (stalkTensorIso (A.obj r) (B.obj (m + 1 - r)) x).toHom.toFun
      ((germ (sheafTensor (A.obj r) (B.obj (m + 1 - r))).toPresheaf x pb.hx).toFun _) = _
    rw [hgerm_add, (stalkTensorIso (A.obj r) (B.obj (m + 1 - r)) x).toHom.map_add]
    congr 1
    · have hgen : ∀ (a₁ a₂ : Int) (ha : a₁ + 1 = a₂) (k₁ k₂ : Int) (hk : k₁ = k₂)
          (s : ((sheafTensor (A.obj a₁) (B.obj k₁)).sec pb.U).Carrier),
          (stalkTensorIso (A.obj a₂) (B.obj k₂) x).toHom.toFun
            ((germ (sheafTensor (A.obj a₂) (B.obj k₂)).toPresheaf x pb.hx).toFun
              (castTensorLeft A.obj (B.obj k₂) pb.U ha
                (((sheafTensorMap (A.d a₁) (sheafId (B.obj k₂))).app pb.U).toFun (hk ▸ s)))) =
          (castTensorStalk x (congrArg A.obj ha) (congrArg B.obj hk)).toFun
            ((tensorAbMap (stalkMap (A.d a₁) x) (abId _)).toFun
              ((stalkTensorIso (A.obj a₁) (B.obj k₁) x).toHom.toFun
                ((germ (sheafTensor (A.obj a₁) (B.obj k₁)).toPresheaf x pb.hx).toFun s))) := by
        intro a₁ a₂ ha k₁ k₂ hk s; cases ha; cases hk
        dsimp only [castTensorStalk, castTensorLeft]
        have hnat := stalkTensorIso_nat (A.d a₁) (sheafId (B.obj k₁)) x
          ((germ (sheafTensor (A.obj a₁) (B.obj k₁)).toPresheaf x pb.hx).toFun s)
        have hid : stalkMap (sheafId (B.obj k₁)) x = abId (stalkAb (B.obj k₁).toPresheaf x) :=
          abHom_ext fun v => stalkMap_id (B.obj k₁) x v
        rw [hid] at hnat
        exact hnat
      exact hgen (r - 1) r (Int.sub_add_cancel r 1) (m - (r - 1)) (m + 1 - r) (by omega) (pb.s.1 (r - 1))
    · dsimp only [intSignHom]
      rw [intSignAction_hom (germ (sheafTensor (A.obj r) (B.obj (m + 1 - r))).toPresheaf x pb.hx),
        intSignAction_hom (stalkTensorIso (A.obj r) (B.obj (m + 1 - r)) x).toHom]
      congr 1
      have hgen : ∀ (k₁ k₂ : Int) (hk : k₁ + 1 = k₂)
          (s : ((sheafTensor (A.obj r) (B.obj k₁)).sec pb.U).Carrier),
          (stalkTensorIso (A.obj r) (B.obj k₂) x).toHom.toFun
            ((germ (sheafTensor (A.obj r) (B.obj k₂)).toPresheaf x pb.hx).toFun
              (hk ▸ (((sheafTensorMap (sheafId (A.obj r)) (B.d k₁)).app pb.U).toFun s))) =
          (castTensorStalk x rfl (congrArg B.obj hk)).toFun
            ((tensorAbMap (abId _) (stalkMap (B.d k₁) x)).toFun
              ((stalkTensorIso (A.obj r) (B.obj k₁) x).toHom.toFun
                ((germ (sheafTensor (A.obj r) (B.obj k₁)).toPresheaf x pb.hx).toFun s))) := by
        intro k₁ k₂ hk s; cases hk
        dsimp only [castTensorStalk]
        have hnat := stalkTensorIso_nat (sheafId (A.obj r)) (B.d k₁) x
          ((germ (sheafTensor (A.obj r) (B.obj k₁)).toPresheaf x pb.hx).toFun s)
        have hid : stalkMap (sheafId (A.obj r)) x = abId (stalkAb (A.obj r).toPresheaf x) :=
          abHom_ext fun v => stalkMap_id (A.obj r) x v
        rw [hid] at hnat
        exact hnat
      exact hgen (m - r) (m + 1 - r) (by omega) (pb.s.1 r)

private theorem stalk_complexTensor_mapRight {X : TopSpace} (A : SheafComplex X)
    {K₁ K₂ : SheafComplex X} (φ : ComplexMor K₁ K₂) (x : X.Pt) (m : Int)
    (a : (stalkAb ((complexTensor A K₁).obj m).toPresheaf x).Carrier) (r : Int) :
    (stalkTensorIso (A.obj r) (K₂.obj (m - r)) x).toHom.toFun
      (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (K₂.obj (m - r'))) x).toHom.toFun
        ((stalkMap ((complexTensorMapRight A φ).f m) x).toFun a)).1 r) =
    (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x)) (stalkMap (φ.f (m - r)) x)).toFun
      ((stalkTensorIso (A.obj r) (K₁.obj (m - r)) x).toHom.toFun
        (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (K₁.obj (m - r'))) x).toHom.toFun a).1 r)) := by
  have hnat_ds := sheafifyStalkIso_nat (complexTensorPreMapRight A φ m) x a
  have hpre_eq : ((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (K₂.obj (m - r'))) x).toHom.toFun
      ((stalkMap ((complexTensorMapRight A φ).f m) x).toFun a)).1 r =
      ((directSumPresheafStalkIso Int (fun r' => sheafTensor (A.obj r') (K₂.obj (m - r'))) x).toHom.toFun
        ((stalkMap (complexTensorPreMapRight A φ m) x).toFun
          ((sheafifyStalkIso (directSumPresheaf Int fun r' => sheafTensor (A.obj r') (K₁.obj (m - r'))) x).toHom.toFun a))).1 r := by
    change ((directSumPresheafStalkIso Int _ x).toHom.toFun
      ((sheafifyStalkIso _ x).toHom.toFun ((stalkMap (sheafifyMap (complexTensorPreMapRight A φ m)) x).toFun a))).1 r = _
    rw [hnat_ds]
  rw [hpre_eq]
  dsimp only [stalkDirectSumIso, abComp]
  generalize (sheafifyStalkIso (directSumPresheaf Int fun r' => sheafTensor (A.obj r') (K₁.obj (m - r'))) x).toHom.toFun a = b
  induction b using Quot.ind with
  | _ pb =>
    dsimp only [directSumPresheafStalkIso, directSumPresheafStalkToHom, complexTensorPreMapRight]
    have hnat := stalkTensorIso_nat (sheafId (A.obj r)) (φ.f (m - r)) x
      ((germ (sheafTensor (A.obj r) (K₁.obj (m - r))).toPresheaf x pb.hx).toFun (pb.s.1 r))
    have hid : stalkMap (sheafId (A.obj r)) x = abId (stalkAb (A.obj r).toPresheaf x) :=
      abHom_ext fun v => stalkMap_id (A.obj r) x v
    rw [hid] at hnat
    exact hnat

private theorem tenIsoR_inv_eval {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (m : Int) (a : (stalkAb ((complexTensor A (godementRes d K)).obj m).toPresheaf x).Carrier)
    (j' : Fin (d + 1)) (r' : Int) :
    (((tenIsoR d A K x m).invHom.toFun a) j').1 r' =
    (castTensorStalk x rfl (tenDC_hreq d K m r' j').symm).toFun
      ((tensorAbMap (abId (stalkAb (A.obj r').toPresheaf x))
          (abComp (finProdProj (d + 1) _ j') (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun
        ((stalkTensorIso (A.obj r') ((godementRes d K).obj (m - r')) x).toHom.toFun
          (((stalkDirectSumIso Int (fun u => sheafTensor (A.obj u) ((godementRes d K).obj (m - u))) x).toHom.toFun a).1 r'))) := by
  dsimp only [tenIsoR, abComp, directSumFinProdIso, tensorFinProdIso]
  rw [tensorAbMap_comp]
  have hid : abComp (abId (stalkAb (A.obj r').toPresheaf x)) (abId _) = abId _ := abHom_ext fun _ => rfl
  rw [hid]; rfl

private theorem tenIso_comm_fst {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (n : Int) (f : ((totComplex (tenDoubleComplex d A K x)).obj n).Carrier) :
    ((stalkComplex (complexTensor A K) x).obj (n + 1 + 1)).neg
      ((stalkMap ((complexTensor A K).d (n + 1)) x).toFun
        ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))) =
    (tenIso0 d A K x (n + 1)).toHom.toFun
      ((((totComplex (tenDoubleComplex d A K x)).d n).toFun f) ⟨0, Nat.zero_lt_succ (d + 1)⟩) := by
  suffices h : (tenIso0 d A K x (n + 1)).invHom.toFun
      (((stalkComplex (complexTensor A K) x).obj (n + 1 + 1)).neg
        ((stalkMap ((complexTensor A K).d (n + 1)) x).toFun
          ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))) =
      (tenIso0 d A K x (n + 1)).invHom.toFun
        ((tenIso0 d A K x (n + 1)).toHom.toFun
          ((((totComplex (tenDoubleComplex d A K x)).d n).toFun f) ⟨0, Nat.zero_lt_succ (d + 1)⟩)) by
    have h1 := congrArg (tenIso0 d A K x (n + 1)).toHom.toFun h
    rw [(tenIso0 d A K x (n + 1)).right_inv, (tenIso0 d A K x (n + 1)).right_inv] at h1
    exact h1
  rw [(tenIso0 d A K x (n + 1)).left_inv]
  apply Subtype.ext; funext r
  have hneg' : ((tenIso0 d A K x (n + 1)).invHom.toFun
      (((stalkComplex (complexTensor A K) x).obj (n + 1 + 1)).neg
        ((stalkMap ((complexTensor A K).d (n + 1)) x).toFun
          ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))))).1 r =
      (tenDC_T d A K x (n + 1 - ((0 : Nat) : Int)) r ⟨0, Nat.zero_lt_succ (d + 1)⟩).neg
        (((tenIso0 d A K x (n + 1)).invHom.toFun
          ((stalkMap ((complexTensor A K).d (n + 1)) x).toFun
            ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))).1 r) :=
    congrFun (congrArg Subtype.val (abHom_map_neg (tenIso0 d A K x (n + 1)).invHom _)) r
  rw [hneg']
  have h_ev : ∀ (m : Int) (a : (stalkAb ((complexTensor A K).obj (m + 1)).toPresheaf x).Carrier),
      ((tenIso0 d A K x m).invHom.toFun a).1 r =
      (castTensorStalk x rfl (tenDC_h0eq d K m r).symm).toFun
        ((stalkTensorIso (A.obj r) (K.obj (m + 1 - r)) x).toHom.toFun
          (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') (K.obj (m + 1 - r'))) x).toHom.toFun a).1 r)) :=
    fun _ _ => rfl
  rw [h_ev (n + 1), stalk_complexTensor_d A K x (n + 1) ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)) r]
  have h_id0 : ∀ (r' : Int),
      (stalkTensorIso (A.obj r') (K.obj (n + 1 - r')) x).toHom.toFun
        (((stalkDirectSumIso Int (fun u => sheafTensor (A.obj u) (K.obj (n + 1 - u))) x).toHom.toFun
          ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))).1 r') =
      (castTensorStalk x rfl (tenDC_h0eq d K n r')).toFun ((f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r') := fun r' => by
    have hr := congrFun (congrArg Subtype.val ((tenIso0 d A K x n).left_inv (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))) r'
    change (castTensorStalk x rfl (tenDC_h0eq d K n r').symm).toFun
      ((stalkTensorIso (A.obj r') (K.obj (n + 1 - r')) x).toHom.toFun
        (((stalkDirectSumIso Int (fun u => sheafTensor (A.obj u) (K.obj (n + 1 - u))) x).toHom.toFun
          ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))).1 r')) =
      (f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r' at hr
    have hr2 := congrArg (castTensorStalk x rfl (tenDC_h0eq d K n r')).toFun hr
    rw [castTensorStalk_symm_right] at hr2
    exact hr2
  rw [h_id0 (r - 1), h_id0 r]
  dsimp only [totComplex, tenDoubleComplex]
  rw [dif_pos rfl]
  dsimp only [natSign, castObj]
  rw [if_pos rfl]
  have hcast_eq : ∀ (p₁ p₂ : Int) (hp : p₁ + 1 = p₂)
      (u : (directSumAb Int fun r' => tenDC_T d A K x (p₁ + 1) r' ⟨0, Nat.zero_lt_succ (d + 1)⟩).Carrier),
      ((hp ▸ u : (directSumAb Int fun r' => tenDC_T d A K x p₂ r' ⟨0, Nat.zero_lt_succ (d + 1)⟩).Carrier).1 r) =
      (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩) hp)).toFun (u.1 r) := by
    intro _ _ hp _; cases hp; rfl
  rw [hcast_eq (n - ((0 : Nat) : Int)) (n + 1 - ((0 : Nat) : Int)) (by omega)]
  dsimp only [tenDC_T]
  rw [(castTensorStalk x rfl (tenDC_h0eq d K (n + 1) r).symm).map_add, ab_neg_add_dist]
  dsimp only [tenDC_dh, tenDC_T]
  rw [(castTensorStalk x rfl _).map_add]
  congr 1
  · dsimp only [colSign]
    rw [if_pos rfl]
    have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ + 1 = p₂) (m₁ m₂ : Int) (em1 : p₁ + 1 = m₁) (em2 : p₂ + 1 = m₂)
        (e0 : augColObj d (K.obj (p₁ + 1 - (r - 1))) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (m₁ - (r - 1)))
        (e1 : augColObj d (K.obj (p₂ + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (m₂ - r))
        (u : (tensorAb (stalkAb (A.obj (r - 1)).toPresheaf x)
          (stalkAb (augColObj d (K.obj (p₁ + 1 - (r - 1))) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).Carrier),
        (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj (p₂ + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).neg
          ((castTensorStalk x rfl e1.symm).toFun ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) (congrArg K.obj (by omega))).toFun
            ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun ((castTensorStalk x rfl e0).toFun u)))) =
        (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩) hp)).toFun
          ((tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj (p₁ + 1 + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).neg
            ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) (congrArg (fun k => augColObj d (K.obj k) ⟨0, Nat.zero_lt_succ (d + 1)⟩) (by omega))).toFun
              ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun u))) := by
      intro p₁ p₂ hp m₁ m₂ em1 em2 e0 e1 u
      cases hp; cases em1; cases em2
      have hgen2 : ∀ (S0 S1 K0 K1 : Sheaf X) (hS0 : S0 = K0) (hS1 : S1 = K1)
          (hS01 : S0 = S1) (hk : K0 = K1)
          (v : (tensorAb (stalkAb (A.obj (r - 1)).toPresheaf x) (stalkAb S0.toPresheaf x)).Carrier),
          (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb S1.toPresheaf x)).neg
            ((castTensorStalk x rfl hS1.symm).toFun ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) hk).toFun
              ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun ((castTensorStalk x rfl hS0).toFun v)))) =
          (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb S1.toPresheaf x)).neg
            ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) hS01).toFun
              ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun v)) := by
        intro S0 S1 K0 K1 hS0 hS1 hS01 hk v; cases hS0; cases hS1; cases hk; rfl
      exact hgen2 _ _ _ _ e0 e1 _ _ u
    exact hgen (n - ((0 : Nat) : Int)) (n + 1 - ((0 : Nat) : Int)) (by omega)
      (n + 1) (n + 1 + 1) (by omega) (by omega) (tenDC_h0eq d K n (r - 1)) (tenDC_h0eq d K (n + 1) r) _
  · have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ + 1 = p₂) (m₁ m₂ : Int) (em1 : p₁ + 1 = m₁) (em2 : p₂ + 1 = m₂)
        (e0 : augColObj d (K.obj (p₁ + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (m₁ - r))
        (e1 : augColObj d (K.obj (p₂ + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (m₂ - r))
        (u : (tensorAb (stalkAb (A.obj r).toPresheaf x)
          (stalkAb (augColObj d (K.obj (p₁ + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).Carrier),
        (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj (p₂ + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).neg
          ((castTensorStalk x rfl e1.symm).toFun (intSignAction _ r ((castTensorStalk x rfl (congrArg K.obj (by omega))).toFun
            ((tensorAbMap (abId _) (stalkMap (K.d (m₁ - r)) x)).toFun ((castTensorStalk x rfl e0).toFun u))))) =
        (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩) hp)).toFun
          ((tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (augColObj d (K.obj (p₁ + 1 + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).toPresheaf x)).neg
            (intSignAction _ r ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) ⟨0, Nat.zero_lt_succ (d + 1)⟩) (by omega))).toFun
              ((tensorAbMap (abId _) (stalkMap (augColMap d ⟨0, Nat.zero_lt_succ (d + 1)⟩ (K.d (p₁ + 1 - r))) x)).toFun u)))) := by
      intro p₁ p₂ hp m₁ m₂ em1 em2 e0 e1 u
      cases hp; cases em1; cases em2
      dsimp only [augColMap]; rw [dif_pos rfl]
      have hgen2 : ∀ (S0 S1 K0 K1 K2 A2 : Sheaf X) (dK : SheafHom K0 K1)
          (eb0 : K0 = S0) (eb1 : K1 = S1) (eS0 : S0 = K0)
          (hk : K1 = K2) (hS1' : S1 = A2) (e1' : A2 = K2)
          (v : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb S0.toPresheaf x)).Carrier),
          (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb A2.toPresheaf x)).neg
            ((castTensorStalk x rfl e1'.symm).toFun (intSignAction _ r ((castTensorStalk x rfl hk).toFun
              ((tensorAbMap (abId _) (stalkMap dK x)).toFun ((castTensorStalk x rfl eS0).toFun v))))) =
          (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb A2.toPresheaf x)).neg
            (intSignAction _ r ((castTensorStalk x rfl hS1').toFun
              ((tensorAbMap (abId _) (stalkMap (castSheafHom eb0 eb1 dK) x)).toFun v))) := by
        intro S0 S1 K0 K1 K2 A2 dK eb0 eb1 eS0 hk hS1' e1' v
        cases eb0; cases eb1; cases hk; cases hS1'; rfl
      exact hgen2 _ _ _ _ _ _ (K.d (p₁ + 1 - r)) _ _ e0 _ _ e1 u
    exact hgen (n - ((0 : Nat) : Int)) (n + 1 - ((0 : Nat) : Int)) (by omega)
      (n + 1) (n + 1 + 1) (by omega) (by omega) (tenDC_h0eq d K n r) (tenDC_h0eq d K (n + 1) r) _

private theorem tenIso_comm_snd_aug {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (n : Int) (f : ((totComplex (tenDoubleComplex d A K x)).obj n).Carrier)
    (j : Fin (d + 1)) (r : Int) :
    (((tenIsoR d A K x (n + 1)).invHom.toFun
      ((stalkMap ((complexTensorMapRight A (godementAug d K)).f (n + 1)) x).toFun
        ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))) j).1 r =
    if hj0 : j.val = 0 then
      (castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
        ((castTensorStalk x rfl (show godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj (n + 1 - r)) =
          godTerm d j (K.obj (n + 1 - r - (j.val : Int))) by
            have h1 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = j := Fin.ext hj0.symm
            have h2 : n + 1 - r = n + 1 - r - (j.val : Int) := by omega
            rw [h1, ← h2])).toFun
          ((tensorAbMap (abId _) (stalkMap (godAug d (K.obj (n + 1 - r))) x)).toFun
            ((castTensorStalk x rfl (tenDC_h0eq d K n r)).toFun ((f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r))))
    else (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ).zero := by
  rw [tenIsoR_inv_eval, stalk_complexTensor_mapRight A (godementAug d K) x (n + 1) ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)) r]
  have h_id0 : (stalkTensorIso (A.obj r) (K.obj (n + 1 - r)) x).toHom.toFun
      (((stalkDirectSumIso Int (fun u => sheafTensor (A.obj u) (K.obj (n + 1 - u))) x).toHom.toFun
        ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))).1 r) =
      (castTensorStalk x rfl (tenDC_h0eq d K n r)).toFun ((f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r) := by
    have hr := congrFun (congrArg Subtype.val ((tenIso0 d A K x n).left_inv (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))) r
    change (castTensorStalk x rfl (tenDC_h0eq d K n r).symm).toFun
      ((stalkTensorIso (A.obj r) (K.obj (n + 1 - r)) x).toHom.toFun
        (((stalkDirectSumIso Int (fun u => sheafTensor (A.obj u) (K.obj (n + 1 - u))) x).toHom.toFun
          ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩))).1 r)) =
      (f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r at hr
    have hr2 := congrArg (castTensorStalk x rfl (tenDC_h0eq d K n r)).toFun hr
    rw [castTensorStalk_symm_right] at hr2
    exact hr2
  rw [h_id0]
  have hcomp := tensorAbMap_comp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _)
    (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (n + 1 - r - (q.val : Int)))).toPresheaf x) j)
      (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (n + 1 - r - (q.val : Int)))) x).toHom)
    (stalkMap ((godementAug d K).f (n + 1 - r)) x)
    ((castTensorStalk x rfl (tenDC_h0eq d K n r)).toFun ((f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r))
  have hid : abComp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _) = abId _ := abHom_ext fun _ => rfl
  rw [hid] at hcomp
  rw [show (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
      (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun
      ((tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x)) (stalkMap ((godementAug d K).f (n + 1 - r)) x)).toFun
        ((castTensorStalk x rfl (tenDC_h0eq d K n r)).toFun ((f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r))) =
    (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
      (abComp (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)
        (stalkMap ((godementAug d K).f (n + 1 - r)) x))).toFun
      ((castTensorStalk x rfl (tenDC_h0eq d K n r)).toFun ((f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r)) from hcomp]
  have hproj_aug : abComp (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)
      (stalkMap ((godementAug d K).f (n + 1 - r)) x) =
      if hj0 : j.val = 0 then
        let heq : godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj (n + 1 - r)) =
            godTerm d j (K.obj (n + 1 - r - (j.val : Int))) := by
          have h1 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)) = j := Fin.ext hj0.symm
          have h2 : n + 1 - r = n + 1 - r - (j.val : Int) := by omega
          rw [h1, ← h2]
        abComp {
          toFun v := heq ▸ v
          map_add a b := by
            have hgen : ∀ (P Q : Sheaf X) (e : P = Q) (a b : (stalkAb P.toPresheaf x).Carrier),
                (e ▸ ((stalkAb P.toPresheaf x).add a b) : (stalkAb Q.toPresheaf x).Carrier) =
                (stalkAb Q.toPresheaf x).add (e ▸ a) (e ▸ b) := by intro _ _ e _ _; cases e; rfl
            exact hgen _ _ heq a b }
          (stalkMap (godAug d (K.obj (n + 1 - r))) x)
      else abZero _ _ := by
    apply abHom_ext; intro u
    induction u using Quot.ind with
    | _ pu =>
      dsimp only [abComp, finProdProj, sheafFinProdStalkIso, sheafFinProdStalkToHom]
      change (germ (godTerm d j (K.obj (n + 1 - r - (j.val : Int)))).toPresheaf x pu.hx).toFun
        (if hq : j.val = 0 then
          castGodTerm d K pu.U (by omega) (Fin.ext (by simp only; omega)) (((godAug d (K.obj (n + 1 - r))).app pu.U).toFun pu.s)
        else ((godTerm d j (K.obj (n + 1 - r - (j.val : Int)))).sec pu.U).zero) = _
      by_cases hj0 : j.val = 0
      · rw [dif_pos hj0, dif_pos hj0]
        dsimp only [abComp, castGodTerm]
        have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂) (r₁ r₂ : Fin (d + 1)) (hr : r₁ = r₂)
            (s : ((godTerm d r₁ (K.obj p₁)).sec pu.U).Carrier),
            (germ (godTerm d r₂ (K.obj p₂)).toPresheaf x pu.hx).toFun (hr ▸ (hp ▸ s)) =
            (show godTerm d r₁ (K.obj p₁) = godTerm d r₂ (K.obj p₂) by subst hp; subst hr; rfl) ▸
              ((germ (godTerm d r₁ (K.obj p₁)).toPresheaf x pu.hx).toFun s) := by
          intro _ _ hp _ _ hr _; cases hp; cases hr; rfl
        exact hgen (n + 1 - r) (n + 1 - r - (j.val : Int)) (by omega) ⟨0, Nat.zero_lt_succ d⟩ j (Fin.ext hj0.symm) _
      · rw [dif_neg hj0, dif_neg hj0]
        exact abHom_map_zero (germ (godTerm d j (K.obj (n + 1 - r - (j.val : Int)))).toPresheaf x pu.hx)
  rw [hproj_aug]
  dsimp only [tenDC_T]
  by_cases hj0 : j.val = 0
  · rw [dif_pos hj0, dif_pos hj0]
    have hgen : ∀ (P Q : Sheaf X) (e : P = Q)
        (u : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb (K.obj (n + 1 - r)).toPresheaf x)).Carrier)
        (φ : SheafHom (K.obj (n + 1 - r)) P),
        (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
          (abComp { toFun v := e ▸ v, map_add a b := by cases e; rfl } (stalkMap φ x))).toFun u =
        (castTensorStalk x rfl e).toFun ((tensorAbMap (abId _) (stalkMap φ x)).toFun u) := by
      intro P Q e u φ; cases e; rfl
    rw [hgen _ _ _ _ (godAug d (K.obj (n + 1 - r)))]
  · rw [dif_neg hj0, dif_neg hj0, tensorAbMap_zero_right, abHom_map_zero]

private theorem tenIso_comm_snd_projRes {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (j : Fin (d + 1)) (r k₁ k₂ : Int) (hk : k₁ + 1 = k₂)
    (w : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb ((godementRes d K).obj k₁).toPresheaf x)).Carrier) :
    (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
      (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun
      ((castTensorStalk x rfl (congrArg (godementRes d K).obj hk)).toFun
        ((tensorAbMap (abId _) (stalkMap ((godementRes d K).d k₁) x)).toFun w)) =
    let hterm := natSign _ j.val
      ((castTensorStalk x rfl (congrArg (fun k => godTerm d j (K.obj k)) (by omega))).toFun
        ((tensorAbMap (abId _) (stalkMap (godTermMap d j (K.d (k₁ - (j.val : Int)))) x)).toFun
          ((tensorAbMap (abId _) (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun w)))
    if hj0 : j.val = 0 then hterm
    else
      let j' : Fin d := ⟨j.val - 1, by omega⟩
      let vterm := (castTensorStalk x rfl (congrArg (fun q => godTerm d q (K.obj (k₂ - (j.val : Int))))
        (Fin.ext (by simp only [Fin.val_succ, j']; omega)))).toFun
        ((tensorAbMap (abId _) (stalkMap (godDiff d j' (K.obj (k₂ - (j.val : Int)))) x)).toFun
          ((castTensorStalk x rfl (congrArg (fun k => godTerm d j'.castSucc (K.obj k))
            (by simp only [Fin.val_castSucc, j']; omega))).toFun
            ((tensorAbMap (abId _) (abComp (finProdProj (d + 1) _ j'.castSucc) (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun w)))
      (tensorAb _ _).add hterm vterm := by
  cases hk
  have hcomp := tensorAbMap_comp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _)
    (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (k₁ + 1 - (q.val : Int)))).toPresheaf x) j)
      (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (k₁ + 1 - (q.val : Int)))) x).toHom)
    (stalkMap ((godementRes d K).d k₁) x) w
  have hid : abComp (abId (stalkAb (A.obj r).toPresheaf x)) (abId _) = abId _ := abHom_ext fun _ => rfl
  rw [hid] at hcomp
  refine hcomp.trans ?_
  have hcast_ten : ∀ (P Q : Sheaf X) (e : P = Q)
      (u' : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb P.toPresheaf x)).Carrier),
      (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
        { toFun v := e ▸ v, map_add a b := by cases e; rfl }).toFun u' =
      (castTensorStalk x rfl e).toFun u' := by
    intro P Q e u'; cases e; exact tensorAbMap_id u'
  let hS : AbHom (stalkAb ((godementRes d K).obj k₁).toPresheaf x)
      (stalkAb (godTerm d j (K.obj (k₁ + 1 - (j.val : Int)))).toPresheaf x) :=
    abComp { toFun v := natSign _ j.val v, map_add a b := natSign_add _ j.val a b }
      (abComp { toFun v := (congrArg (fun k => godTerm d j (K.obj k))
                  (show k₁ - (j.val : Int) + 1 = k₁ + 1 - (j.val : Int) by omega)) ▸ v,
                map_add a b := by
                  have hgen : ∀ (P Q : Sheaf X) (e : P = Q) (a b : (stalkAb P.toPresheaf x).Carrier),
                      (e ▸ ((stalkAb P.toPresheaf x).add a b) : (stalkAb Q.toPresheaf x).Carrier) =
                      (stalkAb Q.toPresheaf x).add (e ▸ a) (e ▸ b) := by intro _ _ e _ _; cases e; rfl
                  exact hgen _ _ _ a b }
        (abComp (stalkMap (godTermMap d j (K.d (k₁ - (j.val : Int)))) x)
          (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)))
  have hS_ten : (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x)) hS).toFun w =
      natSign _ j.val
        ((castTensorStalk x rfl (congrArg (fun k => godTerm d j (K.obj k)) (by omega))).toFun
          ((tensorAbMap (abId _) (stalkMap (godTermMap d j (K.d (k₁ - (j.val : Int)))) x)).toFun
            ((tensorAbMap (abId _) (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun w))) := by
    have hnat_ns : ∀ {P : AbGroup} (u' : (tensorAb (stalkAb (A.obj r).toPresheaf x) P).Carrier),
        (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
          { toFun v := natSign P j.val v, map_add a b := natSign_add P j.val a b }).toFun u' =
        natSign (tensorAb (stalkAb (A.obj r).toPresheaf x) P) j.val u' := by
      intro P u'
      dsimp only [natSign]
      by_cases hp : j.val % 2 = 0
      · rw [if_pos hp]
        have heq : ({ toFun := fun v => if j.val % 2 = 0 then v else P.neg v, map_add := natSign_add P j.val } : AbHom P P) = abId P :=
          abHom_ext fun v => by dsimp only [abId]; rw [if_pos hp]
        rw [heq, tensorAbMap_id]
      · rw [if_neg hp]
        have heq : ({ toFun := fun v => if j.val % 2 = 0 then v else P.neg v, map_add := natSign_add P j.val } : AbHom P P) = abNegHom P :=
          abHom_ext fun v => by dsimp only [abNegHom]; rw [if_neg hp]
        rw [heq]
        have hsum := tensorAbMap_add_right (abId (stalkAb (A.obj r).toPresheaf x))
          (abId P) (abNegHom P) (abZero P P) (fun v => P.add_neg v) u'
        rw [tensorAbMap_id, tensorAbMap_zero_right] at hsum
        have h2 := congrArg (fun t => (tensorAb _ P).add ((tensorAb _ P).neg u') t) hsum
        rw [← (tensorAb _ P).add_assoc, ab_neg_add, (tensorAb _ P).zero_add, ab_add_zero] at h2
        exact h2
    dsimp only [hS]
    rw [← hid, ← tensorAbMap_comp, hnat_ns, ← hid, ← tensorAbMap_comp, hcast_ten,
      ← hid, ← tensorAbMap_comp]
    simp only [hid]; rfl
  by_cases hj0 : j.val = 0
  · rw [dif_pos hj0]
    have hstalk_eq : abComp (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)
        (stalkMap ((godementRes d K).d k₁) x) = hS := by
      apply abHom_ext; intro a; induction a using Quot.ind with
      | _ pa =>
        dsimp only [abComp, hS, finProdProj, sheafFinProdStalkIso, sheafFinProdStalkToHom]
        change (germ (godTerm d j (K.obj (k₁ + 1 - (j.val : Int)))).toPresheaf x pa.hx).toFun
          (if hq : j.val = 0 then
            natSign _ j.val (castGodTerm d K pa.U (by omega) rfl (((godTermMap d j (K.d (k₁ - (j.val : Int)))).app pa.U).toFun (pa.s j)))
          else _) = _
        rw [dif_pos hj0, natSign_hom]
        congr 1
        have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂) (s : ((godTerm d j (K.obj p₁)).sec pa.U).Carrier),
            (germ (godTerm d j (K.obj p₂)).toPresheaf x pa.hx).toFun (castGodTerm d K pa.U hp rfl s) =
            (congrArg (fun k => godTerm d j (K.obj k)) hp) ▸ ((germ (godTerm d j (K.obj p₁)).toPresheaf x pa.hx).toFun s) := by
          intro _ _ hp _; cases hp; rfl
        exact hgen (k₁ - (j.val : Int) + 1) (k₁ + 1 - (j.val : Int)) (by omega) _
    rw [hstalk_eq, hS_ten]
  · rw [dif_neg hj0]
    let j' : Fin d := ⟨j.val - 1, by omega⟩
    let vS : AbHom (stalkAb ((godementRes d K).obj k₁).toPresheaf x)
        (stalkAb (godTerm d j (K.obj (k₁ + 1 - (j.val : Int)))).toPresheaf x) :=
      abComp { toFun v := (congrArg (fun q => godTerm d q (K.obj (k₁ + 1 - (j.val : Int))))
                  (show j'.succ = j from Fin.ext (by simp only [Fin.val_succ, j']; omega))) ▸ v,
               map_add a b := by
                 have hgen : ∀ (P Q : Sheaf X) (e : P = Q) (a b : (stalkAb P.toPresheaf x).Carrier),
                     (e ▸ ((stalkAb P.toPresheaf x).add a b) : (stalkAb Q.toPresheaf x).Carrier) =
                     (stalkAb Q.toPresheaf x).add (e ▸ a) (e ▸ b) := by intro _ _ e _ _; cases e; rfl
                 exact hgen _ _ _ a b }
        (abComp (stalkMap (godDiff d j' (K.obj (k₁ + 1 - (j.val : Int)))) x)
          (abComp { toFun v := (congrArg (fun k => godTerm d j'.castSucc (K.obj k))
                      (show k₁ - (j'.castSucc.val : Int) = k₁ + 1 - (j.val : Int) by simp only [Fin.val_castSucc, j']; omega)) ▸ v,
                    map_add a b := by
                      have hgen : ∀ (P Q : Sheaf X) (e : P = Q) (a b : (stalkAb P.toPresheaf x).Carrier),
                          (e ▸ ((stalkAb P.toPresheaf x).add a b) : (stalkAb Q.toPresheaf x).Carrier) =
                          (stalkAb Q.toPresheaf x).add (e ▸ a) (e ▸ b) := by intro _ _ e _ _; cases e; rfl
                      exact hgen _ _ _ a b }
            (abComp (finProdProj (d + 1) _ j'.castSucc) (sheafFinProdStalkIso (d + 1) _ x).toHom)))
    have hsum_stalk : ∀ a, (stalkAb (godTerm d j (K.obj (k₁ + 1 - (j.val : Int)))).toPresheaf x).add
        (hS.toFun a) (vS.toFun a) =
        (abComp (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)
          (stalkMap ((godementRes d K).d k₁) x)).toFun a := fun a => by
      induction a using Quot.ind with
      | _ pa =>
        dsimp only [abComp, hS, vS, finProdProj, sheafFinProdStalkIso, sheafFinProdStalkToHom]
        change _ = (germ (godTerm d j (K.obj (k₁ + 1 - (j.val : Int)))).toPresheaf x pa.hx).toFun
          (let hterm := natSign _ j.val (castGodTerm d K pa.U (by omega) rfl (((godTermMap d j (K.d (k₁ - (j.val : Int)))).app pa.U).toFun (pa.s j)))
           if hq : j.val = 0 then hterm
           else
             let q' : Fin d := ⟨j.val - 1, by omega⟩
             let vterm := castGodTerm d K pa.U rfl (Fin.ext (by simp only [Fin.val_succ, q']; omega))
               (((godDiff d q' (K.obj (k₁ + 1 - (j.val : Int)))).app pa.U).toFun
                 (castGodTerm d K pa.U (by simp only [Fin.val_castSucc, q']; omega) rfl (pa.s q'.castSucc)))
             ((godTerm d j (K.obj (k₁ + 1 - (j.val : Int)))).sec pa.U).add hterm vterm)
        rw [dif_neg hj0, (germ _ x pa.hx).map_add, natSign_hom]
        congr 1
        · congr 1
          have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂) (s : ((godTerm d j (K.obj p₁)).sec pa.U).Carrier),
              (congrArg (fun k => godTerm d j (K.obj k)) hp) ▸ ((germ (godTerm d j (K.obj p₁)).toPresheaf x pa.hx).toFun s) =
              (germ (godTerm d j (K.obj p₂)).toPresheaf x pa.hx).toFun (castGodTerm d K pa.U hp rfl s) := by
            intro _ _ hp _; cases hp; rfl
          exact hgen (k₁ - (j.val : Int) + 1) (k₁ + 1 - (j.val : Int)) (by omega) _
        · have hgen1 : ∀ (q₁ q₂ : Fin (d + 1)) (hq : q₁ = q₂)
              (s : ((godTerm d q₁ (K.obj (k₁ + 1 - (j.val : Int)))).sec pa.U).Carrier),
              (congrArg (fun q => godTerm d q (K.obj (k₁ + 1 - (j.val : Int)))) hq) ▸
                ((germ (godTerm d q₁ (K.obj (k₁ + 1 - (j.val : Int)))).toPresheaf x pa.hx).toFun s) =
              (germ (godTerm d q₂ (K.obj (k₁ + 1 - (j.val : Int)))).toPresheaf x pa.hx).toFun (castGodTerm d K pa.U rfl hq s) := by
            intro _ _ hq _; cases hq; rfl
          have hgen2 : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂)
              (s : ((godTerm d j'.castSucc (K.obj p₁)).sec pa.U).Carrier),
              (stalkMap (godDiff d j' (K.obj p₂)) x).toFun
                ((congrArg (fun k => godTerm d j'.castSucc (K.obj k)) hp) ▸
                  ((germ (godTerm d j'.castSucc (K.obj p₁)).toPresheaf x pa.hx).toFun s)) =
              (germ (godTerm d j'.succ (K.obj p₂)).toPresheaf x pa.hx).toFun
                (((godDiff d j' (K.obj p₂)).app pa.U).toFun (castGodTerm d K pa.U hp rfl s)) := by
            intro _ _ hp _; cases hp; rfl
          rw [hgen2, hgen1]
    rw [← tensorAbMap_add_right (abId _) hS vS _ hsum_stalk w, hS_ten]
    congr 1
    dsimp only [vS]
    rw [← hid, ← tensorAbMap_comp, hcast_ten, ← hid, ← tensorAbMap_comp,
      ← hid, ← tensorAbMap_comp, hcast_ten]
    simp only [hid]; rfl

private theorem tenIso_comm_snd_res {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (n : Int) (f : ((totComplex (tenDoubleComplex d A K x)).obj n).Carrier)
    (j : Fin (d + 1)) (r : Int) :
    (((tenIsoR d A K x (n + 1)).invHom.toFun
      ((stalkMap ((complexTensor A (godementRes d K)).d n) x).toFun
        ((tenIsoR d A K x n).toHom.toFun (fun j' => f j'.succ)))) j).1 r =
    let tA := (castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
      ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
        (congrArg (fun k => godTerm d j (K.obj (k - (j.val : Int)))) (by omega))).toFun
        ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun
          ((castTensorStalk x rfl (tenDC_hreq d K n (r - 1) j)).toFun ((f j.succ).1 (r - 1)))))
    let tKh := intSignAction (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) r
      (natSign (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) j.val
        ((castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
          ((castTensorStalk x rfl (congrArg (fun k => godTerm d j (K.obj k)) (by omega))).toFun
            ((tensorAbMap (abId _) (stalkMap (godTermMap d j (K.d (n - r - (j.val : Int)))) x)).toFun
              ((castTensorStalk x rfl (tenDC_hreq d K n r j)).toFun ((f j.succ).1 r))))))
    if hj0 : j.val = 0 then (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ).add tA tKh
    else
      let j' : Fin d := ⟨j.val - 1, by omega⟩
      let tKv := intSignAction (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) r
        ((castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
          ((castTensorStalk x rfl (congrArg (fun q => godTerm d q (K.obj (n + 1 - r - (j.val : Int))))
            (Fin.ext (by simp only [Fin.val_succ, j']; omega)))).toFun
            ((tensorAbMap (abId _) (stalkMap (godDiff d j' (K.obj (n + 1 - r - (j.val : Int)))) x)).toFun
              ((castTensorStalk x rfl (congrArg (fun k => godTerm d j'.castSucc (K.obj k))
                (by simp only [Fin.val_castSucc, j']; omega))).toFun
                ((castTensorStalk x rfl (tenDC_hreq d K n r j'.castSucc)).toFun ((f j'.castSucc.succ).1 r))))))
      (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ).add tA
        ((tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ).add tKh tKv) := by
  have h_idR : ∀ (r' : Int) (j' : Fin (d + 1)),
      (tensorAbMap (abId (stalkAb (A.obj r').toPresheaf x))
        (abComp (finProdProj (d + 1) _ j') (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun
        ((stalkTensorIso (A.obj r') ((godementRes d K).obj (n - r')) x).toHom.toFun
          (((stalkDirectSumIso Int (fun u => sheafTensor (A.obj u) ((godementRes d K).obj (n - u))) x).toHom.toFun
            ((tenIsoR d A K x n).toHom.toFun (fun j'' => f j''.succ))).1 r')) =
      (castTensorStalk x rfl (tenDC_hreq d K n r' j')).toFun ((f j'.succ).1 r') := fun r' j' => by
    have h1 := congrFun (congrArg Subtype.val (congrFun ((tenIsoR d A K x n).left_inv (fun j'' => f j''.succ)) j')) r'
    have h1e := tenIsoR_inv_eval d A K x n ((tenIsoR d A K x n).toHom.toFun (fun j'' => f j''.succ)) j' r'
    have h2 := congrArg (castTensorStalk x rfl (tenDC_hreq d K n r' j')).toFun (h1e.symm.trans h1)
    rw [castTensorStalk_symm_right] at h2
    exact h2
  rw [tenIsoR_inv_eval, stalk_complexTensor_d A (godementRes d K) x n ((tenIsoR d A K x n).toHom.toFun (fun j' => f j'.succ)) r]
  have hadd1 := (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
    (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (n + 1 - r - (q.val : Int)))).toPresheaf x) j)
      (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (n + 1 - r - (q.val : Int)))) x).toHom)).map_add
  refine (congrArg (castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun (hadd1 _ _)).trans ?_
  rw [AbHom.map_add]
  have hgen : ∀ (a₁ a₂ : Int) (ha : a₁ + 1 = a₂) (k₁ k₂ : Int) (hk : k₁ = k₂)
      (u : (tensorAb (stalkAb (A.obj a₁).toPresheaf x) (stalkAb ((godementRes d K).obj k₁).toPresheaf x)).Carrier),
      (tensorAbMap (abId (stalkAb (A.obj a₂).toPresheaf x))
        (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun
        ((castTensorStalk x (congrArg A.obj ha) (congrArg (godementRes d K).obj hk)).toFun
          ((tensorAbMap (stalkMap (A.d a₁) x) (abId _)).toFun u)) =
      (castTensorStalk x (congrArg A.obj ha) (congrArg (fun k => godTerm d j (K.obj (k - (j.val : Int)))) hk)).toFun
        ((tensorAbMap (stalkMap (A.d a₁) x) (abId _)).toFun
          ((tensorAbMap (abId _) (abComp (finProdProj (d + 1) _ j) (sheafFinProdStalkIso (d + 1) _ x).toHom)).toFun u)) := by
    intro a₁ a₂ ha k₁ k₂ hk u; cases ha; cases hk
    dsimp only [castTensorStalk]
    have h1 := tensorAbMap_comp (abId (stalkAb (A.obj (a₁ + 1)).toPresheaf x)) (stalkMap (A.d a₁) x)
      (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (k₁ - (q.val : Int)))).toPresheaf x) j)
        (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (k₁ - (q.val : Int)))) x).toHom)
      (abId (stalkAb ((godementRes d K).obj k₁).toPresheaf x)) u
    have h2 := tensorAbMap_comp (stalkMap (A.d a₁) x) (abId (stalkAb (A.obj a₁).toPresheaf x))
      (abId (stalkAb (godTerm d j (K.obj (k₁ - (j.val : Int)))).toPresheaf x))
      (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (k₁ - (q.val : Int)))).toPresheaf x) j)
        (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (k₁ - (q.val : Int)))) x).toHom) u
    exact h1.trans h2.symm
  rw [hgen (r - 1) r (Int.sub_add_cancel r 1) (n - (r - 1)) (n + 1 - r) (by omega), h_idR (r - 1) j]
  have hsecond : (castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
      ((tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
        (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (n + 1 - r - (q.val : Int)))).toPresheaf x) j)
          (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (n + 1 - r - (q.val : Int)))) x).toHom)).toFun
        (intSignAction _ r
          ((castTensorStalk x rfl (congrArg (godementRes d K).obj (by omega))).toFun
            ((tensorAbMap (abId _) (stalkMap ((godementRes d K).d (n - r)) x)).toFun
              ((stalkTensorIso (A.obj r) ((godementRes d K).obj (n - r)) x).toHom.toFun
                (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') ((godementRes d K).obj (n - r'))) x).toHom.toFun
                  ((tenIsoR d A K x n).toHom.toFun (fun j' => f j'.succ))).1 r)))))) =
      intSignAction (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) r
        ((castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
          ((tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
            (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (n + 1 - r - (q.val : Int)))).toPresheaf x) j)
              (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (n + 1 - r - (q.val : Int)))) x).toHom)).toFun
            ((castTensorStalk x rfl (congrArg (godementRes d K).obj (by omega))).toFun
              ((tensorAbMap (abId _) (stalkMap ((godementRes d K).d (n - r)) x)).toFun
                ((stalkTensorIso (A.obj r) ((godementRes d K).obj (n - r)) x).toHom.toFun
                  (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') ((godementRes d K).obj (n - r'))) x).toHom.toFun
                    ((tenIsoR d A K x n).toHom.toFun (fun j' => f j'.succ))).1 r)))))) := by
    have h1 := intSignAction_hom (tensorAbMap (abId (stalkAb (A.obj r).toPresheaf x))
      (abComp (finProdProj (d + 1) (fun q => stalkAb (godTerm d q (K.obj (n + 1 - r - (q.val : Int)))).toPresheaf x) j)
        (sheafFinProdStalkIso (d + 1) (fun q => godTerm d q (K.obj (n + 1 - r - (q.val : Int)))) x).toHom)) r
      ((castTensorStalk x rfl (congrArg (godementRes d K).obj (by omega))).toFun
        ((tensorAbMap (abId _) (stalkMap ((godementRes d K).d (n - r)) x)).toFun
          ((stalkTensorIso (A.obj r) ((godementRes d K).obj (n - r)) x).toHom.toFun
            (((stalkDirectSumIso Int (fun r' => sheafTensor (A.obj r') ((godementRes d K).obj (n - r'))) x).toHom.toFun
              ((tenIsoR d A K x n).toHom.toFun (fun j' => f j'.succ))).1 r))))
    exact (congrArg (castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun h1).trans
      (intSignAction_hom (castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm) r _)
  refine (congrArg (fun t => (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ).add _ t) hsecond).trans ?_
  rw [tenIso_comm_snd_projRes d A K x j r (n - r) (n + 1 - r) (by omega), h_idR r j]
  dsimp only [tenDC_T]
  by_cases hj0 : j.val = 0
  · rw [dif_pos hj0, dif_pos hj0, castTensorStalk_natSign]
  · rw [dif_neg hj0, dif_neg hj0, (castTensorStalk _ _ _).map_add, intSignAction_add,
      castTensorStalk_natSign, h_idR r (⟨j.val - 1, by omega⟩ : Fin d).castSucc]

private theorem tenIso_comm_snd {X : TopSpace} (d : Nat) (A K : SheafComplex X) (x : X.Pt)
    (n : Int) (f : ((totComplex (tenDoubleComplex d A K x)).obj n).Carrier) :
    ((stalkComplex (complexTensor A (godementRes d K)) x).obj (n + 1)).add
      ((stalkMap ((complexTensorMapRight A (godementAug d K)).f (n + 1)) x).toFun
        ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
      ((stalkMap ((complexTensor A (godementRes d K)).d n) x).toFun
        ((tenIsoR d A K x n).toHom.toFun (fun j => f j.succ))) =
    (tenIsoR d A K x (n + 1)).toHom.toFun
      (fun j => (((totComplex (tenDoubleComplex d A K x)).d n).toFun f) j.succ) := by
  suffices h : (tenIsoR d A K x (n + 1)).invHom.toFun
      (((stalkComplex (complexTensor A (godementRes d K)) x).obj (n + 1)).add
        ((stalkMap ((complexTensorMapRight A (godementAug d K)).f (n + 1)) x).toFun
          ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
        ((stalkMap ((complexTensor A (godementRes d K)).d n) x).toFun
          ((tenIsoR d A K x n).toHom.toFun (fun j => f j.succ)))) =
      (tenIsoR d A K x (n + 1)).invHom.toFun
        ((tenIsoR d A K x (n + 1)).toHom.toFun
          (fun j => (((totComplex (tenDoubleComplex d A K x)).d n).toFun f) j.succ)) by
    have h1 := congrArg (tenIsoR d A K x (n + 1)).toHom.toFun h
    rw [(tenIsoR d A K x (n + 1)).right_inv, (tenIsoR d A K x (n + 1)).right_inv] at h1
    exact h1
  rw [(tenIsoR d A K x (n + 1)).left_inv (fun j => (((totComplex (tenDoubleComplex d A K x)).d n).toFun f) j.succ)]
  funext j; apply Subtype.ext; funext r
  have hadd_invR := congrFun (congrArg Subtype.val (congrFun ((tenIsoR d A K x (n + 1)).invHom.map_add
    ((stalkMap ((complexTensorMapRight A (godementAug d K)).f (n + 1)) x).toFun
      ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))
    ((stalkMap ((complexTensor A (godementRes d K)).d n) x).toFun
      ((tenIsoR d A K x n).toHom.toFun (fun j' => f j'.succ)))) j)) r
  rw [hadd_invR]
  change (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ).add
    ((((tenIsoR d A K x (n + 1)).invHom.toFun
      ((stalkMap ((complexTensorMapRight A (godementAug d K)).f (n + 1)) x).toFun
        ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)))) j).1 r)
    ((((tenIsoR d A K x (n + 1)).invHom.toFun
      ((stalkMap ((complexTensor A (godementRes d K)).d n) x).toFun
        ((tenIsoR d A K x n).toHom.toFun (fun j' => f j'.succ)))) j).1 r) = _
  rw [tenIso_comm_snd_aug, tenIso_comm_snd_res]
  dsimp only [totComplex]
  have hjs_ne : j.succ.val ≠ 0 := by simp only [Fin.val_succ]; omega
  rw [dif_neg hjs_ne]
  have hcast_el : ∀ (p₁ p₂ : Int) (hp : p₁ + 1 = p₂)
      (u : ((tenDoubleComplex d A K x).obj (p₁ + 1) j.succ).Carrier),
      ((castObj (tenDoubleComplex d A K x) hp rfl u).1 r) =
      (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) j.succ) hp)).toFun (u.1 r) := by
    intro _ _ hp _; cases hp; rfl
  have hns_el : ∀ (p : Int) (k : Nat) (u : ((tenDoubleComplex d A K x).obj p j.succ).Carrier),
      (natSign ((tenDoubleComplex d A K x).obj p j.succ) k u).1 r =
      natSign (tenDC_T d A K x p r j.succ) k (u.1 r) := fun _ k u => by
    dsimp only [natSign]
    by_cases h : k % 2 = 0
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; rfl
  change _ = (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ).add _ _
  rw [hns_el, hcast_el]
  have hdh_def : (tenDoubleComplex d A K x).dh (n - (j.succ.val : Int)) j.succ =
      tenDC_dh d A K x (n - (j.succ.val : Int)) j.succ := rfl
  rw [hdh_def]
  dsimp only [tenDC_dh, tenDC_T]
  rw [AbHom.map_add, natSign_add]
  have hA_match : (castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
        ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
          (congrArg (fun k => godTerm d j (K.obj (k - (j.val : Int)))) (by omega))).toFun
          ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun
            ((castTensorStalk x rfl (tenDC_hreq d K n (r - 1) j)).toFun ((f j.succ).1 (r - 1))))) =
      natSign (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) j.succ.val
        ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) j.succ) (by omega))).toFun
          (colSign (tenDC_T d A K x (n - (j.succ.val : Int) + 1) r j.succ) j.succ
            ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1))
              (congrArg (fun k => augColObj d (K.obj k) j.succ) (by omega))).toFun
              ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun ((f j.succ).1 (r - 1)))))) := by
    dsimp only [tenDC_T]
    rw [castTensorStalk_colSign, natSign_colSign_succ]
    have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ + 1 = p₂) (k₁ k₂ : Int) (ek1 : p₁ + 1 - (r - 1) = k₁) (ek2 : p₂ + 1 - r = k₂)
        (e0 : augColObj d (K.obj (p₁ + 1 - (r - 1))) j.succ = godTerm d j (K.obj k₁))
        (e1 : augColObj d (K.obj (p₂ + 1 - r)) j.succ = godTerm d j (K.obj k₂))
        (ek12 : k₁ = k₂)
        (u : (tensorAb (stalkAb (A.obj (r - 1)).toPresheaf x)
          (stalkAb (augColObj d (K.obj (p₁ + 1 - (r - 1))) j.succ).toPresheaf x)).Carrier),
        (castTensorStalk x rfl e1.symm).toFun ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) (congrArg (fun k => godTerm d j (K.obj k)) ek12)).toFun
          ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun ((castTensorStalk x rfl e0).toFun u))) =
        (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) j.succ) hp)).toFun
          ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) (congrArg (fun k => augColObj d (K.obj k) j.succ) (by omega))).toFun
            ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun u)) := by
      intro p₁ p₂ hp k₁ k₂ ek1 ek2 e0 e1 ek12 u
      cases hp; cases ek12
      have hgen2 : ∀ (S0 S1 : Sheaf X) (h0 : S0 = godTerm d j (K.obj k₁))
          (h1 : S1 = godTerm d j (K.obj k₁)) (h01 : S0 = S1)
          (v : (tensorAb (stalkAb (A.obj (r - 1)).toPresheaf x) (stalkAb S0.toPresheaf x)).Carrier),
          (castTensorStalk x rfl h1.symm).toFun ((castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) rfl).toFun
            ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun ((castTensorStalk x rfl h0).toFun v))) =
          (castTensorStalk x (congrArg A.obj (Int.sub_add_cancel r 1)) h01).toFun
            ((tensorAbMap (stalkMap (A.d (r - 1)) x) (abId _)).toFun v) := by
        intro S0 S1 h0 h1 h01 v; cases h0; cases h1; rfl
      exact hgen2 _ _ e0 e1 _ u
    exact hgen (n - (j.succ.val : Int)) (n + 1 - (j.succ.val : Int)) (by omega)
      (n - (r - 1) - (j.val : Int)) (n + 1 - r - (j.val : Int))
      (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
      (tenDC_hreq d K n (r - 1) j) (tenDC_hreq d K (n + 1) r j) (by omega) ((f j.succ).1 (r - 1))
  have hKh_match : intSignAction (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) r
        (natSign (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) j.val
          ((castTensorStalk x rfl (tenDC_hreq d K (n + 1) r j).symm).toFun
            ((castTensorStalk x rfl (congrArg (fun k => godTerm d j (K.obj k)) (by omega))).toFun
              ((tensorAbMap (abId _) (stalkMap (godTermMap d j (K.d (n - r - (j.val : Int)))) x)).toFun
                ((castTensorStalk x rfl (tenDC_hreq d K n r j)).toFun ((f j.succ).1 r)))))) =
      natSign (tenDC_T d A K x (n + 1 - (j.succ.val : Int)) r j.succ) j.succ.val
        ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) j.succ) (by omega))).toFun
          ((tenDC_T d A K x (n - (j.succ.val : Int) + 1) r j.succ).neg
            (intSignAction (tenDC_T d A K x (n - (j.succ.val : Int) + 1) r j.succ) r
              ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) j.succ) (by omega))).toFun
                ((tensorAbMap (abId _) (stalkMap (augColMap d j.succ (K.d (n - (j.succ.val : Int) + 1 - r))) x)).toFun ((f j.succ).1 r)))))) := by
    dsimp only [tenDC_T]
    have hns_succ : ∀ (G : AbGroup) (v : G.Carrier),
        natSign G j.succ.val (G.neg v) = natSign G j.val v := fun G v => by
      rw [Fin.val_succ]; exact natSign_succ_neg G j.val v
    rw [castTensorStalk_neg, castTensorStalk_intSign, hns_succ]
    have hswap_ni : ∀ (G : AbGroup) (v : G.Carrier),
        intSignAction G r (natSign G j.val v) = natSign G j.val (intSignAction G r v) := fun G v => by
      dsimp only [intSignAction]
      by_cases h : r % 2 = 0
      · simp only [if_pos h]
      · simp only [if_neg h, natSign_neg]
    rw [hswap_ni]
    congr 1; congr 1
    have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ + 1 = p₂) (k₁ k₂ : Int) (ek1 : p₁ + 1 - r = k₁) (ek2 : p₂ + 1 - r = k₂)
        (e0 : augColObj d (K.obj (p₁ + 1 - r)) j.succ = godTerm d j (K.obj k₁))
        (e1 : augColObj d (K.obj (p₂ + 1 - r)) j.succ = godTerm d j (K.obj k₂))
        (u : (tensorAb (stalkAb (A.obj r).toPresheaf x)
          (stalkAb (augColObj d (K.obj (p₁ + 1 - r)) j.succ).toPresheaf x)).Carrier),
        (castTensorStalk x rfl e1.symm).toFun ((castTensorStalk x rfl (congrArg (fun k => godTerm d j (K.obj k)) (by omega))).toFun
          ((tensorAbMap (abId _) (stalkMap (godTermMap d j (K.d k₁)) x)).toFun ((castTensorStalk x rfl e0).toFun u))) =
        (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj (k + 1 - r)) j.succ) hp)).toFun
          ((castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) j.succ) (by omega))).toFun
            ((tensorAbMap (abId _) (stalkMap (augColMap d j.succ (K.d (p₁ + 1 - r))) x)).toFun u)) := by
      intro p₁ p₂ hp k₁ k₂ ek1 ek2 e0 e1 u
      cases hp; cases ek1; cases ek2
      dsimp only [augColMap]; rw [dif_neg hjs_ne]
      have hj_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (d + 1)) = j :=
        Fin.ext (by simp only [Fin.val_succ]; omega)
      have hgen2 : ∀ (j' : Fin (d + 1)) (ej : j' = j),
          ∀ (S0 S1 K0 K1 K2 A2 : Sheaf X) (dG : SheafHom K0 K1)
          (eb0 : K0 = S0) (eb1 : K1 = S1) (eS0 : S0 = K0)
          (hk : K1 = K2) (hS1' : S1 = A2) (e1' : A2 = K2)
          (v : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb S0.toPresheaf x)).Carrier),
          (castTensorStalk x rfl e1'.symm).toFun ((castTensorStalk x rfl hk).toFun
            ((tensorAbMap (abId _) (stalkMap dG x)).toFun ((castTensorStalk x rfl eS0).toFun v))) =
          (castTensorStalk x rfl hS1').toFun
            ((tensorAbMap (abId _) (stalkMap (castSheafHom eb0 eb1 dG) x)).toFun v) := by
        intro j' ej S0 S1 K0 K1 K2 A2 dG eb0 eb1 eS0 hk hS1' e1' v
        subst ej; cases eb0; cases eb1; cases hk; cases hS1'; rfl
      have hgen2' : ∀ (j' : Fin (d + 1)) (ej : j' = j)
          (eb0 : godTerm d j' (K.obj (p₁ + 1 - r)) = augColObj d (K.obj (p₁ + 1 - r)) j.succ)
          (eb1 : godTerm d j' (K.obj (p₁ + 1 - r + 1)) = augColObj d (K.obj (p₁ + 1 - r + 1)) j.succ),
          (castTensorStalk x rfl e1.symm).toFun ((castTensorStalk x rfl (congrArg (fun k => godTerm d j (K.obj k)) (by omega))).toFun
            ((tensorAbMap (abId _) (stalkMap (godTermMap d j (K.d (p₁ + 1 - r))) x)).toFun ((castTensorStalk x rfl e0).toFun u))) =
          (castTensorStalk x rfl (congrArg (fun k => augColObj d (K.obj k) j.succ) (by omega))).toFun
            ((tensorAbMap (abId _) (stalkMap (castSheafHom eb0 eb1 (godTermMap d j' (K.d (p₁ + 1 - r)))) x)).toFun u) := by
        intro j' ej eb0 eb1; subst j'
        exact hgen2 j rfl _ _ _ _ _ _ (godTermMap d j (K.d (p₁ + 1 - r))) eb0 eb1 e0 _ _ e1 u
      exact hgen2' _ hj_eq _ _
    exact hgen (n - (j.succ.val : Int)) (n + 1 - (j.succ.val : Int)) (by omega)
      (n - r - (j.val : Int)) (n + 1 - r - (j.val : Int))
      (by simp only [Fin.val_succ]; omega) (by simp only [Fin.val_succ]; omega)
      (tenDC_hreq d K n r j) (tenDC_hreq d K (n + 1) r j) ((f j.succ).1 r)
  dsimp only [tenDC_T] at hA_match hKh_match
  by_cases hj0 : j.val = 0
  · rw [dif_pos hj0, dif_pos hj0, hA_match, hKh_match]
    rw [AbGroup.add_comm]
    congr 1
    have hq0_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ :=
      Fin.ext (by simp only [Fin.val_succ]; omega)
    have hgen : ∀ (q' : Fin (d + 1)) (eq' : q' = ⟨0, Nat.zero_lt_succ d⟩)
        (hq's : q'.succ = j.succ) (hp : n - (q'.castSucc.val : Int) = n + 1 - (j.succ.val : Int))
        (e0 : augColObj d (K.obj (n - ((0 : Nat) : Int) + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (n + 1 - r))
        (e1 : augColObj d (K.obj (n + 1 - (j.succ.val : Int) + 1 - r)) j.succ = godTerm d j (K.obj (n + 1 - r - (j.val : Int))))
        (eG : godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj (n + 1 - r)) = godTerm d j (K.obj (n + 1 - r - (j.val : Int)))),
        (castTensorStalk x rfl e1.symm).toFun ((castTensorStalk x rfl eG).toFun
          ((tensorAbMap (abId _) (stalkMap (godAug d (K.obj (n + 1 - r))) x)).toFun ((castTensorStalk x rfl e0).toFun ((f ⟨0, Nat.zero_lt_succ (d + 1)⟩).1 r)))) =
        ((castObj (tenDoubleComplex d A K x) rfl hq's
          (((tenDoubleComplex d A K x).dv (n + 1 - (j.succ.val : Int)) q').toFun
            (castObj (tenDoubleComplex d A K x) hp rfl (f q'.castSucc)))).1 r) := by
      intro q' eq' hq's hp e0 e1 eG
      subst eq'
      have hcast_q : ∀ (r₁ : Fin (d + 2)) (hr1 : (⟨0, Nat.zero_lt_succ d⟩ : Fin (d + 1)).succ = r₁)
          (p₁ p₂ : Int) (ep : p₁ = p₂) (ep2 : p₂ + 1 - r = n + 1 - r)
          (e0' : augColObj d (K.obj (p₁ + 1 - r)) ⟨0, Nat.zero_lt_succ (d + 1)⟩ = K.obj (n + 1 - r))
          (e1' : augColObj d (K.obj (p₂ + 1 - r)) r₁ = godTerm d j (K.obj (n + 1 - r - (j.val : Int))))
          (v : ((tenDoubleComplex d A K x).obj p₁ ⟨0, Nat.zero_lt_succ (d + 1)⟩).Carrier),
          (castTensorStalk x rfl e1'.symm).toFun ((castTensorStalk x rfl eG).toFun
            ((tensorAbMap (abId _) (stalkMap (godAug d (K.obj (n + 1 - r))) x)).toFun ((castTensorStalk x rfl e0').toFun (v.1 r)))) =
          ((castObj (tenDoubleComplex d A K x) rfl hr1
            (((tenDoubleComplex d A K x).dv p₂ ⟨0, Nat.zero_lt_succ d⟩).toFun
              (castObj (tenDoubleComplex d A K x) ep rfl v))).1 r) := by
        intro r₁ hr1 p₁ p₂ ep ep2 e0' e1' v
        subst hr1; subst ep
        dsimp only [tenDoubleComplex, tenDC_dv, castObj, tenDC_T]
        rw [if_pos rfl]
        dsimp only [augColDiff]; rw [dif_pos rfl]
        have hgen2 : ∀ (k : Int) (ek : k = n + 1 - r) (S0 S1 T : Sheaf X)
            (eb0 : K.obj k = S0) (eb1 : godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj k) = S1)
            (eS0 : S0 = K.obj (n + 1 - r)) (eS1 : S1 = T) (eG' : godTerm d ⟨0, Nat.zero_lt_succ d⟩ (K.obj (n + 1 - r)) = T)
            (w : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb S0.toPresheaf x)).Carrier),
            (castTensorStalk x rfl eS1.symm).toFun ((castTensorStalk x rfl eG').toFun
              ((tensorAbMap (abId _) (stalkMap (godAug d (K.obj (n + 1 - r))) x)).toFun ((castTensorStalk x rfl eS0).toFun w))) =
            (tensorAbMap (abId _) (stalkMap (castSheafHom eb0 eb1 (godAug d (K.obj k))) x)).toFun w := by
          intro k ek S0 S1 T eb0 eb1 eS0 eS1 eG' w; subst ek; cases eb0; cases eb1; cases eG'; rfl
        exact hgen2 (p₁ + 1 - r) ep2 _ _ _ _ _ e0' e1' eG (v.1 r)
      exact hcast_q j.succ hq's (n - ((0 : Nat) : Int)) (n + 1 - (j.succ.val : Int)) hp
        (by simp only [Fin.val_succ]; omega) e0 e1 (f ⟨0, Nat.zero_lt_succ (d + 1)⟩)
    exact hgen ⟨j.succ.val - 1, by omega⟩ hq0_eq _ _ (tenDC_h0eq d K n r) (tenDC_hreq d K (n + 1) r j) _
  · rw [dif_neg hj0, dif_neg hj0, AbGroup.zero_add, hA_match, hKh_match]
    rw [← AbGroup.add_assoc]
    congr 1
    let j' : Fin d := ⟨j.val - 1, by omega⟩
    let q' : Fin (d + 1) := ⟨j.succ.val - 1, by omega⟩
    have hq'_ne : q'.val ≠ 0 := by simp only [q', Fin.val_succ]; omega
    have hq'_eq : (⟨q'.val - 1, by omega⟩ : Fin d) = j' := Fin.ext (by simp only [q', j', Fin.val_succ]; omega)
    have hqc_eq : q'.castSucc = j'.castSucc.succ := Fin.ext (by simp only [q', j', Fin.val_castSucc, Fin.val_succ]; omega)
    have hgen : ∀ (p₁ p₂ : Int) (hp : p₁ = p₂) (k₁ k₂ : Int)
        (ek1 : p₁ + 1 - r = k₁) (ek2 : p₂ + 1 - r = k₂) (ek12 : k₁ = k₂)
        (r₁ : Fin (d + 2)) (hq's : q'.succ = r₁)
        (e0 : augColObj d (K.obj (p₁ + 1 - r)) q'.castSucc = godTerm d j'.castSucc (K.obj k₁))
        (e1 : augColObj d (K.obj (p₂ + 1 - r)) r₁ = godTerm d j (K.obj k₂))
        (eT : godTerm d j'.succ (K.obj k₂) = godTerm d j (K.obj k₂))
        (u : ((tenDoubleComplex d A K x).obj p₁ q'.castSucc).Carrier),
        intSignAction (tenDC_T d A K x p₂ r r₁) r
          ((castTensorStalk x rfl e1.symm).toFun ((castTensorStalk x rfl eT).toFun
            ((tensorAbMap (abId _) (stalkMap (godDiff d j' (K.obj k₂)) x)).toFun
              ((castTensorStalk x rfl (congrArg (fun k => godTerm d j'.castSucc (K.obj k)) ek12)).toFun
                ((castTensorStalk x rfl e0).toFun (u.1 r)))))) =
        ((castObj (tenDoubleComplex d A K x) rfl hq's
          (((tenDoubleComplex d A K x).dv p₂ q').toFun
            (castObj (tenDoubleComplex d A K x) hp rfl u))).1 r) := by
      intro p₁ p₂ hp k₁ k₂ ek1 ek2 ek12 r₁ hq's e0 e1 eT u
      subst hp; subst ek1; subst ek2; subst hq's
      dsimp only [tenDoubleComplex, tenDC_dv, castObj, tenDC_T]
      rw [if_neg hq'_ne]
      dsimp only [augColDiff]; rw [dif_neg hq'_ne]
      congr 1
      have hgen2 : ∀ (j'' : Fin d) (ej'' : j'' = j') (S0 S1 T : Sheaf X)
          (eb0 : godTerm d j''.castSucc (K.obj (p₁ + 1 - r)) = S0)
          (eb1 : godTerm d j''.succ (K.obj (p₁ + 1 - r)) = S1)
          (eS0 : S0 = godTerm d j'.castSucc (K.obj (p₁ + 1 - r)))
          (eS1 : S1 = T) (eT' : godTerm d j'.succ (K.obj (p₁ + 1 - r)) = T)
          (w : (tensorAb (stalkAb (A.obj r).toPresheaf x) (stalkAb S0.toPresheaf x)).Carrier),
          (castTensorStalk x rfl eS1.symm).toFun ((castTensorStalk x rfl eT').toFun
            ((tensorAbMap (abId _) (stalkMap (godDiff d j' (K.obj (p₁ + 1 - r))) x)).toFun
              ((castTensorStalk x rfl eS0).toFun w))) =
          (tensorAbMap (abId _) (stalkMap (castSheafHom eb0 eb1 (godDiff d j'' (K.obj (p₁ + 1 - r)))) x)).toFun w := by
        intro j'' ej'' S0 S1 T eb0 eb1 eS0 eS1 eT' w; subst ej''; cases eb0; cases eb1; cases eT'; rfl
      exact hgen2 _ hq'_eq _ _ _ _ _ e0 e1 eT (u.1 r)
    have hf_cast_gen : ∀ (q₁ q₂ : Fin (d + 2)) (eq : q₁ = q₂)
        (e₁ : augColObj d (K.obj (n - (q₁.val : Int) + 1 - r)) q₁ = godTerm d j'.castSucc (K.obj (n - r - (j'.castSucc.val : Int))))
        (e₂ : augColObj d (K.obj (n - (q₂.val : Int) + 1 - r)) q₂ = godTerm d j'.castSucc (K.obj (n - r - (j'.castSucc.val : Int)))),
        (castTensorStalk x rfl e₂).toFun ((f q₂).1 r) = (castTensorStalk x rfl e₁).toFun ((f q₁).1 r) := by
      intro q₁ q₂ eq e₁ e₂; subst eq; rfl
    have hf_cast := hf_cast_gen q'.castSucc j'.castSucc.succ hqc_eq
      (show augColObj d (K.obj (n - (q'.castSucc.val : Int) + 1 - r)) q'.castSucc =
        godTerm d j'.castSucc (K.obj (n - r - (j'.castSucc.val : Int))) by rw [hqc_eq]; exact tenDC_hreq d K n r j'.castSucc)
      (tenDC_hreq d K n r j'.castSucc)
    rw [hf_cast]
    exact hgen (n - (q'.castSucc.val : Int)) (n + 1 - (j.succ.val : Int))
      (by simp only [q', Fin.val_castSucc, Fin.val_succ]; omega)
      (n - r - (j'.castSucc.val : Int)) (n + 1 - r - (j.val : Int))
      (by simp only [q', j', Fin.val_castSucc, Fin.val_succ]; omega)
      (by simp only [Fin.val_succ]; omega)
      (by simp only [Fin.val_castSucc, j']; omega)
      j.succ
      (Fin.ext (by simp only [q', Fin.val_succ]; omega))
      (by rw [hqc_eq]; exact tenDC_hreq d K n r j'.castSucc)
      (tenDC_hreq d K (n + 1) r j)
      (congrArg (fun q => godTerm d q (K.obj (n + 1 - r - (j.val : Int)))) (Fin.ext (by simp only [Fin.val_succ, j']; omega)))
      (f q'.castSucc)

/-- For every sheaf complex `A` and every `K`, `id_A ⊗ godementAug d K : A ⊗ K → A ⊗ res(K)`
    is a quasi-isomorphism. -/
private theorem complexTensorMapRight_godementAug_quasiIso {X : TopSpace} (d : Nat)
    (A K : SheafComplex X) : QuasiIso (complexTensorMapRight A (godementAug d K)) := by
  intro x
  let D := tenDoubleComplex d A K x
  let toF : ∀ n, AbHom ((totComplex D).obj n)
      ((abCone (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x)).obj n) := fun n => {
    toFun f := ((tenIso0 d A K x n).toHom.toFun (f ⟨0, Nat.zero_lt_succ (d + 1)⟩),
                (tenIsoR d A K x n).toHom.toFun (fun j => f j.succ))
    map_add f g := Prod.ext ((tenIso0 d A K x n).toHom.map_add _ _) ((tenIsoR d A K x n).toHom.map_add _ _)
  }
  let invF : ∀ n, AbHom ((abCone (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x)).obj n)
      ((totComplex D).obj n) := fun n => {
    toFun p q :=
      if hq : q.val = 0 then
        have hq0 : q = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hq
        hq0 ▸ ((tenIso0 d A K x n).invHom.toFun p.1)
      else
        let j : Fin (d + 1) := ⟨q.val - 1, by omega⟩
        have hqj : j.succ = q := Fin.ext (by simp only [Fin.val_succ, j]; omega)
        hqj ▸ ((tenIsoR d A K x n).invHom.toFun p.2 j)
    map_add p₁ p₂ := funext fun q => by
      dsimp only [totComplex, finProdAb, abCone, abProd]
      by_cases hq : q.val = 0
      · rw [dif_pos hq, dif_pos hq, dif_pos hq]
        have hq0 : q = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hq
        have hgen : ∀ (q' : Fin (d + 2)) (eq' : q' = ⟨0, Nat.zero_lt_succ (d + 1)⟩)
            (u v : (D.obj (n - ((0 : Nat) : Int)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).Carrier),
            (eq' ▸ ((D.obj (n - ((0 : Nat) : Int)) ⟨0, Nat.zero_lt_succ (d + 1)⟩).add u v) :
              (D.obj (n - (q'.val : Int)) q').Carrier) =
            (D.obj (n - (q'.val : Int)) q').add (eq' ▸ u) (eq' ▸ v) := by intro _ eq' _ _; subst eq'; rfl
        rw [(tenIso0 d A K x n).invHom.map_add]; exact hgen q hq0 _ _
      · rw [dif_neg hq, dif_neg hq, dif_neg hq]
        let j : Fin (d + 1) := ⟨q.val - 1, by omega⟩
        have hqj : j.succ = q := Fin.ext (by simp only [Fin.val_succ, j]; omega)
        have hgen : ∀ (q' : Fin (d + 2)) (eq' : j.succ = q')
            (u v : (D.obj (n - (j.succ.val : Int)) j.succ).Carrier),
            (eq' ▸ ((D.obj (n - (j.succ.val : Int)) j.succ).add u v) :
              (D.obj (n - (q'.val : Int)) q').Carrier) =
            (D.obj (n - (q'.val : Int)) q').add (eq' ▸ u) (eq' ▸ v) := by intro _ eq' _ _; subst eq'; rfl
        have hadd : ((tenIsoR d A K x n).invHom.toFun (((stalkComplex (complexTensor A (godementRes d K)) x).obj n).add p₁.2 p₂.2)) j =
            (D.obj (n - (j.succ.val : Int)) j.succ).add
              (((tenIsoR d A K x n).invHom.toFun p₁.2) j)
              (((tenIsoR d A K x n).invHom.toFun p₂.2) j) :=
          congrFun ((tenIsoR d A K x n).invHom.map_add p₁.2 p₂.2) j
        exact (congrArg (fun t : (D.obj (n - (j.succ.val : Int)) j.succ).Carrier => (hqj ▸ t : (D.obj (n - (q.val : Int)) q).Carrier)) hadd).trans (hgen q hqj _ _)
  }
  have hleft : ∀ n f, (invF n).toFun ((toF n).toFun f) = f := fun n f => funext fun q => by
    dsimp only [toF, invF]
    by_cases hq : q.val = 0
    · rw [dif_pos hq]
      have hq0 : q = ⟨0, Nat.zero_lt_succ (d + 1)⟩ := Fin.ext hq
      rw [(tenIso0 d A K x n).left_inv]
      have hgen : ∀ (q₁ q₂ : Fin (d + 2)) (eq : q₁ = q₂),
          (eq ▸ f q₁ : (D.obj (n - (q₂.val : Int)) q₂).Carrier) = f q₂ := by intro _ _ eq; cases eq; rfl
      exact hgen ⟨0, Nat.zero_lt_succ (d + 1)⟩ q hq0.symm
    · rw [dif_neg hq]
      let j : Fin (d + 1) := ⟨q.val - 1, by omega⟩
      have hqj : j.succ = q := Fin.ext (by simp only [Fin.val_succ, j]; omega)
      have hli := congrFun ((tenIsoR d A K x n).left_inv (fun j' => f j'.succ)) j
      rw [hli]
      have hgen : ∀ (q₁ q₂ : Fin (d + 2)) (eq : q₁ = q₂),
          (eq ▸ f q₁ : (D.obj (n - (q₂.val : Int)) q₂).Carrier) = f q₂ := by intro _ _ eq; cases eq; rfl
      exact hgen j.succ q hqj
  have hright : ∀ n p, (toF n).toFun ((invF n).toFun p) = p := fun n p => Prod.ext
    (by dsimp only [toF, invF]; rw [dif_pos rfl]; exact (tenIso0 d A K x n).right_inv p.1)
    (by
      have hfn : (fun j : Fin (d + 1) => (invF n).toFun p j.succ) = (tenIsoR d A K x n).invHom.toFun p.2 := by
        funext j
        dsimp only [invF]
        rw [dif_neg (by simp only [Fin.val_succ]; omega)]
        have hj_eq : (⟨j.succ.val - 1, by omega⟩ : Fin (d + 1)) = j := Fin.ext (by simp only [Fin.val_succ]; omega)
        have hgen : ∀ (j' : Fin (d + 1)) (ej : j' = j) (h : j'.succ = j.succ),
            (h ▸ ((tenIsoR d A K x n).invHom.toFun p.2 j') : (D.obj (n - (j.succ.val : Int)) j.succ).Carrier) =
            (tenIsoR d A K x n).invHom.toFun p.2 j := by intro _ ej _; subst ej; rfl
        exact hgen _ hj_eq (congrArg Fin.succ hj_eq)
      change (tenIsoR d A K x n).toHom.toFun (fun j => (invF n).toFun p j.succ) = p.2
      rw [hfn]
      exact (tenIsoR d A K x n).right_inv p.2)
  have hcomm_to : ∀ n,
      abComp ((abCone (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x)).d n) (toF n) =
      abComp (toF (n + 1)) ((totComplex D).d n) := fun n => abHom_ext fun f => Prod.ext
    (tenIso_comm_fst d A K x n f)
    (tenIso_comm_snd d A K x n f)
  let toM : AbComplexMor (totComplex D)
      (abCone (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x)) := ⟨toF, hcomm_to⟩
  let invM : AbComplexMor (abCone (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x))
      (totComplex D) := {
    f := invF
    comm n := abHom_ext fun p => by
      dsimp only [abComp]
      have h1 := hleft (n + 1) (((totComplex D).d n).toFun ((invF n).toFun p))
      have h2 := congrArg (fun m => m.toFun ((invF n).toFun p)) (hcomm_to n)
      dsimp only [abComp] at h2
      rw [hright n p] at h2
      rw [← h1, ← h2]
  }
  let iso : AbComplexIso (totComplex D)
      (abCone (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x)) :=
    ⟨toM, invM, hleft, hright⟩
  exact (abComplexQuasiIso_iff_cone_acyclic (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x)).mpr
    (abComplexAcyclic_of_iso iso (tenDoubleComplex_acyclic d A K x))

private theorem godementRes_kflat {X : TopSpace} (d : Nat) (K : SheafComplex X)
    (hK : KFlat K) : KFlat (godementRes d K) := fun A hA x =>
  abComplexAcyclic_of_quasiIso_left
    (stalkComplexMor (complexTensorMapRight A (godementAug d K)) x)
    (complexTensorMapRight_godementAug_quasiIso d A K x)
    (hK A hA x)

end

end OMA.P_mo_281744

theorem OMA.solution : type_of% @OMA.S_mo_281744.main := by
  intro X d hd
  exact ⟨OMA.P_mo_281744.godementRes d,
    fun φ => OMA.P_mo_281744.godementResMap d φ,
    OMA.P_mo_281744.godementAug d,
    fun _ _ φ n => OMA.P_mo_281744.godementAug_nat d φ n,
    OMA.P_mo_281744.godementAug_quasiIso d,
    OMA.P_mo_281744.godementRes_kflabby hd,
    OMA.P_mo_281744.flabby_quasiIso_sections_quasiIso hd,
    OMA.P_mo_281744.complexTensorMapRight_godementAug_quasiIso d,
    fun K hK => ⟨OMA.P_mo_281744.godementRes_kflabby hd K, OMA.P_mo_281744.godementRes_kflat d K hK⟩,
    fun K htf n => ⟨OMA.P_mo_281744.godementRes_obj_flabby hd K n,
      OMA.P_mo_281744.godementRes_obj_stalkTorsionFree d K htf n⟩⟩
