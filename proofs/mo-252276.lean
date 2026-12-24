import OMAStatements.S_mo_252276

namespace Mo252276Proof

open OMA.S_mo_252276

/-! ## Section 1: Abelian Group Helpers & Five Lemma (Part 1) -/

theorem ab_add_right_neg (A : AbGroup) (x : A.Carrier) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

theorem ab_eq_of_sub_eq_zero (A : AbGroup) {x y : A.Carrier}
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  calc x = A.add x A.zero := (A.add_zero x).symm
    _ = A.add x (A.add (A.neg y) y) := by rw [A.add_left_neg]
    _ = A.add (A.add x (A.neg y)) y := (A.add_assoc x (A.neg y) y).symm
    _ = A.add A.zero y := by rw [h]
    _ = y := A.zero_add y

theorem ab_inj_of_ker_zero {A B : AbGroup} (f : AbHom A B)
    (hker : ∀ x, f.fn x = B.zero → x = A.zero) : IsInjective f := by
  intro x y hxy
  apply ab_eq_of_sub_eq_zero A
  apply hker
  rw [f.map_add, f.map_neg, hxy, ab_add_right_neg]

theorem five_lemma {A1 A2 A3 A4 A5 B1 B2 B3 B4 B5 : AbGroup}
    (f1 : AbHom A1 A2) (f2 : AbHom A2 A3) (f3 : AbHom A3 A4) (f4 : AbHom A4 A5)
    (g1 : AbHom B1 B2) (g2 : AbHom B2 B3) (g3 : AbHom B3 B4) (g4 : AbHom B4 B5)
    (φ1 : AbHom A1 B1) (φ2 : AbHom A2 B2) (φ3 : AbHom A3 B3)
    (φ4 : AbHom A4 B4) (φ5 : AbHom A5 B5)
    (hef1 : ExactAt f1 f2) (hef2 : ExactAt f2 f3) (hef3 : ExactAt f3 f4)
    (heg1 : ExactAt g1 g2) (heg2 : ExactAt g2 g3) (heg3 : ExactAt g3 g4)
    (hc1 : ∀ x, φ2.fn (f1.fn x) = g1.fn (φ1.fn x))
    (hc2 : ∀ x, φ3.fn (f2.fn x) = g2.fn (φ2.fn x))
    (hc3 : ∀ x, φ4.fn (f3.fn x) = g3.fn (φ3.fn x))
    (hc4 : ∀ x, φ5.fn (f4.fn x) = g4.fn (φ4.fn x))
    (h1 : IsSurjective φ1) (h2 : IsIso φ2) (h4 : IsIso φ4) (h5 : IsInjective φ5) :
    IsIso φ3 := by
  constructor
  · -- Injectivity of φ3
    apply ab_inj_of_ker_zero φ3
    intro a3 hφ3
    have hφ4 : φ4.fn (f3.fn a3) = B4.zero := by
      rw [hc3, hφ3, g3.map_zero]
    have hf3 : f3.fn a3 = A4.zero := h4.1 _ _ (hφ4.trans φ4.map_zero.symm)
    rcases (hef2 a3).mp hf3 with ⟨a2, ha2⟩
    have hg2 : g2.fn (φ2.fn a2) = B3.zero := by
      rw [← hc2, ha2, hφ3]
    rcases (heg1 (φ2.fn a2)).mp hg2 with ⟨b1, hb1⟩
    rcases h1 b1 with ⟨a1, ha1⟩
    have hφ2 : φ2.fn (f1.fn a1) = φ2.fn a2 := by
      rw [hc1, ha1, hb1]
    have hf1 : f1.fn a1 = a2 := h2.1 _ _ hφ2
    have hzero : f2.fn a2 = A3.zero := (hef1 a2).mpr ⟨a1, hf1⟩
    rw [← ha2, hzero]
  · -- Surjectivity of φ3
    intro b3
    rcases h4.2 (g3.fn b3) with ⟨a4, ha4⟩
    have hφ5 : φ5.fn (f4.fn a4) = B5.zero := by
      rw [hc4, ha4, (heg3 (g3.fn b3)).mpr ⟨b3, rfl⟩]
    have hf4 : f4.fn a4 = A5.zero := h5 _ _ (hφ5.trans φ5.map_zero.symm)
    rcases (hef3 a4).mp hf4 with ⟨a3, ha3⟩
    have hg3_diff : g3.fn (B3.add b3 (B3.neg (φ3.fn a3))) = B4.zero := by
      rw [g3.map_add, g3.map_neg, ← hc3, ha3, ha4, ab_add_right_neg]
    rcases (heg2 _).mp hg3_diff with ⟨b2, hb2⟩
    rcases h2.2 b2 with ⟨a2, ha2⟩
    refine ⟨A3.add a3 (f2.fn a2), ?_⟩
    rw [φ3.map_add, hc2, ha2, hb2, B3.add_comm (φ3.fn a3), B3.add_assoc, B3.add_left_neg, B3.add_zero]

/-! ## Section 2: Davis-Lück Comparison on Proper Finite `G`-CW-Complexes (Part 2) -/

theorem exactAt_castRight {A B₁ B₂ C : AbGroup} (h : B₁ = B₂)
    (f : AbHom A B₁) (g : AbHom B₂ C) (he : ExactAt f (h.symm ▸ g)) :
    ExactAt (h ▸ f : AbHom A B₂) g := by
  subst h; exact he

theorem part2_comparison (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F)
    (horbit : ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) :
    ∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n) := by
  intro X
  induction X with
  | empty =>
    intro n
    refine ⟨fun x y _ => (E.empty_zero n x).trans (E.empty_zero n y).symm, fun y => ?_⟩
    exact ⟨(E.H ProperFinGCW.empty n).zero, (F.empty_zero n _).trans (F.empty_zero n y).symm⟩
  | attachCell X d H_sub ih =>
    intro n
    have hn : (n + 1) - 1 = n := Int.add_sub_cancel n 1
    have hE_eq : E.H X ((n + 1) - 1) = E.H X n := congrArg (E.H X) hn
    have hF_eq : F.H X ((n + 1) - 1) = F.H X n := congrArg (F.H X) hn
    let eBdryTop : AbHom (E.orbitH H_sub (n + 1 - (d : Int))) (E.H X n) :=
      hE_eq ▸ E.bdry X d H_sub (n + 1)
    let fBdryTop : AbHom (F.orbitH H_sub (n + 1 - (d : Int))) (F.H X n) :=
      hF_eq ▸ F.bdry X d H_sub (n + 1)
    have hexE1 : ExactAt eBdryTop (E.incl X d H_sub n) := by
      have haux : ∀ (m : Int) (hm : (n + 1) - 1 = m),
          ExactAt (congrArg (E.H X) hm ▸ E.bdry X d H_sub (n + 1) : AbHom (E.orbitH H_sub (n + 1 - (d : Int))) (E.H X m))
            (E.incl X d H_sub m) := by
        intro m hm; subst hm; exact E.exact_at_base X d H_sub (n + 1)
      exact haux n hn
    have hexF1 : ExactAt fBdryTop (F.incl X d H_sub n) := by
      have haux : ∀ (m : Int) (hm : (n + 1) - 1 = m),
          ExactAt (congrArg (F.H X) hm ▸ F.bdry X d H_sub (n + 1) : AbHom (F.orbitH H_sub (n + 1 - (d : Int))) (F.H X m))
            (F.incl X d H_sub m) := by
        intro m hm; subst hm; exact F.exact_at_base X d H_sub (n + 1)
      exact haux n hn
    have hcomm1 : ∀ x, (τ.atObj X n).fn (eBdryTop.fn x) =
        fBdryTop.fn ((τ.atOrbit H_sub (n + 1 - (d : Int))).fn x) := by
      have haux : ∀ (m : Int) (hm : (n + 1) - 1 = m) (x : (E.orbitH H_sub (n + 1 - (d : Int))).Carrier),
          (τ.atObj X m).fn ((congrArg (E.H X) hm ▸ E.bdry X d H_sub (n + 1) : AbHom _ (E.H X m)).fn x) =
          (congrArg (F.H X) hm ▸ F.bdry X d H_sub (n + 1) : AbHom _ (F.H X m)).fn ((τ.atOrbit H_sub (n + 1 - (d : Int))).fn x) := by
        intro m hm x; subst hm; exact τ.comm_bdry X d H_sub (n + 1) x
      exact haux n hn
    exact five_lemma
      eBdryTop (E.incl X d H_sub n) (E.quot X d H_sub n) (E.bdry X d H_sub n)
      fBdryTop (F.incl X d H_sub n) (F.quot X d H_sub n) (F.bdry X d H_sub n)
      (τ.atOrbit H_sub (n + 1 - (d : Int)))
      (τ.atObj X n)
      (τ.atObj (ProperFinGCW.attachCell X d H_sub) n)
      (τ.atOrbit H_sub (n - (d : Int)))
      (τ.atObj X (n - 1))
      hexE1 (E.exact_at_attach X d H_sub n) (E.exact_at_orbit X d H_sub n)
      hexF1 (F.exact_at_attach X d H_sub n) (F.exact_at_orbit X d H_sub n)
      hcomm1
      (τ.comm_incl X d H_sub n)
      (τ.comm_quot X d H_sub n)
      (τ.comm_bdry X d H_sub n)
      (horbit H_sub (n + 1 - (d : Int))).2
      (ih n)
      (horbit H_sub (n - (d : Int)))
      (ih (n - 1)).1

/-! ## Section 3: Directed Colimit Extension (Part 3) -/

theorem colimRel_refl {D : DirectedIndex} (S : DirectSystem D)
    (p : Sigma (fun i => (S.A i).Carrier)) : ColimRel S p p :=
  ⟨p.1, D.le_refl p.1, D.le_refl p.1, rfl⟩

theorem colimRel_symm {D : DirectedIndex} (S : DirectSystem D)
    {p q : Sigma (fun i => (S.A i).Carrier)} (h : ColimRel S p q) : ColimRel S q p := by
  rcases h with ⟨k, hik, hjk, heq⟩
  exact ⟨k, hjk, hik, heq.symm⟩

theorem colimRel_trans {D : DirectedIndex} (S : DirectSystem D)
    {p q r : Sigma (fun i => (S.A i).Carrier)}
    (h1 : ColimRel S p q) (h2 : ColimRel S q r) : ColimRel S p r := by
  rcases h1 with ⟨k1, hp1, hq1, heq1⟩
  rcases h2 with ⟨k2, hq2, hr2, heq2⟩
  let k := D.join k1 k2
  have hk1 : D.le k1 k := D.le_join_left k1 k2
  have hk2 : D.le k2 k := D.le_join_right k1 k2
  refine ⟨k, D.le_trans hp1 hk1, D.le_trans hr2 hk2, ?_⟩
  rw [← S.map_comp hp1 hk1, heq1, S.map_comp hq1 hk1,
      ← S.map_comp hq2 hk2, heq2, S.map_comp hr2 hk2]

theorem colimRel_of_quot_eq {D : DirectedIndex} (S : DirectSystem D)
    {p q : Sigma (fun i => (S.A i).Carrier)}
    (h : Quot.mk (ColimRel S) p = Quot.mk (ColimRel S) q) : ColimRel S p q := by
  let P : ColimCarrier S → Prop :=
    Quot.lift (fun r => ColimRel S p r) (fun _ _ hrel =>
      propext ⟨fun h1 => colimRel_trans S h1 hrel, fun h2 => colimRel_trans S h2 (colimRel_symm S hrel)⟩)
  have hp : P (Quot.mk (ColimRel S) p) := colimRel_refl S p
  rw [h] at hp
  exact hp

theorem isIso_of_eq {A₁ A₂ B₁ B₂ : AbGroup} (hA : A₁ = A₂) (hB : B₁ = B₂)
    (f : AbHom A₁ B₁) (g : AbHom A₂ B₂)
    (hfg : ∀ x, (hB ▸ f.fn x : B₂.Carrier) = g.fn (hA ▸ x)) (hg : IsIso g) : IsIso f := by
  subst hA; subst hB
  constructor
  · intro x y hxy
    apply hg.1
    rw [← hfg x, ← hfg y, hxy]
  · intro y
    rcases hg.2 y with ⟨x, hx⟩
    exact ⟨x, (hfg x).trans hx⟩

theorem part3_colim (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F)
    (D : DirectedIndex) (n : Int) (sys : ProperGCWColimData τ D n)
    (horbit : ∀ (H_sub : FinSubgroup G) (k : Int), IsIso (τ.atOrbit H_sub k)) :
    (∀ x y, colimMapFn sys.mor x = colimMapFn sys.mor y → x = y) ∧
    (∀ y, ∃ x, colimMapFn sys.mor x = y) := by
  have hiso_idx : ∀ i : D.Idx, IsIso (sys.mor.atIdx i) := fun i =>
    isIso_of_eq (sys.objE i) (sys.objF i) (sys.mor.atIdx i) (τ.atObj (sys.sub i) n)
      (sys.mor_eq i) (part2_comparison G E F τ horbit (sys.sub i) n)
  constructor
  · intro x y hxy
    induction x using Quot.ind with | _ p =>
    induction y using Quot.ind with | _ q =>
    have hrel := colimRel_of_quot_eq sys.sysF hxy
    rcases hrel with ⟨k, hik, hjk, heq⟩
    rw [← sys.mor.comm hik p.2, ← sys.mor.comm hjk q.2] at heq
    have hpre := (hiso_idx k).1 _ _ heq
    exact Quot.sound ⟨k, hik, hjk, hpre⟩
  · intro y
    induction y using Quot.ind with | _ q =>
    rcases (hiso_idx q.1).2 q.2 with ⟨x, hx⟩
    exact ⟨Quot.mk (ColimRel sys.sysE) ⟨q.1, x⟩, by
      change Quot.mk (ColimRel sys.sysF) ⟨q.1, (sys.mor.atIdx q.1).fn x⟩ = Quot.mk (ColimRel sys.sysF) q
      rw [hx]⟩

/-! ## Section 4: Concrete Bott-Periodic `Z/2` Realization & Necessity (Part 4) -/

abbrev unitAbGroup : AbGroup where
  Carrier := Unit
  zero := ()
  add _ _ := ()
  neg _ := ()
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_zero _ := rfl
  add_left_neg _ := rfl
  add_comm _ _ := rfl

abbrev prodAbGroup (A B : AbGroup) : AbGroup where
  Carrier := A.Carrier × B.Carrier
  zero := (A.zero, B.zero)
  add x y := (A.add x.1 y.1, B.add x.2 y.2)
  neg x := (A.neg x.1, B.neg x.2)
  add_assoc x y z := Prod.ext (A.add_assoc x.1 y.1 z.1) (B.add_assoc x.2 y.2 z.2)
  zero_add x := Prod.ext (A.zero_add x.1) (B.zero_add x.2)
  add_zero x := Prod.ext (A.add_zero x.1) (B.add_zero x.2)
  add_left_neg x := Prod.ext (A.add_left_neg x.1) (B.add_left_neg x.2)
  add_comm x y := Prod.ext (A.add_comm x.1 y.1) (B.add_comm x.2 y.2)

def abHomId (A : AbGroup) : AbHom A A where
  fn := id
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

def abHomZero (A B : AbGroup) : AbHom A B where
  fn _ := B.zero
  map_zero := rfl
  map_add _ _ := (B.add_zero B.zero).symm
  map_neg _ := by
    have h : B.add B.zero (B.neg B.zero) = B.zero := ab_add_right_neg B B.zero
    rw [B.zero_add] at h
    exact h.symm

def abHomDouble (A : AbGroup) : AbHom A A where
  fn x := A.add x x
  map_zero := A.add_zero A.zero
  map_add x y := by
    rw [A.add_assoc, ← A.add_assoc y x, A.add_comm y x, A.add_assoc, ← A.add_assoc]
  map_neg x := by
    apply ab_eq_of_sub_eq_zero A
    have hneg : A.neg (A.neg (A.add x x)) = A.add x x := by
      apply ab_eq_of_sub_eq_zero A
      rw [A.add_left_neg]
    rw [hneg, A.add_assoc, ← A.add_assoc (A.neg x) x, A.add_left_neg, A.zero_add, A.add_left_neg]

noncomputable def z2OrbitH (H_sub : FinSubgroup z2Group) (k : Int) : AbGroup :=
  if k % 2 = 0 then
    @ite _ (H_sub.mem true) (Classical.propDecidable _) intProdAbGroup intAbGroup
  else
    unitAbGroup

noncomputable def z2CellH : ProperFinGCW z2Group → Int → AbGroup
  | .empty, _ => unitAbGroup
  | .attachCell X d H_sub, n => prodAbGroup (z2CellH X n) (z2OrbitH H_sub (n - (d : Int)))

noncomputable def z2Theory : EquivHomologyTheory z2Group where
  H := z2CellH
  orbitH := z2OrbitH
  empty_zero := fun _ x => by cases x; rfl
  incl := fun X d H_sub n =>
    { fn := fun x => (x, (z2OrbitH H_sub (n - (d : Int))).zero)
      map_zero := rfl
      map_add := fun _ _ => Prod.ext rfl ((z2OrbitH H_sub (n - (d : Int))).add_zero _).symm
      map_neg := fun _ => Prod.ext rfl (by
        have h := ab_add_right_neg (z2OrbitH H_sub (n - (d : Int))) (z2OrbitH H_sub (n - (d : Int))).zero
        rw [(z2OrbitH H_sub (n - (d : Int))).zero_add] at h
        exact h.symm) }
  quot := fun X d H_sub n =>
    { fn := Prod.snd
      map_zero := rfl
      map_add := fun _ _ => rfl
      map_neg := fun _ => rfl }
  bdry := fun X d H_sub n => abHomZero _ _
  exact_at_attach := fun X d H_sub n ⟨a, b⟩ => by
    constructor
    · intro hb; exact ⟨a, Prod.ext rfl hb.symm⟩
    · rintro ⟨a', ha'⟩; exact (congrArg Prod.snd ha').symm
  exact_at_orbit := fun X d H_sub n b => by
    exact ⟨fun _ => ⟨((z2CellH X n).zero, b), rfl⟩, fun _ => rfl⟩
  exact_at_base := fun X d H_sub n a => by
    constructor
    · intro h
      have ha : a = (z2CellH X (n - 1)).zero := congrArg Prod.fst h
      exact ⟨(z2OrbitH H_sub (n - (d : Int))).zero, ha.symm⟩
    · rintro ⟨_, ha⟩
      exact Prod.ext ha.symm rfl

noncomputable def z2IdNatTrans : HomologyNatTrans z2Theory z2Theory where
  atObj := fun X n => abHomId (z2Theory.H X n)
  atOrbit := fun H_sub k => abHomId (z2Theory.orbitH H_sub k)
  comm_incl := fun _ _ _ _ _ => rfl
  comm_quot := fun _ _ _ _ _ => rfl
  comm_bdry := fun _ _ _ _ _ => rfl

noncomputable def z2DoubleNatTrans : HomologyNatTrans z2Theory z2Theory where
  atObj := fun X n => abHomDouble (z2Theory.H X n)
  atOrbit := fun H_sub k => abHomDouble (z2Theory.orbitH H_sub k)
  comm_incl := fun X d H_sub n _ =>
    Prod.ext rfl ((z2OrbitH H_sub (n - (d : Int))).add_zero _)
  comm_quot := fun _ _ _ _ _ => rfl
  comm_bdry := fun X d H_sub n _ => (z2Theory.H X (n - 1)).add_zero _

def abHomOfEq {A B : AbGroup} (h : A = B) : AbHom A B := h ▸ abHomId A

theorem isIso_abHomOfEq {A B : AbGroup} (h : A = B) : IsIso (abHomOfEq h) := by
  subst h; exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩

theorem not_double_surj_intProd {A : AbGroup} (h : A = intProdAbGroup)
    (hsurj : ∀ y : A.Carrier, ∃ x : A.Carrier, A.add x x = y) : False := by
  subst h
  rcases hsurj ((1 : Int), (0 : Int)) with ⟨⟨b1, _⟩, hb⟩
  have h1 : b1 + b1 = (1 : Int) := congrArg Prod.fst hb
  omega

theorem part4a :
    ∃ (E F : EquivHomologyTheory z2Group) (τ : HomologyNatTrans E F),
      (∃ i0 : AbHom (E.orbitH z2TrivialSubgroup 0) intAbGroup, IsIso i0) ∧
      (∃ i2 : AbHom (E.orbitH z2FullSubgroup 0) intProdAbGroup, IsIso i2) ∧
      (∀ x : (E.orbitH z2FullSubgroup 1).Carrier, x = (E.orbitH z2FullSubgroup 1).zero) ∧
      (∀ (H_sub : FinSubgroup z2Group) (k : Int), IsIso (τ.atOrbit H_sub k)) ∧
      (∃ σ : HomologyNatTrans E E,
        ¬ IsIso (σ.atObj (ProperFinGCW.attachCell ProperFinGCW.empty 0 z2FullSubgroup) 0)) := by
  refine ⟨z2Theory, z2Theory, z2IdNatTrans, ?_, ?_, ?_, ?_, ?_⟩
  · have htriv : z2OrbitH z2TrivialSubgroup 0 = intAbGroup := by
      dsimp only [z2OrbitH]
      rw [if_pos (by decide : (0 : Int) % 2 = 0), if_neg (fun h => Bool.noConfusion h)]
    exact ⟨abHomOfEq htriv, isIso_abHomOfEq htriv⟩
  · have hfull : z2OrbitH z2FullSubgroup 0 = intProdAbGroup := by
      dsimp only [z2OrbitH]
      rw [if_pos (by decide : (0 : Int) % 2 = 0), if_pos trivial]
    exact ⟨abHomOfEq hfull, isIso_abHomOfEq hfull⟩
  · have h1 : z2OrbitH z2FullSubgroup 1 = unitAbGroup := by
      dsimp only [z2OrbitH]
      rw [if_neg (by decide)]
    change ∀ x : (z2OrbitH z2FullSubgroup 1).Carrier, x = (z2OrbitH z2FullSubgroup 1).zero
    rw [h1]
    intro x; cases x; rfl
  · intro H_sub k
    exact ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
  · refine ⟨z2DoubleNatTrans, fun hiso => ?_⟩
    have hfull : z2OrbitH z2FullSubgroup (0 - ((0 : Nat) : Int)) = intProdAbGroup := by
      dsimp only [z2OrbitH]
      rw [if_pos (by decide : (0 - ((0 : Nat) : Int)) % 2 = 0), if_pos trivial]
    refine not_double_surj_intProd hfull fun y => ?_
    rcases hiso.2 ((), y) with ⟨⟨_, b⟩, hb⟩
    exact ⟨b, congrArg Prod.snd hb⟩

theorem part4b (G : DiscGroup) (E F : EquivHomologyTheory G) (τ : HomologyNatTrans E F)
    (hobj : ∀ (X : ProperFinGCW G) (n : Int), IsIso (τ.atObj X n))
    (H_sub : FinSubgroup G) (k : Int) :
    IsIso (τ.atOrbit H_sub k) := by
  let X := ProperFinGCW.attachCell ProperFinGCW.empty 0 H_sub
  have hk : k - ((0 : Nat) : Int) = k := Int.sub_zero k
  have hqE_inj : IsInjective (E.quot ProperFinGCW.empty 0 H_sub k) := by
    apply ab_inj_of_ker_zero
    intro x hx
    rcases (E.exact_at_attach ProperFinGCW.empty 0 H_sub k x).mp hx with ⟨a, ha⟩
    rw [← ha, E.empty_zero k a, (E.incl ProperFinGCW.empty 0 H_sub k).map_zero]
  have hqE_surj : IsSurjective (E.quot ProperFinGCW.empty 0 H_sub k) := fun y =>
    (E.exact_at_orbit ProperFinGCW.empty 0 H_sub k y).mp (E.empty_zero (k - 1) _)
  have hqF_inj : IsInjective (F.quot ProperFinGCW.empty 0 H_sub k) := by
    apply ab_inj_of_ker_zero
    intro x hx
    rcases (F.exact_at_attach ProperFinGCW.empty 0 H_sub k x).mp hx with ⟨a, ha⟩
    rw [← ha, F.empty_zero k a, (F.incl ProperFinGCW.empty 0 H_sub k).map_zero]
  have hqF_surj : IsSurjective (F.quot ProperFinGCW.empty 0 H_sub k) := fun y =>
    (F.exact_at_orbit ProperFinGCW.empty 0 H_sub k y).mp (F.empty_zero (k - 1) _)
  have hτX := hobj X k
  have hiso0 : IsIso (τ.atOrbit H_sub (k - ((0 : Nat) : Int))) := by
    constructor
    · intro x y hxy
      rcases hqE_surj x with ⟨a, rfl⟩
      rcases hqE_surj y with ⟨b, rfl⟩
      rw [τ.comm_quot, τ.comm_quot] at hxy
      have hab : a = b := hτX.1 _ _ (hqF_inj _ _ hxy)
      rw [hab]
    · intro y
      rcases hqF_surj y with ⟨b, rfl⟩
      rcases hτX.2 b with ⟨a, rfl⟩
      exact ⟨(E.quot ProperFinGCW.empty 0 H_sub k).fn a, τ.comm_quot ProperFinGCW.empty 0 H_sub k a⟩
  rw [← hk]
  exact hiso0

end Mo252276Proof

theorem OMA.solution : type_of% @OMA.S_mo_252276.main :=
  ⟨fun f1 f2 f3 f4 g1 g2 g3 g4 φ1 φ2 φ3 φ4 φ5 =>
      Mo252276Proof.five_lemma f1 f2 f3 f4 g1 g2 g3 g4 φ1 φ2 φ3 φ4 φ5,
   Mo252276Proof.part2_comparison,
   Mo252276Proof.part3_colim,
   ⟨Mo252276Proof.part4a, Mo252276Proof.part4b⟩⟩
