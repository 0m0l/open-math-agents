import OMAStatements.S_mo_410587
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Int.Interval

namespace OMA.S_mo_410587

-- ============================================================================
-- Section 1: Basic Grp, GrpHom, GModule, GModHom lemmas
-- ============================================================================

private lemma Grp.mul_inv_cancel (G : Grp) (a : G.Carrier) : G.mul a (G.inv a) = G.one := by
  have h1 : G.mul (G.inv (G.inv a)) (G.inv a) = G.one := G.inv_mul_cancel (G.inv a)
  calc G.mul a (G.inv a)
      = G.mul G.one (G.mul a (G.inv a)) := (G.one_mul _).symm
  _ = G.mul (G.mul (G.inv (G.inv a)) (G.inv a)) (G.mul a (G.inv a)) := by rw [h1]
  _ = G.mul (G.inv (G.inv a)) (G.mul (G.mul (G.inv a) a) (G.inv a)) := by
        rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a (G.inv a)]
  _ = G.mul (G.inv (G.inv a)) (G.inv a) := by rw [G.inv_mul_cancel, G.one_mul]
  _ = G.one := h1

private lemma Grp.inv_one (G : Grp) : G.inv G.one = G.one := by
  have := G.inv_mul_cancel G.one
  rw [G.mul_one] at this
  exact this

private lemma Grp.inv_mul (G : Grp) (a b : G.Carrier) :
    G.inv (G.mul a b) = G.mul (G.inv b) (G.inv a) := by
  have h1 : G.mul (G.mul (G.inv b) (G.inv a)) (G.mul a b) = G.one := by
    rw [G.mul_assoc, ← G.mul_assoc (G.inv a) a b, G.inv_mul_cancel, G.one_mul, G.inv_mul_cancel]
  calc G.inv (G.mul a b)
      = G.mul (G.inv (G.mul a b)) G.one := (G.mul_one _).symm
  _ = G.mul (G.inv (G.mul a b)) (G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a))) := by
        have h2 : G.mul (G.mul a b) (G.mul (G.inv b) (G.inv a)) = G.one := by
          rw [G.mul_assoc, ← G.mul_assoc b (G.inv b), G.mul_inv_cancel, G.one_mul, G.mul_inv_cancel]
        rw [h2]
  _ = G.mul (G.mul (G.inv (G.mul a b)) (G.mul a b)) (G.mul (G.inv b) (G.inv a)) := (G.mul_assoc _ _ _).symm
  _ = G.mul (G.inv b) (G.inv a) := by rw [G.inv_mul_cancel, G.one_mul]

private lemma GrpHom.map_one {G H : Grp} (f : GrpHom G H) : f.toFun G.one = H.one := by
  have h1 : f.toFun (G.mul G.one G.one) = H.mul (f.toFun G.one) (f.toFun G.one) := f.map_mul _ _
  rw [G.one_mul] at h1
  have h2 := congrArg (H.mul (H.inv (f.toFun G.one))) h1
  rw [← H.mul_assoc, H.inv_mul_cancel, H.one_mul] at h2
  exact h2.symm

private lemma GrpHom.map_inv {G H : Grp} (f : GrpHom G H) (a : G.Carrier) :
    f.toFun (G.inv a) = H.inv (f.toFun a) := by
  have h1 : H.mul (f.toFun (G.inv a)) (f.toFun a) = H.one := by
    rw [← f.map_mul, G.inv_mul_cancel, f.map_one]
  calc f.toFun (G.inv a)
      = H.mul (f.toFun (G.inv a)) H.one := (H.mul_one _).symm
  _ = H.mul (f.toFun (G.inv a)) (H.mul (f.toFun a) (H.inv (f.toFun a))) := by rw [H.mul_inv_cancel]
  _ = H.mul (H.mul (f.toFun (G.inv a)) (f.toFun a)) (H.inv (f.toFun a)) := (H.mul_assoc _ _ _).symm
  _ = H.inv (f.toFun a) := by rw [h1, H.one_mul]

private lemma GModule.add_zero {G : Grp} (M : GModule G) (x : M.Carrier) :
    M.add x M.zero = x := (M.add_comm x M.zero).trans (M.zero_add x)

private lemma GModule.add_neg_cancel {G : Grp} (M : GModule G) (x : M.Carrier) :
    M.add x (M.neg x) = M.zero := (M.add_comm x (M.neg x)).trans (M.neg_add_cancel x)

private lemma GModule.add_left_cancel {G : Grp} (M : GModule G) {a b c : M.Carrier}
    (h : M.add a b = M.add a c) : b = c := by
  have h1 := congrArg (M.add (M.neg a)) h
  rw [← M.add_assoc, ← M.add_assoc, M.neg_add_cancel, M.zero_add, M.zero_add] at h1
  exact h1

private lemma GModule.neg_neg {G : Grp} (M : GModule G) (x : M.Carrier) :
    M.neg (M.neg x) = x := by
  apply M.add_left_cancel (a := M.neg x)
  rw [M.add_neg_cancel, M.neg_add_cancel]

private lemma GModule.neg_zero {G : Grp} (M : GModule G) : M.neg M.zero = M.zero := by
  apply M.add_left_cancel (a := M.zero)
  rw [M.add_neg_cancel, M.zero_add]

private lemma GModule.neg_add {G : Grp} (M : GModule G) (x y : M.Carrier) :
    M.neg (M.add x y) = M.add (M.neg x) (M.neg y) := by
  apply M.add_left_cancel (a := M.add x y)
  rw [M.add_neg_cancel]
  calc M.zero = M.add M.zero M.zero := (M.zero_add M.zero).symm
  _ = M.add (M.add x (M.neg x)) (M.add y (M.neg y)) := by rw [M.add_neg_cancel, M.add_neg_cancel]
  _ = M.add (M.add x y) (M.add (M.neg x) (M.neg y)) := by
        rw [M.add_assoc, ← M.add_assoc (M.neg x) y, M.add_comm (M.neg x) y,
            M.add_assoc y (M.neg x), ← M.add_assoc x y]

private lemma GModule.act_zero {G : Grp} (M : GModule G) (g : G.Carrier) :
    M.act g M.zero = M.zero := by
  apply M.add_left_cancel (a := M.act g M.zero)
  rw [← M.act_add, M.zero_add, M.add_zero]

private lemma GModule.act_neg {G : Grp} (M : GModule G) (g : G.Carrier) (x : M.Carrier) :
    M.act g (M.neg x) = M.neg (M.act g x) := by
  apply M.add_left_cancel (a := M.act g x)
  rw [← M.act_add, M.add_neg_cancel, M.act_zero, M.add_neg_cancel]

private lemma GModHom.map_zero {G : Grp} {M N : GModule G} (f : GModHom M N) :
    f.toFun M.zero = N.zero := by
  apply N.add_left_cancel (a := f.toFun M.zero)
  rw [← f.map_add, M.zero_add, N.add_zero]

private lemma GModHom.map_neg {G : Grp} {M N : GModule G} (f : GModHom M N) (x : M.Carrier) :
    f.toFun (M.neg x) = N.neg (f.toFun x) := by
  apply N.add_left_cancel (a := f.toFun x)
  rw [← f.map_add, M.add_neg_cancel, f.map_zero, N.add_neg_cancel]

private def GModHom.id {G : Grp} (M : GModule G) : GModHom M M where
  toFun x := x
  map_add _ _ := rfl
  map_act _ _ := rfl

private abbrev GModHom.comp {G : Grp} {A B C : GModule G}
    (g : GModHom B C) (f : GModHom A B) : GModHom A C where
  toFun x := g.toFun (f.toFun x)
  map_add x y := by rw [f.map_add, g.map_add]
  map_act a x := by rw [f.map_act, g.map_act]

private def GModHom.zero {G : Grp} (M N : GModule G) : GModHom M N where
  toFun _ := N.zero
  map_add _ _ := (N.zero_add N.zero).symm
  map_act g _ := (N.act_zero g).symm

-- Transparent AddCommGroup on M.Carrier for Finsupp / sum operations
private def myNsmul {α : Type} (z : α) (add : α → α → α) : Nat → α → α
  | 0, _ => z
  | n + 1, a => add (myNsmul z add n a) a

private def myZsmul {α : Type} (z : α) (add : α → α → α) (neg : α → α) : Int → α → α
  | Int.ofNat n, a => myNsmul z add n a
  | Int.negSucc n, a => neg (myNsmul z add (n + 1) a)

private abbrev GModule.toAddCommGroup {G : Grp} (M : GModule G) : AddCommGroup M.Carrier :=
  { add := M.add
    zero := M.zero
    neg := M.neg
    add_assoc := M.add_assoc
    zero_add := M.zero_add
    add_zero := M.add_zero
    add_comm := M.add_comm
    neg_add_cancel := M.neg_add_cancel
    nsmul := myNsmul M.zero M.add
    nsmul_zero := fun _ => rfl
    nsmul_succ := fun _ _ => rfl
    zsmul := myZsmul M.zero M.add M.neg
    zsmul_zero' := fun _ => rfl
    zsmul_succ' := fun _ _ => rfl
    zsmul_neg' := fun _ _ => rfl }

private lemma GModule.act_zero' {G : Grp} (M : GModule G) (g : G.Carrier) :
    let _inst := M.toAddCommGroup
    M.act g 0 = 0 := M.act_zero g

private lemma GModule.act_add' {G : Grp} (M : GModule G) (g : G.Carrier) (x y : M.Carrier) :
    let _inst := M.toAddCommGroup
    M.act g (x + y) = M.act g x + M.act g y := M.act_add g x y

private lemma GModule.act_zsmul {G : Grp} (M : GModule G) (g : G.Carrier) (n : Int) (x : M.Carrier) :
    let _inst := M.toAddCommGroup
    M.act g (n • x) = n • M.act g x := by
  let _inst := M.toAddCommGroup
  let f : M.Carrier →+ M.Carrier :=
    { toFun := M.act g
      map_zero' := M.act_zero g
      map_add' := M.act_add g }
  exact _root_.map_zsmul f n x

private lemma GModHom.map_zsmul {G : Grp} {M N : GModule G} (h : GModHom M N) (n : Int) (x : M.Carrier) :
    let _inst := M.toAddCommGroup
    let _inst := N.toAddCommGroup
    h.toFun (n • x) = n • h.toFun x := by
  let _inst := M.toAddCommGroup
  let _inst := N.toAddCommGroup
  let f : M.Carrier →+ N.Carrier :=
    { toFun := h.toFun
      map_zero' := h.map_zero
      map_add' := h.map_add }
  exact _root_.map_zsmul f n x

-- ============================================================================
-- Section 2: Zero module, Direct Sum, Free Modules, Direct Sums of Modules
-- ============================================================================

private def zeroMod (G : Grp) : GModule G where
  Carrier := PUnit
  add _ _ := PUnit.unit
  zero := PUnit.unit
  neg _ := PUnit.unit
  add_assoc _ _ _ := rfl
  zero_add _ := rfl
  add_comm _ _ := rfl
  neg_add_cancel _ := rfl
  act _ _ := PUnit.unit
  one_act _ := rfl
  mul_act _ _ _ := rfl
  act_add _ _ _ := rfl

private lemma isProjective_zeroMod (G : Grp) : IsProjective G (zeroMod G) := by
  intro A B f _ g
  exact ⟨GModHom.zero (zeroMod G) A, fun _ => by dsimp [GModHom.zero]; rw [f.map_zero, ← g.map_zero]; rfl⟩

private abbrev prodMod {G : Grp} (M N : GModule G) : GModule G where
  Carrier := M.Carrier × N.Carrier
  add x y := (M.add x.1 y.1, N.add x.2 y.2)
  zero := (M.zero, N.zero)
  neg x := (M.neg x.1, N.neg x.2)
  add_assoc a b c := Prod.ext (M.add_assoc _ _ _) (N.add_assoc _ _ _)
  zero_add a := Prod.ext (M.zero_add _) (N.zero_add _)
  add_comm a b := Prod.ext (M.add_comm _ _) (N.add_comm _ _)
  neg_add_cancel a := Prod.ext (M.neg_add_cancel _) (N.neg_add_cancel _)
  act g x := (M.act g x.1, N.act g x.2)
  one_act x := Prod.ext (M.one_act _) (N.one_act _)
  mul_act g h x := Prod.ext (M.mul_act _ _ _) (N.mul_act _ _ _)
  act_add g x y := Prod.ext (M.act_add _ _ _) (N.act_add _ _ _)

private def prodInl {G : Grp} (M N : GModule G) : GModHom M (prodMod M N) where
  toFun x := (x, N.zero)
  map_add _ _ := Prod.ext rfl (N.zero_add N.zero).symm
  map_act g _ := Prod.ext rfl (N.act_zero g).symm

private def prodInr {G : Grp} (M N : GModule G) : GModHom N (prodMod M N) where
  toFun y := (M.zero, y)
  map_add _ _ := Prod.ext (M.zero_add M.zero).symm rfl
  map_act g _ := Prod.ext (M.act_zero g).symm rfl

private def prodFst {G : Grp} (M N : GModule G) : GModHom (prodMod M N) M where
  toFun x := x.1
  map_add _ _ := rfl
  map_act _ _ := rfl

private def prodSnd {G : Grp} (M N : GModule G) : GModHom (prodMod M N) N where
  toFun x := x.2
  map_add _ _ := rfl
  map_act _ _ := rfl

private lemma isProjective_prodMod {G : Grp} {M N : GModule G}
    (hM : IsProjective G M) (hN : IsProjective G N) : IsProjective G (prodMod M N) := by
  intro A B f hf g
  rcases hM A B f hf (GModHom.comp g (prodInl M N)) with ⟨h1, hh1⟩
  rcases hN A B f hf (GModHom.comp g (prodInr M N)) with ⟨h2, hh2⟩
  refine ⟨{ toFun := fun x => A.add (h1.toFun x.1) (h2.toFun x.2)
            map_add := fun x y => by
              dsimp [prodMod]
              rw [h1.map_add, h2.map_add]
              rw [A.add_assoc, ← A.add_assoc (h1.toFun y.1), A.add_comm (h1.toFun y.1) (h2.toFun x.2),
                  A.add_assoc (h2.toFun x.2), ← A.add_assoc]
            map_act := fun a x => by
              dsimp [prodMod]
              rw [h1.map_act, h2.map_act, A.act_add] }, ?_⟩
  intro ⟨x1, x2⟩
  dsimp
  rw [f.map_add, hh1 x1, hh2 x2]
  dsimp [GModHom.comp, prodInl, prodInr]
  rw [← g.map_add]
  congr 1
  exact Prod.ext (M.add_zero x1) (N.zero_add x2)

private lemma isProjective_of_retract {G : Grp} {M N : GModule G}
    (hN : IsProjective G N) (s : GModHom M N) (r : GModHom N M)
    (hrs : ∀ x, r.toFun (s.toFun x) = x) : IsProjective G M := by
  intro A B f hf g
  rcases hN A B f hf (GModHom.comp g r) with ⟨h, hh⟩
  refine ⟨GModHom.comp h s, fun x => ?_⟩
  dsimp [GModHom.comp]
  rw [hh (s.toFun x)]
  dsimp [GModHom.comp]
  rw [hrs x]

-- Free ℤ[G]-module on an index type X: (G.Carrier × X) →₀ Int
private noncomputable abbrev freeMod (G : Grp) (X : Type) : GModule G where
  Carrier := (G.Carrier × X) →₀ Int
  add := (· + ·)
  zero := 0
  neg := (- ·)
  add_assoc := fun a b c => add_assoc a b c
  zero_add := fun a => zero_add a
  add_comm := fun a b => add_comm a b
  neg_add_cancel := fun a => neg_add_cancel a
  act g f := f.sum (fun p c => Finsupp.single (G.mul g p.1, p.2) c)
  one_act f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add u w ihu ihw =>
      rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _), ihu, ihw]
    | single p c =>
      rw [Finsupp.sum_single_index (Finsupp.single_zero _), G.one_mul]
  mul_act g h f := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add u w ihu ihw =>
      rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
          Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
          ihu, ihw]
    | single p c =>
      rw [Finsupp.sum_single_index (Finsupp.single_zero _),
          Finsupp.sum_single_index (Finsupp.single_zero _),
          Finsupp.sum_single_index (Finsupp.single_zero _), G.mul_assoc]
  act_add g f1 f2 :=
    Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _)

private noncomputable def freeModLift {G : Grp} {X : Type} {M : GModule G}
    (φ : X → M.Carrier) : GModHom (freeMod G X) M :=
  letI : AddCommGroup M.Carrier := M.toAddCommGroup
  { toFun := fun f => f.sum (fun p c => c • M.act p.1 (φ p.2))
    map_add := fun f1 f2 => Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _)
    map_act := fun g f => by
      induction f using Finsupp.induction_linear with
      | zero => simp only [Finsupp.sum_zero_index]; exact (M.act_zero g).symm
      | add u w ihu ihw =>
        rw [(freeMod G X).act_add]
        change ((freeMod G X).act g u + (freeMod G X).act g w).sum _ = M.act g ((u + w).sum _)
        rw [Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _),
            Finsupp.sum_add_index' (fun _ => zero_zsmul _) (fun _ _ _ => add_zsmul _ _ _),
            M.act_add', ihu, ihw]
      | single p c =>
        dsimp [freeMod]
        rw [Finsupp.sum_single_index (Finsupp.single_zero _),
            Finsupp.sum_single_index (zero_zsmul _),
            Finsupp.sum_single_index (zero_zsmul _), M.mul_act, M.act_zsmul] }

private lemma freeModLift_single {G : Grp} {X : Type} {M : GModule G}
    (φ : X → M.Carrier) (g : G.Carrier) (x : X) (c : Int) :
    let _inst := M.toAddCommGroup
    (freeModLift (G := G) φ).toFun (Finsupp.single (g, x) c) = c • M.act g (φ x) := by
  let _inst := M.toAddCommGroup
  dsimp [freeModLift]
  rw [Finsupp.sum_single_index (zero_zsmul _)]

private lemma isProjective_freeMod (G : Grp) (X : Type) : IsProjective G (freeMod G X) := by
  intro A B f hf g
  choose s hs using hf
  let φ : X → A.Carrier := fun x => s (g.toFun (Finsupp.single (G.one, x) 1))
  refine ⟨freeModLift φ, fun v => ?_⟩
  let _inst := A.toAddCommGroup
  let _inst := B.toAddCommGroup
  induction v using Finsupp.induction_linear with
  | zero => rw [(freeModLift φ).map_zero, f.map_zero, g.map_zero]
  | add u w ihu ihw =>
    change f.toFun ((freeModLift φ).toFun ((freeMod G X).add u w)) = g.toFun ((freeMod G X).add u w)
    rw [(freeModLift φ).map_add, f.map_add, g.map_add, ihu, ihw]
  | single p c =>
    rcases p with ⟨a, x⟩
    rw [freeModLift_single, f.map_zsmul, f.map_act]
    dsimp [φ]
    rw [hs]
    have hsingle : Finsupp.single (a, x) c =
        c • (freeMod G X).act a (Finsupp.single (G.one, x) 1) := by
      dsimp [freeMod]
      rw [Finsupp.sum_single_index (Finsupp.single_zero _), G.mul_one]
      have h1 : Finsupp.single (a, x) (c • (1 : Int)) = c • Finsupp.single (a, x) (1 : Int) :=
        map_zsmul (Finsupp.singleAddHom (a, x)) c (1 : Int)
      have h2 : c • (1 : Int) = c := by simp
      rw [h2] at h1
      exact h1
    have hg1 : g.toFun (Finsupp.single (a, x) c) =
        c • B.act a (g.toFun (Finsupp.single (G.one, x) 1)) := by
      have hact : g.toFun ((freeMod G X).act a (Finsupp.single (G.one, x) 1)) =
          B.act a (g.toFun (Finsupp.single (G.one, x) 1)) := g.map_act _ _
      have hz : g.toFun (c • (freeMod G X).act a (Finsupp.single (G.one, x) 1)) =
          c • g.toFun ((freeMod G X).act a (Finsupp.single (G.one, x) 1)) := by
        let gAdd : ((G.Carrier × X) →₀ Int) →+ B.Carrier :=
          { toFun := g.toFun, map_zero' := g.map_zero, map_add' := g.map_add }
        exact map_zsmul gAdd c _
      rw [hsingle, hz, hact]
    exact hg1.symm

-- Every module is a quotient of a free module (with kernel)
private abbrev kerMod {G : Grp} {A B : GModule G} (f : GModHom A B) : GModule G where
  Carrier := { x : A.Carrier // f.toFun x = B.zero }
  add x y := ⟨A.add x.1 y.1, by rw [f.map_add, x.2, y.2, B.zero_add]⟩
  zero := ⟨A.zero, f.map_zero⟩
  neg x := ⟨A.neg x.1, by rw [f.map_neg, x.2, B.neg_zero]⟩
  add_assoc a b c := Subtype.ext (A.add_assoc _ _ _)
  zero_add a := Subtype.ext (A.zero_add _)
  add_comm a b := Subtype.ext (A.add_comm _ _)
  neg_add_cancel a := Subtype.ext (A.neg_add_cancel _)
  act g x := ⟨A.act g x.1, by rw [f.map_act, x.2, B.act_zero]⟩
  one_act x := Subtype.ext (A.one_act _)
  mul_act g h x := Subtype.ext (A.mul_act _ _ _)
  act_add g x y := Subtype.ext (A.act_add _ _ _)

private def kerIncl {G : Grp} {A B : GModule G} (f : GModHom A B) : GModHom (kerMod f) A where
  toFun x := x.1
  map_add _ _ := rfl
  map_act _ _ := rfl

private lemma shortExact_ker {G : Grp} {A B : GModule G} (f : GModHom A B)
    (hsurj : ∀ b, ∃ a, f.toFun a = b) : ShortExactMod (kerIncl f) f where
  inj _ _ h := Subtype.ext h
  surj := hsurj
  exact p := ⟨fun h => ⟨⟨p, h⟩, rfl⟩, fun ⟨⟨_, h⟩, hp⟩ => by rw [← hp]; exact h⟩

private lemma exists_free_presentation {G : Grp} (M : GModule G) :
    ∃ (P K : GModule G) (i : GModHom K P) (q : GModHom P M),
      IsProjective G P ∧ ShortExactMod i q := by
  let P := freeMod G M.Carrier
  let q : GModHom P M := freeModLift (G := G) (fun x => x)
  have hsurj : ∀ m : M.Carrier, ∃ p : P.Carrier, q.toFun p = m := by
    intro m
    refine ⟨Finsupp.single (G.one, m) 1, ?_⟩
    let _inst := M.toAddCommGroup
    rw [freeModLift_single, one_zsmul, M.one_act]
  exact ⟨P, kerMod q, kerIncl q, q, isProjective_freeMod G M.Carrier, shortExact_ker q hsurj⟩

-- ============================================================================
-- Section 3: HasProjRes structural lemmas (iso, monotonicity, horseshoe, Schanuel, direct summands)
-- ============================================================================

private lemma hasProjRes_of_iso {G : Grp} {M N : GModule G} {n : Nat}
    (f : GModHom M N) (g : GModHom N M)
    (hfg : ∀ y, f.toFun (g.toFun y) = y) (hgf : ∀ x, g.toFun (f.toFun x) = x)
    (hM : HasProjRes G M n) : HasProjRes G N n := by
  cases hM with
  | zero hP =>
    exact HasProjRes.zero (isProjective_of_retract hP g f hfg)
  | succ P K i q hP hEx hK =>
    refine HasProjRes.succ P K i (GModHom.comp f q) hP ?_ hK
    refine ⟨hEx.inj, fun y => ?_, fun p => ?_⟩
    · rcases hEx.surj (g.toFun y) with ⟨p, hp⟩
      exact ⟨p, by dsimp [GModHom.comp]; rw [hp, hfg]⟩
    · dsimp [GModHom.comp]
      constructor
      · intro h
        have hq0 : q.toFun p = M.zero := by
          have := congrArg g.toFun h
          rw [hgf, g.map_zero] at this
          exact this
        exact (hEx.exact p).mp hq0
      · intro h
        rw [(hEx.exact p).mpr h, f.map_zero]

private lemma hasProjRes_succ_of_le {G : Grp} {M : GModule G} {n : Nat}
    (h : HasProjRes G M n) : HasProjRes G M (n + 1) := by
  induction h with
  | zero hP =>
    refine HasProjRes.succ _ (zeroMod G) (GModHom.zero _ _) (GModHom.id _) hP ?_
      (HasProjRes.zero (isProjective_zeroMod G))
    refine ⟨fun _ _ _ => rfl, fun m => ⟨m, rfl⟩, fun p => ?_⟩
    exact ⟨fun hp => ⟨PUnit.unit, hp.symm⟩, fun ⟨_, hp⟩ => hp.symm⟩
  | succ P K i q hP hEx _ ih =>
    exact HasProjRes.succ P K i q hP hEx ih

private lemma hasProjRes_mono {G : Grp} {M : GModule G} {m n : Nat}
    (hmn : m ≤ n) (h : HasProjRes G M m) : HasProjRes G M n := by
  induction hmn with
  | refl => exact h
  | step _ ih => exact hasProjRes_succ_of_le ih

private lemma hasProjRes_prodMod {G : Grp} {M N : GModule G} {n : Nat}
    (hM : HasProjRes G M n) (hN : HasProjRes G N n) : HasProjRes G (prodMod M N) n := by
  induction n generalizing M N with
  | zero =>
    cases hM with | zero hPM =>
    cases hN with | zero hPN =>
    exact HasProjRes.zero (isProjective_prodMod hPM hPN)
  | succ n ih =>
    cases hM with | succ PM KM iM qM hPM hExM hKM =>
    cases hN with | succ PN KN iN qN hPN hExN hKN =>
    let i : GModHom (prodMod KM KN) (prodMod PM PN) :=
      { toFun := fun x => (iM.toFun x.1, iN.toFun x.2)
        map_add := fun x y => Prod.ext (iM.map_add _ _) (iN.map_add _ _)
        map_act := fun g x => Prod.ext (iM.map_act _ _) (iN.map_act _ _) }
    let q : GModHom (prodMod PM PN) (prodMod M N) :=
      { toFun := fun x => (qM.toFun x.1, qN.toFun x.2)
        map_add := fun x y => Prod.ext (qM.map_add _ _) (qN.map_add _ _)
        map_act := fun g x => Prod.ext (qM.map_act _ _) (qN.map_act _ _) }
    refine HasProjRes.succ (prodMod PM PN) (prodMod KM KN) i q (isProjective_prodMod hPM hPN) ?_ (ih hKM hKN)
    refine ⟨fun x y h => Prod.ext (hExM.inj _ _ (congrArg Prod.fst h)) (hExN.inj _ _ (congrArg Prod.snd h)),
      fun ⟨m, n'⟩ => ?_, fun ⟨p1, p2⟩ => ?_⟩
    · rcases hExM.surj m with ⟨p1, hp1⟩
      rcases hExN.surj n' with ⟨p2, hp2⟩
      exact ⟨(p1, p2), Prod.ext hp1 hp2⟩
    · constructor
      · intro h
        rcases (hExM.exact p1).mp (congrArg Prod.fst h) with ⟨k1, hk1⟩
        rcases (hExN.exact p2).mp (congrArg Prod.snd h) with ⟨k2, hk2⟩
        exact ⟨(k1, k2), Prod.ext hk1 hk2⟩
      · rintro ⟨⟨k1, k2⟩, h⟩
        exact Prod.ext ((hExM.exact p1).mpr ⟨k1, congrArg Prod.fst h⟩)
          ((hExN.exact p2).mpr ⟨k2, congrArg Prod.snd h⟩)

-- Horseshoe Lemma: if 0 → A → B → C → 0 is exact and HasProjRes A n, HasProjRes C n, then HasProjRes B n
private lemma hasProjRes_extension {G : Grp} {A B C : GModule G} {n : Nat}
    (f : GModHom A B) (g : GModHom B C) (hEx : ShortExactMod f g)
    (hA : HasProjRes G A n) (hC : HasProjRes G C n) : HasProjRes G B n := by
  induction n generalizing A B C with
  | zero =>
    cases hA with | zero hPA =>
    cases hC with | zero hPC =>
    -- Short exact sequence splits because C is projective
    rcases hPC B C g hEx.surj (GModHom.id C) with ⟨s, hs⟩
    dsimp [GModHom.id] at hs
    -- B ≅ A × C
    let toProd : GModHom B (prodMod A C) :=
      { toFun := fun b =>
          let d := B.add b (B.neg (s.toFun (g.toFun b)))
          have hd : g.toFun d = C.zero := by
            dsimp [d]; rw [g.map_add, g.map_neg, hs (g.toFun b), C.add_neg_cancel]
          (Classical.choose ((hEx.exact d).mp hd), g.toFun b)
        map_add := fun b1 b2 => by
          apply Prod.ext
          · dsimp [prodMod]
            apply hEx.inj
            rw [f.map_add]
            have h1 := Classical.choose_spec ((hEx.exact (B.add b1 (B.neg (s.toFun (g.toFun b1))))).mp
              (by rw [g.map_add, g.map_neg, hs, C.add_neg_cancel]))
            have h2 := Classical.choose_spec ((hEx.exact (B.add b2 (B.neg (s.toFun (g.toFun b2))))).mp
              (by rw [g.map_add, g.map_neg, hs, C.add_neg_cancel]))
            have h12 := Classical.choose_spec ((hEx.exact (B.add (B.add b1 b2) (B.neg (s.toFun (g.toFun (B.add b1 b2)))))).mp
              (by rw [g.map_add, g.map_neg, hs, C.add_neg_cancel]))
            rw [h1, h2, h12, g.map_add, s.map_add, B.neg_add]
            rw [B.add_assoc, ← B.add_assoc b2, B.add_comm b2 (B.neg (s.toFun (g.toFun b1))),
                B.add_assoc (B.neg (s.toFun (g.toFun b1))), ← B.add_assoc]
          · exact g.map_add b1 b2
        map_act := fun x b => by
          apply Prod.ext
          · dsimp [prodMod]
            apply hEx.inj
            rw [f.map_act]
            have h1 := Classical.choose_spec ((hEx.exact (B.add b (B.neg (s.toFun (g.toFun b))))).mp
              (by rw [g.map_add, g.map_neg, hs, C.add_neg_cancel]))
            have h2 := Classical.choose_spec ((hEx.exact (B.add (B.act x b) (B.neg (s.toFun (g.toFun (B.act x b)))))).mp
              (by rw [g.map_add, g.map_neg, hs, C.add_neg_cancel]))
            rw [h1, h2, B.act_add, B.act_neg, g.map_act, s.map_act]
          · exact g.map_act x b }
    let fromProd : GModHom (prodMod A C) B :=
      { toFun := fun p => B.add (f.toFun p.1) (s.toFun p.2)
        map_add := fun p1 p2 => by
          dsimp [prodMod]; rw [f.map_add, s.map_add]
          rw [B.add_assoc, ← B.add_assoc (f.toFun p2.1), B.add_comm (f.toFun p2.1) (s.toFun p1.2),
              B.add_assoc (s.toFun p1.2), ← B.add_assoc]
        map_act := fun x p => by dsimp [prodMod]; rw [f.map_act, s.map_act, B.act_add] }
    have hret : ∀ b, fromProd.toFun (toProd.toFun b) = b := by
      intro b
      dsimp [fromProd, toProd]
      have h1 := Classical.choose_spec ((hEx.exact (B.add b (B.neg (s.toFun (g.toFun b))))).mp
        (by rw [g.map_add, g.map_neg, hs, C.add_neg_cancel]))
      rw [h1, B.add_assoc, B.neg_add_cancel, B.add_zero]
    exact HasProjRes.zero (isProjective_of_retract (isProjective_prodMod hPA hPC) toProd fromProd hret)
  | succ n ih =>
    cases hA with | succ PA KA iA qA hPA hExA hKA =>
    cases hC with | succ PC KC iC qC hPC hExC hKC =>
    -- Lift qC : PC → C across g : B → C
    rcases hPC B C g hEx.surj qC with ⟨l, hl⟩
    let qB : GModHom (prodMod PA PC) B :=
      { toFun := fun p => B.add (f.toFun (qA.toFun p.1)) (l.toFun p.2)
        map_add := fun p1 p2 => by
          dsimp [prodMod]; rw [qA.map_add, f.map_add, l.map_add]
          rw [B.add_assoc, ← B.add_assoc (f.toFun (qA.toFun p2.1)),
              B.add_comm (f.toFun (qA.toFun p2.1)) (l.toFun p1.2),
              B.add_assoc (l.toFun p1.2), ← B.add_assoc]
        map_act := fun x p => by
          dsimp [prodMod]; rw [qA.map_act, f.map_act, l.map_act, B.act_add] }
    have hqB_surj : ∀ b, ∃ p, qB.toFun p = b := by
      intro b
      rcases hExC.surj (g.toFun b) with ⟨pc, hpc⟩
      have hd : g.toFun (B.add b (B.neg (l.toFun pc))) = C.zero := by
        rw [g.map_add, g.map_neg, hl, hpc, C.add_neg_cancel]
      rcases (hEx.exact _).mp hd with ⟨a, ha⟩
      rcases hExA.surj a with ⟨pa, hpa⟩
      refine ⟨(pa, pc), ?_⟩
      dsimp [qB]
      rw [hpa, ha, B.add_assoc, B.neg_add_cancel, B.add_zero]
    -- Short exact sequence 0 → KA → kerMod qB → KC → 0
    let j1 : GModHom KA (kerMod qB) :=
      { toFun := fun ka => ⟨(iA.toFun ka, PC.zero), by
          dsimp [qB]
          rw [(hExA.exact _).mpr ⟨ka, rfl⟩, f.map_zero, l.map_zero, B.zero_add]⟩
        map_add := fun _ _ => Subtype.ext (Prod.ext (iA.map_add _ _) (PC.zero_add PC.zero).symm)
        map_act := fun x _ => Subtype.ext (Prod.ext (iA.map_act _ _) (PC.act_zero x).symm) }
    let j2 : GModHom (kerMod qB) KC :=
      { toFun := fun ⟨⟨pa, pc⟩, hker⟩ =>
          have hqc0 : qC.toFun pc = C.zero := by
            have hg0 := congrArg g.toFun hker
            dsimp [qB] at hg0
            rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun pa, rfl⟩, C.zero_add, hl, g.map_zero] at hg0
            exact hg0
          Classical.choose ((hExC.exact pc).mp hqc0)
        map_add := fun ⟨⟨pa1, pc1⟩, h1⟩ ⟨⟨pa2, pc2⟩, h2⟩ => by
          apply hExC.inj
          rw [iC.map_add]
          have hc1 := Classical.choose_spec ((hExC.exact pc1).mp (by
            have hg0 := congrArg g.toFun h1; dsimp [qB] at hg0
            rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun pa1, rfl⟩, C.zero_add, hl, g.map_zero] at hg0
            exact hg0))
          have hc2 := Classical.choose_spec ((hExC.exact pc2).mp (by
            have hg0 := congrArg g.toFun h2; dsimp [qB] at hg0
            rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun pa2, rfl⟩, C.zero_add, hl, g.map_zero] at hg0
            exact hg0))
          have hc12 := Classical.choose_spec ((hExC.exact (PC.add pc1 pc2)).mp (by
            have hg0 := congrArg g.toFun (show qB.toFun (PA.add pa1 pa2, PC.add pc1 pc2) = B.zero by
              change qB.toFun ((prodMod PA PC).add (pa1, pc1) (pa2, pc2)) = B.zero
              rw [qB.map_add, h1, h2, B.zero_add])
            dsimp [qB] at hg0
            rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun (PA.add pa1 pa2), rfl⟩, C.zero_add, hl, g.map_zero] at hg0
            exact hg0))
          rw [hc1, hc2, hc12]
        map_act := fun x ⟨⟨pa, pc⟩, h1⟩ => by
          apply hExC.inj
          rw [iC.map_act]
          have hc1 := Classical.choose_spec ((hExC.exact pc).mp (by
            have hg0 := congrArg g.toFun h1; dsimp [qB] at hg0
            rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun pa, rfl⟩, C.zero_add, hl, g.map_zero] at hg0
            exact hg0))
          have hc2 := Classical.choose_spec ((hExC.exact (PC.act x pc)).mp (by
            have hg0 := congrArg g.toFun (show qB.toFun (PA.act x pa, PC.act x pc) = B.zero by
              change qB.toFun ((prodMod PA PC).act x (pa, pc)) = B.zero
              rw [qB.map_act, h1, B.act_zero])
            dsimp [qB] at hg0
            rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun (PA.act x pa), rfl⟩, C.zero_add, hl, g.map_zero] at hg0
            exact hg0))
          rw [hc1, hc2] }
    have hExK : ShortExactMod j1 j2 := by
      refine ⟨fun x y h => hExA.inj _ _ (congrArg (fun z => z.1.1) h), fun kc => ?_, fun ⟨⟨pa, pc⟩, hker⟩ => ?_⟩
      · have hg0 : g.toFun (l.toFun (iC.toFun kc)) = C.zero := by
          rw [hl]; exact (hExC.exact _).mpr ⟨kc, rfl⟩
        rcases (hEx.exact _).mp hg0 with ⟨a, ha⟩
        rcases hExA.surj (A.neg a) with ⟨pa, hpa⟩
        have hker' : qB.toFun (pa, iC.toFun kc) = B.zero := by
          dsimp [qB]; rw [hpa, f.map_neg, ha, B.neg_add_cancel]
        refine ⟨⟨(pa, iC.toFun kc), hker'⟩, ?_⟩
        apply hExC.inj
        exact Classical.choose_spec ((hExC.exact (iC.toFun kc)).mp ((hExC.exact _).mpr ⟨kc, rfl⟩))
      · constructor
        · intro hj2
          dsimp [j2] at hj2
          have hpc0 : pc = PC.zero := by
            have hc := Classical.choose_spec ((hExC.exact pc).mp (by
              have hg0 := congrArg g.toFun hker; dsimp [qB] at hg0
              rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun pa, rfl⟩, C.zero_add, hl, g.map_zero] at hg0
              exact hg0))
            rw [← hc, hj2, iC.map_zero]
          have hqa0 : qA.toFun pa = A.zero := by
            apply hEx.inj
            dsimp [qB] at hker
            rw [hpc0, l.map_zero, B.add_zero] at hker
            rw [f.map_zero]
            exact hker
          rcases (hExA.exact pa).mp hqa0 with ⟨ka, hka⟩
          exact ⟨ka, Subtype.ext (Prod.ext hka hpc0.symm)⟩
        · rintro ⟨ka, hka⟩
          have hpc0 : pc = PC.zero := (congrArg (fun z => z.1.2) hka).symm
          apply hExC.inj
          rw [iC.map_zero]
          have hc := Classical.choose_spec ((hExC.exact pc).mp (by
            have hg0 := congrArg g.toFun hker; dsimp [qB] at hg0
            rw [g.map_add, (hEx.exact _).mpr ⟨qA.toFun pa, rfl⟩, C.zero_add, hl, g.map_zero] at hg0
            exact hg0))
          rw [hc, hpc0]
    exact HasProjRes.succ (prodMod PA PC) (kerMod qB) (kerIncl qB) qB
      (isProjective_prodMod hPA hPC) (shortExact_ker qB hqB_surj) (ih j1 j2 hExK hKA hKC)

-- Splitting lemma: if 0 → K → X → P → 0 is exact and P is projective, then K × P ≅ X.
private lemma split_exact_iso {G : Grp} {K X P : GModule G}
    (i : GModHom K X) (π : GModHom X P) (hP : IsProjective G P) (hEx : ShortExactMod i π) :
    ∃ (e : GModHom (prodMod K P) X) (e_inv : GModHom X (prodMod K P)),
      (∀ x, e.toFun (e_inv.toFun x) = x) ∧ (∀ p, e_inv.toFun (e.toFun p) = p) := by
  rcases hP X P π hEx.surj (GModHom.id P) with ⟨s, hs⟩
  dsimp [GModHom.id] at hs
  have hex : ∀ x : X.Carrier, ∃ k : K.Carrier, i.toFun k = X.add x (X.neg (s.toFun (π.toFun x))) := by
    intro x
    apply (hEx.exact _).mp
    rw [π.map_add, π.map_neg, hs, P.add_neg_cancel]
  choose r hr using hex
  let e : GModHom (prodMod K P) X :=
    { toFun := fun p => X.add (i.toFun p.1) (s.toFun p.2)
      map_add := fun p1 p2 => by
        dsimp [prodMod]; rw [i.map_add, s.map_add]
        rw [X.add_assoc, ← X.add_assoc (i.toFun p2.1), X.add_comm (i.toFun p2.1),
            X.add_assoc, ← X.add_assoc]
      map_act := fun g p => by dsimp [prodMod]; rw [i.map_act, s.map_act, X.act_add] }
  let e_inv : GModHom X (prodMod K P) :=
    { toFun := fun x => (r x, π.toFun x)
      map_add := fun x y => by
        apply Prod.ext
        · dsimp [prodMod]; apply hEx.inj
          rw [i.map_add, hr x, hr y, hr (X.add x y), π.map_add, s.map_add, X.neg_add]
          rw [X.add_assoc, ← X.add_assoc y, X.add_comm y, X.add_assoc, ← X.add_assoc]
        · exact π.map_add x y
      map_act := fun g x => by
        apply Prod.ext
        · dsimp [prodMod]; apply hEx.inj
          rw [i.map_act, hr x, hr (X.act g x), π.map_act, s.map_act, X.act_add, X.act_neg]
        · exact π.map_act g x }
  refine ⟨e, e_inv, fun x => ?_, fun ⟨k, p⟩ => ?_⟩
  · dsimp [e, e_inv]
    rw [hr x, X.add_assoc, X.neg_add_cancel, X.add_zero]
  · apply Prod.ext
    · dsimp [e, e_inv]; apply hEx.inj
      rw [hr, π.map_add, (hEx.exact _).mpr ⟨k, rfl⟩, P.zero_add, hs p,
          X.add_assoc, X.add_neg_cancel, X.add_zero]
    · dsimp [e, e_inv]; rw [π.map_add, (hEx.exact _).mpr ⟨k, rfl⟩, P.zero_add, hs p]

-- Schanuel's Lemma: if 0 → K1 → P1 → M → 0 and 0 → K2 → P2 → M → 0 with P1, P2 projective,
-- then K1 × P2 ≅ K2 × P1.
private lemma schanuel_iso {G : Grp} {K1 P1 K2 P2 M : GModule G}
    (i1 : GModHom K1 P1) (q1 : GModHom P1 M) (hP1 : IsProjective G P1) (hEx1 : ShortExactMod i1 q1)
    (i2 : GModHom K2 P2) (q2 : GModHom P2 M) (hP2 : IsProjective G P2) (hEx2 : ShortExactMod i2 q2) :
    ∃ (f : GModHom (prodMod K1 P2) (prodMod K2 P1)) (g : GModHom (prodMod K2 P1) (prodMod K1 P2)),
      (∀ y, f.toFun (g.toFun y) = y) ∧ (∀ x, g.toFun (f.toFun x) = x) := by
  let X : GModule G :=
    { Carrier := { p : P1.Carrier × P2.Carrier // q1.toFun p.1 = q2.toFun p.2 }
      add x y := ⟨(P1.add x.1.1 y.1.1, P2.add x.1.2 y.1.2), by rw [q1.map_add, q2.map_add, x.2, y.2]⟩
      zero := ⟨(P1.zero, P2.zero), by rw [q1.map_zero, q2.map_zero]⟩
      neg x := ⟨(P1.neg x.1.1, P2.neg x.1.2), by rw [q1.map_neg, q2.map_neg, x.2]⟩
      add_assoc _ _ _ := Subtype.ext (Prod.ext (P1.add_assoc _ _ _) (P2.add_assoc _ _ _))
      zero_add _ := Subtype.ext (Prod.ext (P1.zero_add _) (P2.zero_add _))
      add_comm _ _ := Subtype.ext (Prod.ext (P1.add_comm _ _) (P2.add_comm _ _))
      neg_add_cancel _ := Subtype.ext (Prod.ext (P1.neg_add_cancel _) (P2.neg_add_cancel _))
      act g x := ⟨(P1.act g x.1.1, P2.act g x.1.2), by rw [q1.map_act, q2.map_act, x.2]⟩
      one_act _ := Subtype.ext (Prod.ext (P1.one_act _) (P2.one_act _))
      mul_act _ _ _ := Subtype.ext (Prod.ext (P1.mul_act _ _ _) (P2.mul_act _ _ _))
      act_add _ _ _ := Subtype.ext (Prod.ext (P1.act_add _ _ _) (P2.act_add _ _ _)) }
  let j1 : GModHom K1 X :=
    { toFun := fun k1 => ⟨(i1.toFun k1, P2.zero), by rw [(hEx1.exact _).mpr ⟨k1, rfl⟩, q2.map_zero]⟩
      map_add := fun _ _ => Subtype.ext (Prod.ext (i1.map_add _ _) (P2.zero_add P2.zero).symm)
      map_act := fun g _ => Subtype.ext (Prod.ext (i1.map_act _ _) (P2.act_zero g).symm) }
  let π2 : GModHom X P2 := { toFun := fun x => x.1.2, map_add := fun _ _ => rfl, map_act := fun _ _ => rfl }
  have hExX1 : ShortExactMod j1 π2 := by
    refine ⟨fun _ _ h => hEx1.inj _ _ (congrArg (fun z => z.1.1) h), fun p2 => ?_, fun ⟨⟨p1, p2⟩, hp⟩ => ?_⟩
    · rcases hEx1.surj (q2.toFun p2) with ⟨p1, hp1⟩
      exact ⟨⟨(p1, p2), hp1⟩, rfl⟩
    · constructor
      · intro hp2
        dsimp [π2] at hp2
        have hq1 : q1.toFun p1 = M.zero := by rw [hp, hp2, q2.map_zero]
        rcases (hEx1.exact p1).mp hq1 with ⟨k1, hk1⟩
        exact ⟨k1, Subtype.ext (Prod.ext hk1 hp2.symm)⟩
      · rintro ⟨k1, hk1⟩; exact (congrArg (fun z => z.1.2) hk1).symm
  let j2 : GModHom K2 X :=
    { toFun := fun k2 => ⟨(P1.zero, i2.toFun k2), by rw [q1.map_zero, (hEx2.exact _).mpr ⟨k2, rfl⟩]⟩
      map_add := fun _ _ => Subtype.ext (Prod.ext (P1.zero_add P1.zero).symm (i2.map_add _ _))
      map_act := fun g _ => Subtype.ext (Prod.ext (P1.act_zero g).symm (i2.map_act _ _)) }
  let π1 : GModHom X P1 := { toFun := fun x => x.1.1, map_add := fun _ _ => rfl, map_act := fun _ _ => rfl }
  have hExX2 : ShortExactMod j2 π1 := by
    refine ⟨fun _ _ h => hEx2.inj _ _ (congrArg (fun z => z.1.2) h), fun p1 => ?_, fun ⟨⟨p1, p2⟩, hp⟩ => ?_⟩
    · rcases hEx2.surj (q1.toFun p1) with ⟨p2, hp2⟩
      exact ⟨⟨(p1, p2), hp2.symm⟩, rfl⟩
    · constructor
      · intro hp1
        dsimp [π1] at hp1
        have hq2 : q2.toFun p2 = M.zero := by rw [← hp, hp1, q1.map_zero]
        rcases (hEx2.exact p2).mp hq2 with ⟨k2, hk2⟩
        exact ⟨k2, Subtype.ext (Prod.ext hp1.symm hk2)⟩
      · rintro ⟨k2, hk2⟩; exact (congrArg (fun z => z.1.1) hk2).symm
  rcases split_exact_iso j1 π2 hP2 hExX1 with ⟨e1, e1_inv, he1_rl, he1_lr⟩
  rcases split_exact_iso j2 π1 hP1 hExX2 with ⟨e2, e2_inv, he2_rl, he2_lr⟩
  refine ⟨GModHom.comp e2_inv e1, GModHom.comp e1_inv e2, fun y => ?_, fun x => ?_⟩
  · dsimp [GModHom.comp]; rw [he1_rl, he2_lr]
  · dsimp [GModHom.comp]; rw [he2_rl, he1_lr]

-- Direct summand closure of HasProjRes
private lemma hasProjRes_of_prod {G : Grp} {M N : GModule G} {n : Nat}
    (h : HasProjRes G (prodMod M N) n) : HasProjRes G M n := by
  induction n generalizing M N with
  | zero =>
    cases h with | zero hP =>
    exact HasProjRes.zero (isProjective_of_retract hP (prodInl M N) (prodFst M N) (fun _ => rfl))
  | succ n ih =>
    cases h with | succ P K i q hP hEx hK =>
    rcases exists_free_presentation M with ⟨PM, KM, iM, qM, hPM, hExM⟩
    rcases exists_free_presentation N with ⟨PN, KN, iN, qN, hPN, hExN⟩
    let iMN : GModHom (prodMod KM KN) (prodMod PM PN) :=
      { toFun := fun x => (iM.toFun x.1, iN.toFun x.2)
        map_add := fun _ _ => Prod.ext (iM.map_add _ _) (iN.map_add _ _)
        map_act := fun _ _ => Prod.ext (iM.map_act _ _) (iN.map_act _ _) }
    let qMN : GModHom (prodMod PM PN) (prodMod M N) :=
      { toFun := fun x => (qM.toFun x.1, qN.toFun x.2)
        map_add := fun _ _ => Prod.ext (qM.map_add _ _) (qN.map_add _ _)
        map_act := fun _ _ => Prod.ext (qM.map_act _ _) (qN.map_act _ _) }
    have hExMN : ShortExactMod iMN qMN := by
      refine ⟨fun x y h => Prod.ext (hExM.inj _ _ (congrArg Prod.fst h)) (hExN.inj _ _ (congrArg Prod.snd h)),
        fun ⟨m, n'⟩ => ?_, fun ⟨p1, p2⟩ => ?_⟩
      · rcases hExM.surj m with ⟨p1, hp1⟩
        rcases hExN.surj n' with ⟨p2, hp2⟩
        exact ⟨(p1, p2), Prod.ext hp1 hp2⟩
      · constructor
        · intro h'
          rcases (hExM.exact p1).mp (congrArg Prod.fst h') with ⟨k1, hk1⟩
          rcases (hExN.exact p2).mp (congrArg Prod.snd h') with ⟨k2, hk2⟩
          exact ⟨(k1, k2), Prod.ext hk1 hk2⟩
        · rintro ⟨⟨k1, k2⟩, h'⟩
          exact Prod.ext ((hExM.exact p1).mpr ⟨k1, congrArg Prod.fst h'⟩)
            ((hExN.exact p2).mpr ⟨k2, congrArg Prod.snd h'⟩)
    rcases schanuel_iso iMN qMN (isProjective_prodMod hPM hPN) hExMN i q hP hEx with ⟨f, g, hfg, hgf⟩
    have hK_prod : HasProjRes G (prodMod K (prodMod PM PN)) n :=
      hasProjRes_prodMod hK (hasProjRes_mono (Nat.zero_le n) (HasProjRes.zero (isProjective_prodMod hPM hPN)))
    have hKM_KN_P : HasProjRes G (prodMod (prodMod KM KN) P) n :=
      hasProjRes_of_iso g f hgf hfg hK_prod
    have hKM_KN : HasProjRes G (prodMod KM KN) n := ih hKM_KN_P
    have hKM : HasProjRes G KM n := ih hKM_KN
    exact HasProjRes.succ PM KM iM qM hPM hExM hKM

-- Dimension shifting: if 0 → K → R → M → 0 is exact, HasProjRes R a, HasProjRes K (a + b),
-- then HasProjRes M (a + b + 1).
private lemma hasProjRes_dim_shift {G : Grp} {K R M : GModule G} {a b : Nat}
    (i : GModHom K R) (q : GModHom R M) (hEx : ShortExactMod i q)
    (hR : HasProjRes G R a) (hK : HasProjRes G K (a + b)) :
    HasProjRes G M (a + b + 1) := by
  cases hR with
  | zero hPR =>
    exact HasProjRes.succ R K i q hPR hEx hK
  | @succ _ a' P KR iR qR hP hExR hKR =>
    let q' := GModHom.comp q qR
    have hq'_surj : ∀ m, ∃ p, q'.toFun p = m := fun m => by
      rcases hEx.surj m with ⟨r, hr⟩
      rcases hExR.surj r with ⟨p, hp⟩
      exact ⟨p, by dsimp [q', GModHom.comp]; rw [hp, hr]⟩
    -- 0 → KR → kerMod q' → K → 0
    let j1 : GModHom KR (kerMod q') :=
      { toFun := fun kr => ⟨iR.toFun kr, by
          dsimp [q', GModHom.comp]; rw [(hExR.exact _).mpr ⟨kr, rfl⟩, q.map_zero]⟩
        map_add := fun _ _ => Subtype.ext (iR.map_add _ _)
        map_act := fun _ _ => Subtype.ext (iR.map_act _ _) }
    let j2 : GModHom (kerMod q') K :=
      { toFun := fun ⟨p, hp⟩ => Classical.choose ((hEx.exact (qR.toFun p)).mp hp)
        map_add := fun ⟨p1, hp1⟩ ⟨p2, hp2⟩ => by
          apply hEx.inj; rw [i.map_add]
          have h1 := Classical.choose_spec ((hEx.exact (qR.toFun p1)).mp hp1)
          have h2 := Classical.choose_spec ((hEx.exact (qR.toFun p2)).mp hp2)
          have h12 := Classical.choose_spec ((hEx.exact (qR.toFun (P.add p1 p2))).mp
            (by dsimp [q', GModHom.comp] at hp1 hp2 ⊢; rw [qR.map_add, q.map_add, hp1, hp2, M.zero_add]))
          rw [h1, h2, h12, qR.map_add]
        map_act := fun g ⟨p, hp⟩ => by
          apply hEx.inj; rw [i.map_act]
          have h1 := Classical.choose_spec ((hEx.exact (qR.toFun p)).mp hp)
          have h2 := Classical.choose_spec ((hEx.exact (qR.toFun (P.act g p))).mp
            (by dsimp [q', GModHom.comp] at hp ⊢; rw [qR.map_act, q.map_act, hp, M.act_zero]))
          rw [h1, h2, qR.map_act] }
    have hExK' : ShortExactMod j1 j2 := by
      refine ⟨fun x y h => hExR.inj _ _ (congrArg Subtype.val h), fun k => ?_, fun ⟨p, hp⟩ => ?_⟩
      · rcases hExR.surj (i.toFun k) with ⟨p, hp⟩
        have hqp : q'.toFun p = M.zero := by
          dsimp [q', GModHom.comp]; rw [hp]; exact (hEx.exact _).mpr ⟨k, rfl⟩
        refine ⟨⟨p, hqp⟩, ?_⟩
        apply hEx.inj
        rw [Classical.choose_spec ((hEx.exact (qR.toFun p)).mp hqp), hp]
      · constructor
        · intro hj2
          dsimp [j2] at hj2
          have hqr0 : qR.toFun p = R.zero := by
            rw [← Classical.choose_spec ((hEx.exact (qR.toFun p)).mp hp), hj2, i.map_zero]
          rcases (hExR.exact p).mp hqr0 with ⟨kr, hkr⟩
          exact ⟨kr, Subtype.ext hkr⟩
        · rintro ⟨kr, hkr⟩
          apply hEx.inj
          rw [Classical.choose_spec ((hEx.exact (qR.toFun p)).mp hp), i.map_zero]
          have hp' : p = iR.toFun kr := (congrArg Subtype.val hkr).symm
          rw [hp']; exact (hExR.exact _).mpr ⟨kr, rfl⟩
    have hKR' : HasProjRes G KR (a' + 1 + b) := hasProjRes_mono (by omega) hKR
    have hK' : HasProjRes G (kerMod q') (a' + 1 + b) := hasProjRes_extension j1 j2 hExK' hKR' hK
    exact HasProjRes.succ P (kerMod q') (kerIncl q') q' hP (shortExact_ker q' hq'_surj) hK'

-- ============================================================================
-- Section 4: Inflation and Induction for ShortExactSeq N G Q
-- ============================================================================

private abbrev inflateMod {N G Q : Grp} (ses : ShortExactSeq N G Q) (L : GModule Q) : GModule G where
  Carrier := L.Carrier
  add := L.add
  zero := L.zero
  neg := L.neg
  add_assoc := L.add_assoc
  zero_add := L.zero_add
  add_comm := L.add_comm
  neg_add_cancel := L.neg_add_cancel
  act g x := L.act (ses.proj.toFun g) x
  one_act x := by rw [ses.proj.map_one, L.one_act]
  mul_act g h x := by rw [ses.proj.map_mul, L.mul_act]
  act_add g x y := L.act_add _ x y

private def inflateHom {N G Q : Grp} (ses : ShortExactSeq N G Q) {L1 L2 : GModule Q}
    (f : GModHom L1 L2) : GModHom (inflateMod ses L1) (inflateMod ses L2) where
  toFun := f.toFun
  map_add := f.map_add
  map_act g x := f.map_act (ses.proj.toFun g) x

private lemma inflate_shortExact {N G Q : Grp} (ses : ShortExactSeq N G Q) {K P M : GModule Q}
    {i : GModHom K P} {q : GModHom P M} (hEx : ShortExactMod i q) :
    ShortExactMod (inflateHom ses i) (inflateHom ses q) :=
  ⟨hEx.inj, hEx.surj, hEx.exact⟩

-- Arbitrary direct sum of modules
private noncomputable abbrev directSumMod {G : Grp} (X : Type) (M : GModule G) : GModule G :=
  let _inst := M.toAddCommGroup
  { Carrier := X →₀ M.Carrier
    add := (· + ·)
    zero := 0
    neg := (- ·)
    add_assoc := fun a b c => add_assoc a b c
    zero_add := fun a => zero_add a
    add_comm := fun a b => add_comm a b
    neg_add_cancel := fun a => neg_add_cancel a
    act := fun g f => f.mapRange (M.act g) (M.act_zero g)
    one_act := fun f => by ext x; simp [M.one_act]
    mul_act := fun g h f => by ext x; simp [M.mul_act]
    act_add := fun g f1 f2 => by ext x; exact M.act_add g (f1 x) (f2 x) }

private lemma isProjective_directSumMod {G : Grp} (X : Type) {P : GModule G}
    (hP : IsProjective G P) : IsProjective G (directSumMod X P) := by
  intro A B f hf g
  let _inst := P.toAddCommGroup
  let _inst := A.toAddCommGroup
  let _inst := B.toAddCommGroup
  let hsingle_hom : ∀ x : X, GModHom P (directSumMod X P) := fun x =>
    { toFun := fun p => Finsupp.single x p
      map_add := fun p1 p2 => Finsupp.single_add x p1 p2
      map_act := fun a p => by
        dsimp [directSumMod]
        rw [Finsupp.mapRange_single] }
  have hlift : ∀ x : X, ∃ h : GModHom P A, ∀ p, f.toFun (h.toFun p) = g.toFun (Finsupp.single x p) :=
    fun x => hP A B f hf (GModHom.comp g (hsingle_hom x))
  choose h hh using hlift
  refine ⟨{ toFun := fun v => v.sum (fun x p => (h x).toFun p)
            map_add := fun v1 v2 => Finsupp.sum_add_index' (fun x => (h x).map_zero) (fun x _ _ => (h x).map_add _ _)
            map_act := fun a v => by
              dsimp [directSumMod]
              rw [Finsupp.sum_mapRange_index (fun x => (h x).map_zero)]
              let actA : A.Carrier →+ A.Carrier :=
                { toFun := A.act a, map_zero' := A.act_zero a, map_add' := A.act_add a }
              change v.sum (fun x p => (h x).toFun (P.act a p)) = actA (v.sum (fun x p => (h x).toFun p))
              rw [map_finsuppSum]
              congr 1; funext x p
              exact (h x).map_act a p }, ?_⟩
  intro v
  let fHom : A.Carrier →+ B.Carrier :=
    { toFun := f.toFun, map_zero' := f.map_zero, map_add' := f.map_add }
  change fHom (v.sum (fun x p => (h x).toFun p)) = g.toFun v
  rw [map_finsuppSum]
  induction v using Finsupp.induction_linear with
  | zero => rw [Finsupp.sum_zero_index]; exact g.map_zero.symm
  | add u w ihu ihw =>
    rw [Finsupp.sum_add_index'
      (fun x => by change f.toFun ((h x).toFun P.zero) = B.zero; rw [(h x).map_zero, f.map_zero])
      (fun x _ _ => by change f.toFun ((h x).toFun (P.add _ _)) = B.add _ _; rw [(h x).map_add, f.map_add]; rfl)]
    change B.add _ _ = g.toFun ((directSumMod X P).add u w)
    rw [g.map_add, ihu, ihw]
  | single x p =>
    rw [Finsupp.sum_single_index (by change f.toFun ((h x).toFun P.zero) = B.zero; rw [(h x).map_zero, f.map_zero])]
    exact hh x p

private lemma hasProjRes_directSumMod {G : Grp} (X : Type) {M : GModule G} {n : Nat}
    (hM : HasProjRes G M n) : HasProjRes G (directSumMod X M) n := by
  induction hM with
  | zero hP => exact HasProjRes.zero (isProjective_directSumMod X hP)
  | @succ M' _ P K i q hP hEx _ ih =>
    let _inst := K.toAddCommGroup
    let _inst := P.toAddCommGroup
    let _inst := M'.toAddCommGroup
    let i' : GModHom (directSumMod X K) (directSumMod X P) :=
      { toFun := fun v => v.mapRange i.toFun i.map_zero
        map_add := fun v1 v2 => by ext x; exact i.map_add (v1 x) (v2 x)
        map_act := fun g v => by ext x; exact i.map_act g (v x) }
    let q' : GModHom (directSumMod X P) (directSumMod X M') :=
      { toFun := fun v => v.mapRange q.toFun q.map_zero
        map_add := fun v1 v2 => by ext x; exact q.map_add (v1 x) (v2 x)
        map_act := fun g v => by ext x; exact q.map_act g (v x) }
    refine HasProjRes.succ (directSumMod X P) (directSumMod X K) i' q'
      (isProjective_directSumMod X hP) ?_ ih
    refine ⟨fun v1 v2 h => ?_, fun w => ?_, fun v => ?_⟩
    · ext x
      exact hEx.inj _ _ (Finsupp.ext_iff.mp h x)
    · choose s hs using hEx.surj
      open Classical in
      refine ⟨w.mapRange (fun m => if m = M'.zero then P.zero else s m)
        (by change (if M'.zero = M'.zero then P.zero else s M'.zero) = P.zero; rw [if_pos rfl]), ?_⟩
      ext x
      dsimp [q', directSumMod]
      split_ifs with hm
      · rw [q.map_zero, hm]
      · exact hs (w x)
    · constructor
      · intro hv
        have hzero : ∀ x, q.toFun (v x) = M'.zero := fun x => Finsupp.ext_iff.mp hv x
        let kfun : X → K.Carrier := fun x => Classical.choose ((hEx.exact (v x)).mp (hzero x))
        have hk_spec : ∀ x, i.toFun (kfun x) = v x :=
          fun x => Classical.choose_spec ((hEx.exact (v x)).mp (hzero x))
        have hsupp : kfun.support ⊆ v.support := by
          intro x hx
          simp only [Function.mem_support] at hx
          rw [Finset.mem_coe, Finsupp.mem_support_iff]
          intro hvx
          apply hx
          apply hEx.inj
          rw [hk_spec x, hvx]
          exact i.map_zero.symm
        refine ⟨Finsupp.onFinset v.support kfun (fun x hx => hsupp hx), ?_⟩
        ext x
        dsimp [i', directSumMod]
        exact hk_spec x
      · rintro ⟨k, hk⟩
        ext x
        dsimp [q', directSumMod]
        rw [← Finsupp.ext_iff.mp hk x]
        exact (hEx.exact _).mpr ⟨k x, rfl⟩

-- Induced module Ind_N^G M = Q →₀ M via a section s : Q → G
private noncomputable def sesSection {N G Q : Grp} (ses : ShortExactSeq N G Q) : Q.Carrier → G.Carrier :=
  fun q => Classical.choose (ses.proj_surj q)

private lemma sesSection_spec {N G Q : Grp} (ses : ShortExactSeq N G Q) (q : Q.Carrier) :
    ses.proj.toFun (sesSection ses q) = q :=
  Classical.choose_spec (ses.proj_surj q)

private noncomputable def sesCocycle {N G Q : Grp} (ses : ShortExactSeq N G Q)
    (g : G.Carrier) (q : Q.Carrier) : N.Carrier :=
  have h : ses.proj.toFun (G.mul (G.inv (sesSection ses (Q.mul (ses.proj.toFun g) q))) (G.mul g (sesSection ses q))) = Q.one := by
    rw [ses.proj.map_mul, ses.proj.map_inv, ses.proj.map_mul, sesSection_spec, sesSection_spec, Q.inv_mul_cancel]
  Classical.choose ((ses.exact _).mp h)

private lemma sesCocycle_spec {N G Q : Grp} (ses : ShortExactSeq N G Q)
    (g : G.Carrier) (q : Q.Carrier) :
    ses.incl.toFun (sesCocycle ses g q) =
      G.mul (G.inv (sesSection ses (Q.mul (ses.proj.toFun g) q))) (G.mul g (sesSection ses q)) := by
  have h : ses.proj.toFun (G.mul (G.inv (sesSection ses (Q.mul (ses.proj.toFun g) q))) (G.mul g (sesSection ses q))) = Q.one := by
    rw [ses.proj.map_mul, ses.proj.map_inv, ses.proj.map_mul, sesSection_spec, sesSection_spec, Q.inv_mul_cancel]
  exact Classical.choose_spec ((ses.exact _).mp h)

private lemma sesCocycle_one {N G Q : Grp} (ses : ShortExactSeq N G Q) (q : Q.Carrier) :
    sesCocycle ses G.one q = N.one := by
  apply ses.incl_inj
  rw [sesCocycle_spec, ses.incl.map_one, ses.proj.map_one, Q.one_mul, G.one_mul, G.inv_mul_cancel]

private lemma sesCocycle_mul {N G Q : Grp} (ses : ShortExactSeq N G Q)
    (g h : G.Carrier) (q : Q.Carrier) :
    sesCocycle ses (G.mul g h) q =
      N.mul (sesCocycle ses g (Q.mul (ses.proj.toFun h) q)) (sesCocycle ses h q) := by
  apply ses.incl_inj
  rw [ses.incl.map_mul, sesCocycle_spec, sesCocycle_spec, sesCocycle_spec]
  rw [ses.proj.map_mul, Q.mul_assoc]
  set s1 := sesSection ses (Q.mul (ses.proj.toFun g) (Q.mul (ses.proj.toFun h) q))
  set s2 := sesSection ses (Q.mul (ses.proj.toFun h) q)
  set s3 := sesSection ses q
  calc G.mul (G.inv s1) (G.mul (G.mul g h) s3)
      = G.mul (G.inv s1) (G.mul g (G.mul h s3)) := by rw [G.mul_assoc g h s3]
  _ = G.mul (G.inv s1) (G.mul g (G.mul (G.mul s2 (G.inv s2)) (G.mul h s3))) := by rw [G.mul_inv_cancel, G.one_mul]
  _ = G.mul (G.inv s1) (G.mul (G.mul g s2) (G.mul (G.inv s2) (G.mul h s3))) := by
        rw [G.mul_assoc s2 (G.inv s2), ← G.mul_assoc g s2]
  _ = G.mul (G.mul (G.inv s1) (G.mul g s2)) (G.mul (G.inv s2) (G.mul h s3)) := (G.mul_assoc _ _ _).symm

private noncomputable abbrev indMod {N G Q : Grp} (ses : ShortExactSeq N G Q) (M : GModule N) : GModule G :=
  let _inst := M.toAddCommGroup
  { Carrier := Q.Carrier →₀ M.Carrier
    add := (· + ·)
    zero := 0
    neg := (- ·)
    add_assoc := fun a b c => add_assoc a b c
    zero_add := fun a => zero_add a
    add_comm := fun a b => add_comm a b
    neg_add_cancel := fun a => neg_add_cancel a
    act := fun g f =>
      f.sum (fun q m => Finsupp.single (Q.mul (ses.proj.toFun g) q) (M.act (sesCocycle ses g q) m))
    one_act := fun f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add u w ihu ihw =>
        rw [Finsupp.sum_add_index' (fun q => by rw [M.act_zero', Finsupp.single_zero])
          (fun q _ _ => by rw [M.act_add', Finsupp.single_add])]
        rw [ihu, ihw]
      | single q m =>
        rw [Finsupp.sum_single_index (by rw [M.act_zero', Finsupp.single_zero])]
        rw [ses.proj.map_one, Q.one_mul, sesCocycle_one, M.one_act]
    mul_act := fun g h f => by
      induction f using Finsupp.induction_linear with
      | zero => simp
      | add u w ihu ihw =>
        rw [Finsupp.sum_add_index' (fun q => by rw [M.act_zero', Finsupp.single_zero])
          (fun q _ _ => by rw [M.act_add', Finsupp.single_add])]
        rw [Finsupp.sum_add_index' (fun q => by rw [M.act_zero', Finsupp.single_zero])
          (fun q _ _ => by rw [M.act_add', Finsupp.single_add])]
        rw [Finsupp.sum_add_index' (fun q => by rw [M.act_zero', Finsupp.single_zero])
          (fun q _ _ => by rw [M.act_add', Finsupp.single_add])]
        rw [ihu, ihw]
      | single q m =>
        rw [Finsupp.sum_single_index (by rw [M.act_zero', Finsupp.single_zero])]
        rw [Finsupp.sum_single_index (by rw [M.act_zero', Finsupp.single_zero])]
        rw [Finsupp.sum_single_index (by rw [M.act_zero', Finsupp.single_zero])]
        rw [ses.proj.map_mul, Q.mul_assoc, sesCocycle_mul, M.mul_act]
    act_add := fun g f1 f2 =>
      Finsupp.sum_add_index' (fun q => by rw [M.act_zero', Finsupp.single_zero])
        (fun q _ _ => by rw [M.act_add', Finsupp.single_add]) }

private lemma indMod_act_single {N G Q : Grp} (ses : ShortExactSeq N G Q) (M : GModule N)
    (g : G.Carrier) (q : Q.Carrier) (m : M.Carrier) :
    let _inst := M.toAddCommGroup
    (indMod ses M).act g (Finsupp.single q m) =
      Finsupp.single (Q.mul (ses.proj.toFun g) q) (M.act (sesCocycle ses g q) m) := by
  let _inst := M.toAddCommGroup
  dsimp [indMod]
  rw [Finsupp.sum_single_index (by rw [M.act_zero', Finsupp.single_zero])]

-- Restriction of a G-module to N via incl : N → G
private abbrev resMod {N G Q : Grp} (ses : ShortExactSeq N G Q) (A : GModule G) : GModule N where
  Carrier := A.Carrier
  add := A.add
  zero := A.zero
  neg := A.neg
  add_assoc := A.add_assoc
  zero_add := A.zero_add
  add_comm := A.add_comm
  neg_add_cancel := A.neg_add_cancel
  act n a := A.act (ses.incl.toFun n) a
  one_act a := by rw [ses.incl.map_one, A.one_act]
  mul_act n1 n2 a := by rw [ses.incl.map_mul, A.mul_act]
  act_add n a b := A.act_add _ a b

private lemma isProjective_indMod {N G Q : Grp} (ses : ShortExactSeq N G Q) {P : GModule N}
    (hP : IsProjective N P) : IsProjective G (indMod ses P) := by
  intro A B f hf g
  let _inst := P.toAddCommGroup
  let _inst := A.toAddCommGroup
  let _inst := B.toAddCommGroup
  -- Frobenius reciprocity: map P → resMod B via p ↦ g (single Q.one p)
  -- Need to be careful with s(Q.one) vs G.one:
  -- incl(n) * s(Q.one) = s(Q.one) * incl(n'), where n' = sesCocycle ses (incl n) Q.one.
  -- Actually, if we just use the N-equivariant map P → resMod B given by
  -- p ↦ B.act (G.inv (sesSection ses Q.one)) (g.toFun (Finsupp.single Q.one p)):
  have hcoc_incl : ∀ n : N.Carrier,
      ses.incl.toFun (sesCocycle ses (ses.incl.toFun n) Q.one) =
      G.mul (G.inv (sesSection ses Q.one)) (G.mul (ses.incl.toFun n) (sesSection ses Q.one)) := by
    intro n
    rw [sesCocycle_spec, (ses.exact _).mpr ⟨n, rfl⟩, Q.one_mul]
  -- Even simpler: let g_N : GModHom P (resMod ses B) be p ↦ B.act (sesSection ses Q.one) ... wait:
  -- For n ∈ N, let x = G.mul (sesSection ses Q.one) (G.mul (ses.incl.toFun n) (G.inv (sesSection ses Q.one))).
  -- Then ses.proj x = Q.one, and sesCocycle ses x Q.one = n!
  have hact_s1 : ∀ (n : N.Carrier) (p : P.Carrier),
      let x := G.mul (sesSection ses Q.one) (G.mul (ses.incl.toFun n) (G.inv (sesSection ses Q.one)))
      (indMod ses P).act x (Finsupp.single Q.one p) = Finsupp.single Q.one (P.act n p) := by
    intro n p
    dsimp
    rw [Finsupp.sum_single_index (by rw [P.act_zero', Finsupp.single_zero])]
    have hpx : ses.proj.toFun (G.mul (sesSection ses Q.one) (G.mul (ses.incl.toFun n) (G.inv (sesSection ses Q.one)))) = Q.one := by
      rw [ses.proj.map_mul, ses.proj.map_mul, ses.proj.map_inv, sesSection_spec,
          (ses.exact _).mpr ⟨n, rfl⟩, Q.one_mul, Q.mul_inv_cancel]
    have hcoc : sesCocycle ses (G.mul (sesSection ses Q.one) (G.mul (ses.incl.toFun n) (G.inv (sesSection ses Q.one)))) Q.one = n := by
      apply ses.incl_inj
      rw [sesCocycle_spec, hpx, Q.one_mul]
      rw [G.mul_assoc, ← G.mul_assoc (G.inv (sesSection ses Q.one)) (sesSection ses Q.one),
          G.inv_mul_cancel, G.one_mul, G.mul_assoc, G.inv_mul_cancel, G.mul_one]
    rw [hpx, Q.one_mul, hcoc]
  let gN : GModHom P (resMod ses B) :=
    { toFun := fun p => B.act (G.inv (sesSection ses Q.one)) (g.toFun (Finsupp.single Q.one p))
      map_add := fun p1 p2 => by
        change B.act (G.inv (sesSection ses Q.one)) (g.toFun (Finsupp.single Q.one (p1 + p2))) = _
        rw [Finsupp.single_add]
        change B.act _ (g.toFun ((indMod ses P).add _ _)) = B.add _ _
        rw [g.map_add, B.act_add]
      map_act := fun n p => by
        dsimp [resMod]
        rw [← hact_s1 n p, g.map_act, ← B.mul_act, ← B.mul_act]
        congr 1
        rw [← G.mul_assoc, G.inv_mul_cancel, G.one_mul] }
  let fN : GModHom (resMod ses A) (resMod ses B) :=
    { toFun := f.toFun, map_add := f.map_add, map_act := fun n a => f.map_act (ses.incl.toFun n) a }
  rcases hP (resMod ses A) (resMod ses B) fN hf gN with ⟨hN, hhN⟩
  -- Extend hN : P → A to hG : indMod ses P → A via single q p ↦ A.act (sesSection ses q) (hN p)
  have hzero_act : ∀ q : Q.Carrier, A.act (sesSection ses q) (hN.toFun 0) = 0 := fun q => by
    change A.act (sesSection ses q) (hN.toFun P.zero) = A.zero
    rw [hN.map_zero, A.act_zero]
  have hadd_act : ∀ (q : Q.Carrier) (p1 p2 : P.Carrier),
      A.act (sesSection ses q) (hN.toFun (p1 + p2)) =
      A.act (sesSection ses q) (hN.toFun p1) + A.act (sesSection ses q) (hN.toFun p2) := fun q p1 p2 => by
    change A.act (sesSection ses q) (hN.toFun (P.add p1 p2)) =
      A.add (A.act (sesSection ses q) (hN.toFun p1)) (A.act (sesSection ses q) (hN.toFun p2))
    rw [hN.map_add, A.act_add]
  refine ⟨{ toFun := fun v => v.sum (fun q p => A.act (sesSection ses q) (hN.toFun p))
            map_add := fun v1 v2 => Finsupp.sum_add_index' hzero_act hadd_act
            map_act := fun a v => by
              induction v using Finsupp.induction_linear with
              | zero =>
                simp only [Finsupp.sum_zero_index]
                exact (A.act_zero a).symm
              | add u w ihu ihw =>
                rw [(indMod ses P).act_add]
                rw [Finsupp.sum_add_index' hzero_act hadd_act]
                rw [Finsupp.sum_add_index' hzero_act hadd_act]
                rw [ihu, ihw]
                exact (A.act_add _ _ _).symm
              | single q p =>
                rw [indMod_act_single]
                rw [Finsupp.sum_single_index (hzero_act _)]
                rw [Finsupp.sum_single_index (hzero_act _)]
                rw [hN.map_act]
                dsimp [resMod]
                rw [← A.mul_act, ← A.mul_act, sesCocycle_spec]
                congr 1
                rw [← G.mul_assoc, G.mul_inv_cancel, G.one_mul] }, ?_⟩
  intro v
  induction v using Finsupp.induction_linear with
  | zero =>
    dsimp
    change f.toFun A.zero = g.toFun (indMod ses P).zero
    rw [f.map_zero, g.map_zero]
  | add u w ihu ihw =>
    dsimp
    rw [Finsupp.sum_add_index'
      (fun q => by change A.act _ (hN.toFun P.zero) = A.zero; rw [hN.map_zero, A.act_zero])
      (fun q _ _ => by change A.act _ (hN.toFun (P.add _ _)) = A.add _ _; rw [hN.map_add, A.act_add])]
    change f.toFun (A.add _ _) = g.toFun ((indMod ses P).add u w)
    rw [f.map_add, g.map_add, ihu, ihw]
  | single q p =>
    dsimp
    rw [Finsupp.sum_single_index (by change A.act _ (hN.toFun P.zero) = A.zero; rw [hN.map_zero, A.act_zero])]
    rw [f.map_act]
    have hfp : f.toFun (hN.toFun p) = gN.toFun p := hhN p
    rw [hfp]
    dsimp [gN]
    rw [← B.mul_act, ← g.map_act, indMod_act_single]
    have hp1 : ses.proj.toFun (G.mul (sesSection ses q) (G.inv (sesSection ses Q.one))) = q := by
      rw [ses.proj.map_mul, ses.proj.map_inv, sesSection_spec, sesSection_spec, Q.inv_one, Q.mul_one]
    have hcoc1 : sesCocycle ses (G.mul (sesSection ses q) (G.inv (sesSection ses Q.one))) Q.one = N.one := by
      apply ses.incl_inj
      rw [sesCocycle_spec, ses.incl.map_one, hp1, Q.mul_one]
      rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one, G.inv_mul_cancel]
    rw [hp1, Q.mul_one, hcoc1, P.one_act]

private lemma hasProjRes_indMod {N G Q : Grp} (ses : ShortExactSeq N G Q) {M : GModule N} {n : Nat}
    (hM : HasProjRes N M n) : HasProjRes G (indMod ses M) n := by
  induction hM with
  | zero hP => exact HasProjRes.zero (isProjective_indMod ses hP)
  | @succ M' _ P K i q hP hEx _ ih =>
    let _inst := K.toAddCommGroup
    let _inst := P.toAddCommGroup
    let _inst := M'.toAddCommGroup
    let i' : GModHom (indMod ses K) (indMod ses P) :=
      { toFun := fun v => v.mapRange i.toFun i.map_zero
        map_add := fun v1 v2 => by ext x; exact i.map_add (v1 x) (v2 x)
        map_act := fun g v => by
          induction v using Finsupp.induction_linear with
          | zero => simp [indMod]
          | add u w ihu ihw =>
            rw [(indMod ses K).act_add]
            have hmr : ∀ a b : Q.Carrier →₀ K.Carrier,
                (a + b).mapRange i.toFun i.map_zero = a.mapRange i.toFun i.map_zero + b.mapRange i.toFun i.map_zero :=
              fun a b => by ext x; exact i.map_add (a x) (b x)
            rw [hmr, ihu, ihw, hmr, (indMod ses P).act_add]
          | single q0 k =>
            rw [indMod_act_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
                indMod_act_single, i.map_act] }
    let q' : GModHom (indMod ses P) (indMod ses M') :=
      { toFun := fun v => v.mapRange q.toFun q.map_zero
        map_add := fun v1 v2 => by ext x; exact q.map_add (v1 x) (v2 x)
        map_act := fun g v => by
          induction v using Finsupp.induction_linear with
          | zero => simp [indMod]
          | add u w ihu ihw =>
            rw [(indMod ses P).act_add]
            have hmr : ∀ a b : Q.Carrier →₀ P.Carrier,
                (a + b).mapRange q.toFun q.map_zero = a.mapRange q.toFun q.map_zero + b.mapRange q.toFun q.map_zero :=
              fun a b => by ext x; exact q.map_add (a x) (b x)
            rw [hmr, ihu, ihw, hmr, (indMod ses M').act_add]
          | single q0 p =>
            rw [indMod_act_single, Finsupp.mapRange_single, Finsupp.mapRange_single,
                indMod_act_single, q.map_act] }
    refine HasProjRes.succ (indMod ses P) (indMod ses K) i' q' (isProjective_indMod ses hP) ?_ ih
    refine ⟨fun v1 v2 h => ?_, fun w => ?_, fun v => ?_⟩
    · ext x; exact hEx.inj _ _ (Finsupp.ext_iff.mp h x)
    · choose s hs using hEx.surj
      open Classical in
      refine ⟨w.mapRange (fun m => if m = M'.zero then P.zero else s m)
        (by change (if M'.zero = M'.zero then P.zero else s M'.zero) = P.zero; rw [if_pos rfl]), ?_⟩
      ext x
      dsimp [q', indMod]
      split_ifs with hm
      · rw [q.map_zero, hm]
      · exact hs (w x)
    · constructor
      · intro hv
        have hzero : ∀ x, q.toFun (v x) = M'.zero := fun x => Finsupp.ext_iff.mp hv x
        let kfun : Q.Carrier → K.Carrier := fun x => Classical.choose ((hEx.exact (v x)).mp (hzero x))
        have hk_spec : ∀ x, i.toFun (kfun x) = v x :=
          fun x => Classical.choose_spec ((hEx.exact (v x)).mp (hzero x))
        have hsupp : kfun.support ⊆ v.support := by
          intro x hx
          simp only [Function.mem_support] at hx
          rw [Finset.mem_coe, Finsupp.mem_support_iff]
          intro hvx; apply hx; apply hEx.inj; rw [hk_spec x, hvx]; exact i.map_zero.symm
        refine ⟨Finsupp.onFinset v.support kfun (fun x hx => hsupp hx), ?_⟩
        ext x
        dsimp [i', indMod]
        exact hk_spec x
      · rintro ⟨k, hk⟩
        ext x
        dsimp [q', indMod]
        rw [← Finsupp.ext_iff.mp hk x]
        exact (hEx.exact _).mpr ⟨k x, rfl⟩

-- Ind_N^G (trivialZModule N) ≅ inflateMod ses (freeMod Q PUnit)
private lemma ind_trivial_iso_inflate_free {N G Q : Grp} (ses : ShortExactSeq N G Q) :
    ∃ (f : GModHom (indMod ses (trivialZModule N)) (inflateMod ses (freeMod Q PUnit)))
      (g : GModHom (inflateMod ses (freeMod Q PUnit)) (indMod ses (trivialZModule N))),
      (∀ y, f.toFun (g.toFun y) = y) ∧ (∀ x, g.toFun (f.toFun x) = x) := by
  let _instZ : AddCommGroup (trivialZModule N).Carrier := (trivialZModule N).toAddCommGroup
  let f : GModHom (indMod ses (trivialZModule N)) (inflateMod ses (freeMod Q PUnit)) :=
    { toFun := fun v => v.sum (fun q c => Finsupp.single (q, PUnit.unit) (c : Int))
      map_add := fun _ _ =>
        Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _)
      map_act := fun g v => by
        induction v using Finsupp.induction_linear with
        | zero => simp [inflateMod, freeMod]
        | add u w ihu ihw =>
          rw [(indMod ses (trivialZModule N)).act_add]
          rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
              Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
              ihu, ihw]
          exact ((inflateMod ses (freeMod Q PUnit)).act_add _ _ _).symm
        | single q c =>
          rw [indMod_act_single]
          dsimp [inflateMod, freeMod, trivialZModule]
          erw [Finsupp.sum_single_index (Finsupp.single_zero _),
               Finsupp.sum_single_index (Finsupp.single_zero _),
               Finsupp.sum_single_index (Finsupp.single_zero _)] }
  let g : GModHom (inflateMod ses (freeMod Q PUnit)) (indMod ses (trivialZModule N)) :=
    { toFun := fun v => v.sum (fun p c => Finsupp.single p.1 (c : (trivialZModule N).Carrier))
      map_add := fun _ _ =>
        Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _)
      map_act := fun a v => by
        induction v using Finsupp.induction_linear with
        | zero => simp [indMod]
        | add u w ihu ihw =>
          rw [(inflateMod ses (freeMod Q PUnit)).act_add]
          rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
              Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
              ihu, ihw]
          exact ((indMod ses (trivialZModule N)).act_add _ _ _).symm
        | single p c =>
          rcases p with ⟨q, ⟨⟩⟩
          dsimp [inflateMod, freeMod, indMod]
          erw [Finsupp.sum_single_index (Finsupp.single_zero _),
               Finsupp.sum_single_index (Finsupp.single_zero _),
               Finsupp.sum_single_index (Finsupp.single_zero _),
               Finsupp.sum_single_index (Finsupp.single_zero _)]
          rfl }
  refine ⟨f, g, fun y => ?_, fun x => ?_⟩
  · induction y using Finsupp.induction_linear with
    | zero => simp [f, g]
    | add u w ihu ihw =>
      change f.toFun (g.toFun ((inflateMod ses (freeMod Q PUnit)).add u w)) = _
      rw [g.map_add, f.map_add, ihu, ihw]
    | single p c =>
      rcases p with ⟨q, ⟨⟩⟩
      dsimp [f, g]
      erw [Finsupp.sum_single_index (Finsupp.single_zero _),
           Finsupp.sum_single_index (Finsupp.single_zero _)]
  · induction x using Finsupp.induction_linear with
    | zero => simp [f, g]
    | add u w ihu ihw =>
      change g.toFun (f.toFun ((indMod ses (trivialZModule N)).add u w)) = _
      rw [f.map_add, g.map_add, ihu, ihw]
    | single q c =>
      dsimp [f, g]
      erw [Finsupp.sum_single_index (Finsupp.single_zero _),
           Finsupp.sum_single_index (Finsupp.single_zero _)]

-- If cdLe N a and P is projective over Q, then HasProjRes G (inflateMod ses P) a
private lemma hasProjRes_inflate_of_proj {N G Q : Grp} (ses : ShortExactSeq N G Q) {a : Nat}
    (hN : cdLe N a) {R : GModule Q} (hR : IsProjective Q R) :
    HasProjRes G (inflateMod ses R) a := by
  have hInd : HasProjRes G (indMod ses (trivialZModule N)) a := hasProjRes_indMod ses hN
  rcases ind_trivial_iso_inflate_free ses with ⟨f, g, hfg, hgf⟩
  have hFree1 : HasProjRes G (inflateMod ses (freeMod Q PUnit)) a :=
    hasProjRes_of_iso f g hfg hgf hInd
  -- R is a direct summand of freeMod Q R.Carrier ≅ directSumMod R.Carrier (freeMod Q PUnit)
  rcases exists_free_presentation R with ⟨F, K, i, q, _, hEx⟩
  -- Actually freeMod Q R.Carrier directly:
  let F' := freeMod Q R.Carrier
  let q' : GModHom F' R := freeModLift (G := Q) (fun r => r)
  have hq'_surj : ∀ r : R.Carrier, ∃ p : F'.Carrier, q'.toFun p = r := fun r => by
    refine ⟨Finsupp.single (Q.one, r) 1, ?_⟩
    let _inst := R.toAddCommGroup
    rw [freeModLift_single, one_zsmul, R.one_act]
  rcases hR F' R q' hq'_surj (GModHom.id R) with ⟨s, hs⟩
  dsimp [GModHom.id] at hs
  -- F' ≅ R × kerMod q'
  let toProd : GModHom F' (prodMod R (kerMod q')) :=
    { toFun := fun x => (q'.toFun x, ⟨F'.add x (F'.neg (s.toFun (q'.toFun x))), by
        rw [q'.map_add, q'.map_neg, hs, R.add_neg_cancel]⟩)
      map_add := fun x y => by
        apply Prod.ext
        · exact q'.map_add x y
        · apply Subtype.ext; dsimp [prodMod, kerMod]
          rw [q'.map_add, s.map_add, F'.neg_add]
          rw [F'.add_assoc, ← F'.add_assoc y, F'.add_comm y, F'.add_assoc, ← F'.add_assoc]
      map_act := fun g x => by
        apply Prod.ext
        · exact q'.map_act g x
        · apply Subtype.ext; dsimp [prodMod, kerMod]
          rw [q'.map_act, s.map_act, F'.act_add, F'.act_neg] }
  let fromProd : GModHom (prodMod R (kerMod q')) F' :=
    { toFun := fun p => F'.add (s.toFun p.1) p.2.1
      map_add := fun p1 p2 => by
        dsimp [prodMod, kerMod]; rw [s.map_add]
        rw [F'.add_assoc, ← F'.add_assoc (s.toFun p2.1), F'.add_comm (s.toFun p2.1),
            F'.add_assoc, ← F'.add_assoc]
      map_act := fun g p => by dsimp [prodMod, kerMod]; rw [s.map_act, F'.act_add] }
  have htf : ∀ p, toProd.toFun (fromProd.toFun p) = p := fun ⟨r, ⟨k, hk⟩⟩ => by
    apply Prod.ext
    · dsimp [toProd, fromProd]; rw [q'.map_add, hs, hk, R.add_zero]
    · apply Subtype.ext; dsimp [toProd, fromProd]
      rw [q'.map_add, hs, hk, R.add_zero, F'.add_comm (s.toFun r) k,
          F'.add_assoc, F'.add_neg_cancel, F'.add_zero]
  have hft : ∀ x, fromProd.toFun (toProd.toFun x) = x := fun x => by
    dsimp [toProd, fromProd]
    rw [F'.add_comm (s.toFun (q'.toFun x)), F'.add_assoc, F'.neg_add_cancel, F'.add_zero]
  -- inflateMod ses F' ≅ directSumMod R.Carrier (inflateMod ses (freeMod Q PUnit))
  let toDS : GModHom (inflateMod ses F') (directSumMod R.Carrier (inflateMod ses (freeMod Q PUnit))) :=
    { toFun := fun v => v.sum (fun p c => Finsupp.single p.2 (Finsupp.single (p.1, PUnit.unit) c))
      map_add := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])
      map_act := fun a v => by
        induction v using Finsupp.induction_linear with
        | zero => simp [inflateMod, F', freeMod, directSumMod]
        | add u w ihu ihw =>
          rw [(inflateMod ses F').act_add]
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]
          rw [Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [Finsupp.single_add])]
          rw [ihu, ihw]
          exact ((directSumMod R.Carrier (inflateMod ses (freeMod Q PUnit))).act_add _ _ _).symm
        | single p c =>
          rcases p with ⟨q0, r⟩
          dsimp [inflateMod, F', freeMod, directSumMod]
          rw [Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp),
              Finsupp.mapRange_single,
              Finsupp.sum_single_index (by simp)] }
  let fromDS : GModHom (directSumMod R.Carrier (inflateMod ses (freeMod Q PUnit))) (inflateMod ses F') :=
    { toFun := fun v => v.sum (fun r w => w.sum (fun p c => Finsupp.single (p.1, r) c))
      map_add := fun _ _ => Finsupp.sum_add_index' (fun _ => by simp)
        (fun _ _ _ => Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _))
      map_act := fun a v => by
        induction v using Finsupp.induction_linear with
        | zero => simp [inflateMod, F', freeMod]
        | add u w ihu ihw =>
          rw [(directSumMod R.Carrier (inflateMod ses (freeMod Q PUnit))).act_add]
          rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _))]
          rw [Finsupp.sum_add_index' (fun _ => by simp)
            (fun _ _ _ => Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _))]
          rw [ihu, ihw]
          exact ((inflateMod ses F').act_add _ _ _).symm
        | single r w =>
          dsimp [inflateMod, freeMod, directSumMod]
          rw [Finsupp.mapRange_single, Finsupp.sum_single_index (by simp),
              Finsupp.sum_single_index (by simp)]
          induction w using Finsupp.induction_linear with
          | zero => simp [F', freeMod]
          | add w1 w2 ih1 ih2 =>
            rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
                Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
                Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
                ih1, ih2]
            exact (F'.act_add _ _ _).symm
          | single p c =>
            dsimp [F', freeMod]
            rw [Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _)] }
  have hDS1 : ∀ v, toDS.toFun (fromDS.toFun v) = v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp [toDS, fromDS]
    | add u w ihu ihw =>
      change toDS.toFun (fromDS.toFun ((directSumMod R.Carrier (inflateMod ses (freeMod Q PUnit))).add u w)) = _
      rw [fromDS.map_add, toDS.map_add, ihu, ihw]
    | single r w =>
      dsimp [fromDS]
      rw [Finsupp.sum_single_index (by simp)]
      induction w using Finsupp.induction_linear with
      | zero => simp [toDS]
      | add w1 w2 ih1 ih2 =>
        rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _)]
        change toDS.toFun ((inflateMod ses F').add _ _) = _
        rw [toDS.map_add, ih1, ih2, Finsupp.single_add]
      | single p c =>
        rcases p with ⟨q0, ⟨⟩⟩
        rw [Finsupp.sum_single_index (Finsupp.single_zero _)]
        dsimp [toDS]
        rw [Finsupp.sum_single_index (by simp)]
  have hDS2 : ∀ v, fromDS.toFun (toDS.toFun v) = v := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp [toDS, fromDS]
    | add u w ihu ihw =>
      change fromDS.toFun (toDS.toFun ((inflateMod ses F').add u w)) = _
      rw [toDS.map_add, fromDS.map_add, ihu, ihw]
    | single p c =>
      rcases p with ⟨q0, r⟩
      dsimp [toDS, fromDS]
      rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
          Finsupp.sum_single_index (Finsupp.single_zero _)]
  have hF' : HasProjRes G (inflateMod ses F') a :=
    hasProjRes_of_iso fromDS toDS hDS2 hDS1 (hasProjRes_directSumMod R.Carrier hFree1)
  have hProd : HasProjRes G (prodMod (inflateMod ses R) (inflateMod ses (kerMod q'))) a :=
    hasProjRes_of_iso (inflateHom ses toProd) (inflateHom ses fromProd) htf hft hF'
  exact hasProjRes_of_prod hProd

-- Main subadditivity of cdLe
private lemma cdLe_extension {N G Q : Grp} (ses : ShortExactSeq N G Q) {a b : Nat}
    (hN : cdLe N a) (hQ : cdLe Q b) : cdLe G (a + b) := by
  have hgen : ∀ (L : GModule Q) (k : Nat), HasProjRes Q L k → HasProjRes G (inflateMod ses L) (a + k) := by
    intro L k hL
    induction hL with
    | zero hP =>
      exact hasProjRes_inflate_of_proj ses hN hP
    | succ P K i q hP hEx _ ih =>
      exact hasProjRes_dim_shift (inflateHom ses i) (inflateHom ses q) (inflate_shortExact ses hEx)
        (hasProjRes_inflate_of_proj ses hN hP) ih
  exact hgen (trivialZModule Q) b hQ

-- Subadditivity of vcdLe
private lemma vcdLe_extension {N G Q : Grp} (ses : ShortExactSeq N G Q) {a b : Nat}
    (hN : cdLe N a) (hQ : vcdLe Q b) : vcdLe G (a + b) := by
  rcases hQ with ⟨HQ, ⟨lQ, hlQ⟩, hcdHQ⟩
  let HG : Subgroup G :=
    { mem := fun g => HQ.mem (ses.proj.toFun g)
      one_mem := by rw [ses.proj.map_one]; exact HQ.one_mem
      mul_mem := fun ha hb => by rw [ses.proj.map_mul]; exact HQ.mul_mem ha hb
      inv_mem := fun ha => by rw [ses.proj.map_inv]; exact HQ.inv_mem ha }
  have hfin : FiniteIndex HG := by
    refine ⟨lQ.map (sesSection ses), fun g => ?_⟩
    rcases hlQ (ses.proj.toFun g) with ⟨r, hr, hmem⟩
    refine ⟨sesSection ses r, List.mem_map_of_mem hr, ?_⟩
    dsimp [HG]
    rw [ses.proj.map_mul, ses.proj.map_inv, sesSection_spec]
    exact hmem
  let sesH : ShortExactSeq N HG.toGrp HQ.toGrp :=
    { incl := { toFun := fun n => ⟨ses.incl.toFun n, by
                  dsimp [HG]; rw [(ses.exact _).mpr ⟨n, rfl⟩]; exact HQ.one_mem⟩
                map_mul := fun _ _ => Subtype.ext (ses.incl.map_mul _ _) }
      proj := { toFun := fun g => ⟨ses.proj.toFun g.1, g.2⟩
                map_mul := fun _ _ => Subtype.ext (ses.proj.map_mul _ _) }
      incl_inj := fun _ _ h => ses.incl_inj _ _ (congrArg Subtype.val h)
      proj_surj := fun ⟨q, hq⟩ => by
        rcases ses.proj_surj q with ⟨g, hg⟩
        exact ⟨⟨g, by dsimp [HG]; rw [hg]; exact hq⟩, Subtype.ext hg⟩
      exact := fun ⟨g, hg⟩ => by
        constructor
        · intro h
          rcases (ses.exact g).mp (congrArg Subtype.val h) with ⟨n, hn⟩
          exact ⟨n, Subtype.ext hn⟩
        · rintro ⟨n, hn⟩
          exact Subtype.ext ((ses.exact g).mpr ⟨n, congrArg Subtype.val hn⟩) }
  exact ⟨HG, hfin, cdLe_extension sesH hN hcdHQ⟩

-- ============================================================================
-- Section 5: cd(ℤ) ≤ 1 and IteratedCd1Ext
-- ============================================================================

private lemma cdLe_intGrp_one : cdLe intGrp 1 := by
  let P : GModule intGrp :=
    { Carrier := Int →₀ Int
      add := (· + ·)
      zero := 0
      neg := (- ·)
      add_assoc := fun a b c => add_assoc a b c
      zero_add := fun a => zero_add a
      add_comm := fun a b => add_comm a b
      neg_add_cancel := fun a => neg_add_cancel a
      act := fun (g : Int) (f : Int →₀ Int) => f.sum (fun k c => Finsupp.single (g + k) c)
      one_act := fun f => by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add u w ihu ihw =>
          rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _), ihu, ihw]
        | single k c =>
          rw [Finsupp.sum_single_index (Finsupp.single_zero _)]
          change Finsupp.single ((0 : Int) + k) c = Finsupp.single k c
          rw [Int.zero_add]
      mul_act := fun (g h : Int) (f : Int →₀ Int) => by
        induction f using Finsupp.induction_linear with
        | zero => simp
        | add u w ihu ihw =>
          rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
              Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
              Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
              ihu, ihw]
        | single k c =>
          rw [Finsupp.sum_single_index (Finsupp.single_zero _),
              Finsupp.sum_single_index (Finsupp.single_zero _),
              Finsupp.sum_single_index (Finsupp.single_zero _)]
          change Finsupp.single ((g + h) + k) c = Finsupp.single (g + (h + k)) c
          rw [Int.add_assoc]
      act_add := fun (g : Int) f1 f2 =>
        Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _) }
  have hP_proj : IsProjective intGrp P := by
    let toF : GModHom P (freeMod intGrp PUnit) :=
      { toFun := fun f => f.sum (fun k c => Finsupp.single ((k : intGrp.Carrier), PUnit.unit) c)
        map_add := fun _ _ => Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _)
        map_act := fun g f => by
          induction f using Finsupp.induction_linear with
          | zero => simp [P]
          | add u w ihu ihw =>
            rw [P.act_add]
            change (P.act g u + P.act g w).sum _ = _
            rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
                Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
                ihu, ihw]
            exact ((freeMod intGrp PUnit).act_add _ _ _).symm
          | single k c =>
            dsimp [P, freeMod]
            rw [Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _)]
            rfl }
    let fromF : GModHom (freeMod intGrp PUnit) P :=
      { toFun := fun f => f.sum (fun p c => Finsupp.single (p.1 : Int) c)
        map_add := fun _ _ => Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _)
        map_act := fun g f => by
          induction f using Finsupp.induction_linear with
          | zero => simp [P]
          | add u w ihu ihw =>
            rw [(freeMod intGrp PUnit).act_add]
            change ((freeMod intGrp PUnit).act g u + (freeMod intGrp PUnit).act g w).sum _ = _
            rw [Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
                Finsupp.sum_add_index' (fun _ => Finsupp.single_zero _) (fun _ _ _ => Finsupp.single_add _ _ _),
                ihu, ihw]
            exact (P.act_add _ _ _).symm
          | single p c =>
            rcases p with ⟨a, ⟨⟩⟩
            dsimp [P, freeMod, intGrp]
            rw [Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _),
                Finsupp.sum_single_index (Finsupp.single_zero _)] }
    refine isProjective_of_retract (isProjective_freeMod intGrp PUnit) toF fromF fun f => ?_
    induction f using Finsupp.induction_linear with
    | zero => simp [toF, fromF]
    | add u w ihu ihw =>
      change fromF.toFun (toF.toFun (P.add u w)) = _
      rw [toF.map_add, fromF.map_add, ihu, ihw]
    | single k c =>
      dsimp [toF, fromF]
      rw [Finsupp.sum_single_index (Finsupp.single_zero _),
          Finsupp.sum_single_index (Finsupp.single_zero _)]
  let sumInt : (Int →₀ Int) → Int := fun f => f.sum (fun _ c => c)
  let q : GModHom P (trivialZModule intGrp) :=
    { toFun := sumInt
      map_add := fun f1 f2 => by
        change sumInt (f1 + f2) = sumInt f1 + sumInt f2
        exact Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)
      map_act := fun g f => by
        induction f using Finsupp.induction_linear with
        | zero => simp [sumInt, P, trivialZModule]
        | add u w ihu ihw =>
          rw [P.act_add]
          change sumInt (P.act g u + P.act g w) = sumInt (u + w)
          dsimp [sumInt]
          rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
              Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
          exact congrArg₂ (· + ·) ihu ihw
        | single k c =>
          dsimp [sumInt, P, trivialZModule]
          rw [Finsupp.sum_single_index (Finsupp.single_zero _),
              Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl] }
  let oneZ : intGrp.Carrier := (1 : Int)
  let i : GModHom P P :=
    { toFun := fun f => P.add (P.act oneZ f) (P.neg f)
      map_add := fun f1 f2 => by
        rw [P.act_add, P.neg_add]
        rw [P.add_assoc, ← P.add_assoc (P.act oneZ f2), P.add_comm (P.act oneZ f2),
            P.add_assoc, ← P.add_assoc]
      map_act := fun g f => by
        rw [P.act_add, P.act_neg, ← P.mul_act, ← P.mul_act]
        congr 2
        exact Int.add_comm oneZ g }
  have hi_apply : ∀ (f : Int →₀ Int) (k : Int), i.toFun f k = f (k - 1) - f k := by
    intro f k
    have hact_k : (P.act oneZ f) k = f (k - 1) := by
      induction f using Finsupp.induction_linear with
      | zero => simp [P]
      | add u w ihu ihw =>
        rw [P.act_add]
        change (P.act oneZ u + P.act oneZ w) k = (u + w) (k - 1)
        rw [Finsupp.add_apply, Finsupp.add_apply, ihu, ihw]
      | single a c =>
        dsimp [P, oneZ]
        rw [Finsupp.sum_single_index (Finsupp.single_zero _)]
        simp only [Finsupp.single_apply]
        by_cases h : (1 : Int) + a = k
        · have h' : a = k - 1 := by omega
          rw [if_pos h, if_pos h']
        · have h' : a ≠ k - 1 := by omega
          rw [if_neg h, if_neg h']
    change (P.act oneZ f + -f) k = f (k - 1) - f k
    rw [Finsupp.add_apply, Finsupp.neg_apply, hact_k]
    omega
  have hi_inj : ∀ f1 f2, i.toFun f1 = i.toFun f2 → f1 = f2 := by
    intro f1 f2 h
    have hdiff : ∀ k : Int, (f1 - f2) (k - 1) = (f1 - f2) k := by
      intro k
      have hk := Finsupp.ext_iff.mp h k
      rw [hi_apply, hi_apply] at hk
      rw [Finsupp.sub_apply, Finsupp.sub_apply]
      omega
    have hconst : ∀ (n : Nat) (k : Int), (f1 - f2) (k + (n : Int)) = (f1 - f2) k := by
      intro n
      induction n with
      | zero => intro k; simp
      | succ n ih =>
        intro k
        have h1 := hdiff (k + ((n + 1 : Nat) : Int))
        have h2 : k + ((n + 1 : Nat) : Int) - 1 = k + (n : Int) := by omega
        rw [h2] at h1
        rw [← h1, ih]
    have hzero : ∀ k : Int, (f1 - f2) k = 0 := by
      intro k
      by_cases hne : (f1 - f2).support.Nonempty
      · let M : Int := (f1 - f2).support.max' hne + 1
        by_cases hkM : k ≤ M
        · obtain ⟨n, hn⟩ : ∃ n : Nat, k + (n : Int) = M := ⟨(M - k).toNat, by omega⟩
          rw [← hconst n k, hn]
          by_contra hnz
          have hmem : M ∈ (f1 - f2).support := Finsupp.mem_support_iff.mpr hnz
          have hle := Finset.le_max' (f1 - f2).support M hmem
          omega
        · by_contra hnz
          have hmem : k ∈ (f1 - f2).support := Finsupp.mem_support_iff.mpr hnz
          have hle := Finset.le_max' (f1 - f2).support k hmem
          omega
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        by_contra hnz
        have hmem : k ∈ (f1 - f2).support := Finsupp.mem_support_iff.mpr hnz
        rw [hne] at hmem
        exact Finset.notMem_empty k hmem
    ext k
    have := hzero k
    rw [Finsupp.sub_apply] at this
    omega
  have hq_surj : ∀ z : Int, ∃ f : P.Carrier, q.toFun f = z := fun z => by
    refine ⟨Finsupp.single (0 : Int) z, ?_⟩
    dsimp [q, sumInt]
    rw [Finsupp.sum_single_index rfl]
  have hexact : ∀ f : P.Carrier, q.toFun f = (trivialZModule intGrp).zero ↔ ∃ g : P.Carrier, i.toFun g = f := by
    intro f
    constructor
    · intro hq0
      let gfun : Int → Int := fun k => - (f.support.filter (fun j => j ≤ k)).sum (fun j => f j)
      have hg_step : ∀ k : Int, gfun (k - 1) - gfun k = f k := by
        intro k
        dsimp [gfun]
        by_cases hmem : k ∈ f.support
        · have hpart : f.support.filter (fun j => j ≤ k) =
              insert k (f.support.filter (fun j => j ≤ k - 1)) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨ha, hle⟩
              by_cases hak : a = k
              · left; exact hak
              · right; exact ⟨ha, by omega⟩
            · rintro (rfl | ⟨ha, hle⟩)
              · exact ⟨hmem, le_refl _⟩
              · exact ⟨ha, by omega⟩
          have hnotmem : k ∉ f.support.filter (fun j => j ≤ k - 1) := by
            simp only [Finset.mem_filter]; omega
          rw [hpart, Finset.sum_insert hnotmem]
          omega
        · have hf0 : f k = 0 := Finsupp.notMem_support_iff.mp hmem
          have hpart : f.support.filter (fun j => j ≤ k) = f.support.filter (fun j => j ≤ k - 1) := by
            ext a
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨ha, hle⟩
              refine ⟨ha, ?_⟩
              by_cases hak : a = k
              · subst hak; exact absurd ha hmem
              · omega
            · rintro ⟨ha, hle⟩; exact ⟨ha, by omega⟩
          rw [hpart, hf0]; omega
      by_cases hne : f.support.Nonempty
      · let lo := f.support.min' hne
        let hi := f.support.max' hne
        let box : Finset Int := Finset.Icc lo hi
        have hg_supp : ∀ k : Int, gfun k ≠ 0 → k ∈ box := by
          intro k hnz
          by_cases hlo : k < lo
          · exfalso; apply hnz; dsimp [gfun]
            have hemp : f.support.filter (fun j => j ≤ k) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro j hj
              have := Finset.min'_le f.support j hj
              omega
            rw [hemp, Finset.sum_empty]; rfl
          · by_cases hhi : hi < k
            · exfalso; apply hnz; dsimp [gfun]
              have hall : f.support.filter (fun j => j ≤ k) = f.support := by
                rw [Finset.filter_eq_self]
                intro j hj
                have := Finset.le_max' f.support j hj
                omega
              rw [hall]
              change - (sumInt f) = 0
              have hq0' : sumInt f = 0 := hq0
              rw [hq0']; rfl
            · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        refine ⟨Finsupp.onFinset box gfun hg_supp, ?_⟩
        ext k
        rw [hi_apply, Finsupp.onFinset_apply, Finsupp.onFinset_apply, hg_step k]
      · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hne
        refine ⟨0, ?_⟩
        rw [hne, i.map_zero]
    · rintro ⟨g, rfl⟩
      dsimp [i]
      rw [q.map_add, q.map_act, q.map_neg]
      dsimp [trivialZModule]
      omega
  exact HasProjRes.succ P P i q hP_proj ⟨hi_inj, hq_surj, hexact⟩ (HasProjRes.zero hP_proj)

private lemma cdLe_of_iteratedCd1Ext (k : Nat) (G : Grp) (h : IteratedCd1Ext k G) : cdLe G k := by
  induction h with
  | base G h0 => exact h0
  | @step k N G Q ses hN _ ih =>
    have := cdLe_extension ses hN ih
    rwa [Nat.add_comm] at this

-- ============================================================================
-- Section 6: Harer vcd arithmetic (Part 3)
-- ============================================================================

private lemma part3 :
    (∀ g n k : Nat, n ≥ 1 → surfaceEulerChar g n < 0 → k ≥ 1 →
      harerVcd g (n + k) = surfaceBraidCd g n k + harerVcd g n) ∧
    (∀ g k : Nat, g ≥ 2 → k ≥ 1 →
      harerVcd g k = surfaceBraidCd g 0 k + harerVcd g 0) ∧
    (∀ n k : Nat, n ≥ 1 → surfaceEulerChar 0 n ≥ 0 → k ≥ 1 →
      harerVcd 0 (n + k) ≤ surfaceBraidCd 0 n k + harerVcd 0 n) ∧
    (∀ k : Nat, k ≥ 2 → harerVcd 0 (1 + k) < surfaceBraidCd 0 1 k + harerVcd 0 1) ∧
    (∀ k : Nat, k ≥ 1 → harerVcd 0 (2 + k) < surfaceBraidCd 0 2 k + harerVcd 0 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g n k hn hchi hk
    unfold surfaceEulerChar at hchi
    match g with
    | 0 =>
      simp only [harerVcd, surfaceBraidCd]
      split_ifs <;> omega
    | 1 =>
      simp only [harerVcd, surfaceBraidCd]
      split_ifs <;> omega
    | g' + 2 =>
      simp only [harerVcd, surfaceBraidCd]
      split_ifs <;> omega
  · intro g k hg hk
    match g with
    | 0 => omega
    | 1 => omega
    | g' + 2 =>
      simp [harerVcd, surfaceBraidCd]
      split_ifs <;> omega
  · intro n k hn hchi hk
    unfold surfaceEulerChar at hchi
    simp [harerVcd, surfaceBraidCd]
    split_ifs <;> omega
  · intro k hk
    simp [harerVcd, surfaceBraidCd]
    omega
  · intro k hk
    simp [harerVcd, surfaceBraidCd]
    omega

end OMA.S_mo_410587

theorem OMA.solution : type_of% @OMA.S_mo_410587.main :=
  ⟨fun _ _ _ ses _ _ => ⟨OMA.S_mo_410587.cdLe_extension ses, OMA.S_mo_410587.vcdLe_extension ses⟩,
   ⟨OMA.S_mo_410587.cdLe_intGrp_one, OMA.S_mo_410587.cdLe_of_iteratedCd1Ext⟩,
   OMA.S_mo_410587.part3⟩
