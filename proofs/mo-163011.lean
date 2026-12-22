import OMAStatements.S_mo_163011

open OMA.S_mo_163011

namespace OMA.P_mo_163011

local instance {G : FiniteGroup} {S : GSimplicialSet G} {k : Nat} : DecidableEq (S.simplex k) := S.dec k
local instance {G : FiniteGroup} {S : GSimplicialSet G} {k : Nat} : DecidableEq (Orbit S k) := orbitDecEq S k

/-! ## Section 1: Basic AbGroup, nsmul, finSum, and Homology lemmas -/

private theorem ab_add_zero (A : AbGroup) (a : A.Carrier) : A.add a A.zero = a :=
  Eq.trans (A.add_comm a A.zero) (A.zero_add a)

private theorem ab_add_neg_cancel (A : AbGroup) (a : A.Carrier) : A.add a (A.neg a) = A.zero :=
  Eq.trans (A.add_comm a (A.neg a)) (A.neg_add_cancel a)

private theorem ab_left_cancel (A : AbGroup) {a b c : A.Carrier} (h : A.add a b = A.add a c) : b = c := by
  have h1 := congrArg (A.add (A.neg a)) h
  rw [← A.add_assoc, ← A.add_assoc, A.neg_add_cancel, A.zero_add, A.zero_add] at h1
  exact h1

private theorem ab_neg_zero (A : AbGroup) : A.neg A.zero = A.zero := by
  have h : A.add A.zero (A.neg A.zero) = A.add A.zero A.zero := by
    rw [ab_add_neg_cancel, A.zero_add]
  exact ab_left_cancel A h

private theorem ab_neg_add (A : AbGroup) (a b : A.Carrier) :
    A.neg (A.add a b) = A.add (A.neg a) (A.neg b) := by
  have h : A.add (A.add a b) (A.neg (A.add a b)) =
      A.add (A.add a b) (A.add (A.neg a) (A.neg b)) := by
    rw [ab_add_neg_cancel, A.add_assoc a b, ← A.add_assoc b (A.neg a),
      A.add_comm b (A.neg a), A.add_assoc (A.neg a), ab_add_neg_cancel,
      ab_add_zero, ab_add_neg_cancel]
  exact ab_left_cancel A h

private theorem abHom_map_zero {A B : AbGroup} (f : AbHom A B) : f.toFun A.zero = B.zero := by
  have h := f.map_add A.zero A.zero
  rw [A.zero_add] at h
  have h2 : B.add (f.toFun A.zero) B.zero = B.add (f.toFun A.zero) (f.toFun A.zero) :=
    Eq.trans (ab_add_zero B _) h
  exact (ab_left_cancel B h2).symm

private theorem abHom_map_neg {A B : AbGroup} (f : AbHom A B) (x : A.Carrier) :
    f.toFun (A.neg x) = B.neg (f.toFun x) := by
  have h : B.add (f.toFun x) (f.toFun (A.neg x)) = B.add (f.toFun x) (B.neg (f.toFun x)) := by
    rw [← f.map_add, ab_add_neg_cancel, abHom_map_zero, ab_add_neg_cancel]
  exact ab_left_cancel B h

private theorem nsmul_zero (A : AbGroup) : ∀ k, nsmul A k A.zero = A.zero
  | 0 => rfl
  | k + 1 => by dsimp only [nsmul]; rw [nsmul_zero A k, A.zero_add]

private theorem nsmul_add (A : AbGroup) : ∀ k (x y : A.Carrier),
    nsmul A k (A.add x y) = A.add (nsmul A k x) (nsmul A k y)
  | 0, _, _ => (A.zero_add A.zero).symm
  | k + 1, x, y => by
      dsimp only [nsmul]
      rw [nsmul_add A k x y]
      rw [A.add_assoc, ← A.add_assoc (nsmul A k y), A.add_comm (nsmul A k y), A.add_assoc, ← A.add_assoc]

private theorem nsmul_neg (A : AbGroup) : ∀ k (x : A.Carrier),
    nsmul A k (A.neg x) = A.neg (nsmul A k x)
  | 0, _ => (ab_neg_zero A).symm
  | k + 1, x => by
      dsimp only [nsmul]
      rw [nsmul_neg A k x, ab_neg_add]

private theorem nsmul_hom {A B : AbGroup} (f : AbHom A B) : ∀ k (x : A.Carrier),
    f.toFun (nsmul A k x) = nsmul B k (f.toFun x)
  | 0, _ => abHom_map_zero f
  | k + 1, x => by dsimp only [nsmul]; rw [f.map_add, nsmul_hom f k x]

private theorem finSum_congr (A : AbGroup) {n : Nat} {f g : Fin n → A.Carrier}
    (h : ∀ i, f i = g i) : finSum A n f = finSum A n g :=
  congrArg (finSum A n) (funext h)

private theorem finSum_const (A : AbGroup) : ∀ k (x : A.Carrier),
    finSum A k (fun _ => x) = nsmul A k x
  | 0, _ => rfl
  | k + 1, x => by dsimp only [finSum, nsmul]; rw [finSum_const A k x]

private theorem finSum_hom {A B : AbGroup} (f : AbHom A B) : ∀ n (g : Fin n → A.Carrier),
    f.toFun (finSum A n g) = finSum B n (fun i => f.toFun (g i))
  | 0, _ => abHom_map_zero f
  | n + 1, g => by dsimp only [finSum]; rw [f.map_add, finSum_hom f n]

private theorem finSum_zero (A : AbGroup) : ∀ n (f : Fin n → A.Carrier),
    (∀ i, f i = A.zero) → finSum A n f = A.zero
  | 0, _, _ => rfl
  | n + 1, f, h => by
      dsimp only [finSum]
      rw [finSum_zero A n _ (fun i => h _), h _, A.zero_add]

private theorem finSum_add (A : AbGroup) : ∀ n (f g : Fin n → A.Carrier),
    finSum A n (fun i => A.add (f i) (g i)) = A.add (finSum A n f) (finSum A n g)
  | 0, _, _ => (A.zero_add A.zero).symm
  | n + 1, f, g => by
      dsimp only [finSum]
      rw [finSum_add A n]
      rw [A.add_assoc, ← A.add_assoc (finSum A n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        A.add_comm (finSum A n (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)),
        A.add_assoc, ← A.add_assoc]

private def cycleNsmul (C : ChainComplex) (n : Nat) : Nat → Cycle C n → Cycle C n
  | 0, _ => cycleZero C n
  | k + 1, x => cycleAdd C n (cycleNsmul C n k x) x

private theorem cycleZero_val (C : ChainComplex) (n : Nat) :
    (cycleZero C n).1 = (C.obj n).zero := by cases n <;> rfl

private theorem cycleAdd_val (C : ChainComplex) (n : Nat) (x y : Cycle C n) :
    (cycleAdd C n x y).1 = (C.obj n).add x.1 y.1 := by cases n <;> rfl

private theorem cycleNsmul_val (C : ChainComplex) (n : Nat) : ∀ k (x : Cycle C n),
    (cycleNsmul C n k x).1 = nsmul (C.obj n) k x.1
  | 0, _ => cycleZero_val C n
  | k + 1, x => by dsimp only [cycleNsmul, nsmul]; rw [cycleAdd_val, cycleNsmul_val C n k x]

private theorem homologyNsmul_mk (C : ChainComplex) (n : Nat) : ∀ k (x : Cycle C n),
    homologyNsmul C n k (Quotient.mk (homologySetoid C n) x) =
      Quotient.mk (homologySetoid C n) (cycleNsmul C n k x)
  | 0, _ => rfl
  | k + 1, x => by
      dsimp only [homologyNsmul]
      rw [homologyNsmul_mk C n k x]
      rfl

private theorem homologyFixedNsmul_val {G : FiniteGroup} (C : GChainComplex G) (n : Nat) :
    ∀ k (z : HomologyFixed C n),
      (homologyFixedNsmul C n k z).1 = homologyNsmul C.toChainComplex n k z.1
  | 0, _ => rfl
  | k + 1, z => by
      dsimp only [homologyFixedNsmul, homologyNsmul]
      rw [homologyFixedNsmul_val C n k z]

private theorem fixed_nsmul_val {G : FiniteGroup} (C : GChainComplex G) (n : Nat) :
    ∀ k (x : (fixedObj C n).Carrier),
      (nsmul (fixedObj C n) k x).1 = nsmul (C.obj n) k x.1
  | 0, _ => rfl
  | k + 1, x => by
      change (C.obj n).add (nsmul (fixedObj C n) k x).1 x.1 = (C.obj n).add (nsmul (C.obj n) k x.1) x.1
      rw [fixed_nsmul_val C n k x]

private theorem inclHomology_add {G : FiniteGroup} (C : GChainComplex G) (n : Nat)
    (y1 y2 : Homology (fixedComplex C) n) :
    (inclHomology C n (homologyAdd (fixedComplex C) n y1 y2)).1 =
      homologyAdd C.toChainComplex n (inclHomology C n y1).1 (inclHomology C n y2).1 := by
  rcases Quotient.exists_rep y1 with ⟨x1, rfl⟩
  rcases Quotient.exists_rep y2 with ⟨x2, rfl⟩
  apply Quotient.sound
  refine ⟨(C.obj (n + 1)).zero, ?_⟩
  rw [abHom_map_zero]
  have h1 : ((cycleAdd (fixedComplex C) n x1 x2).1).1 = (C.obj n).add x1.1.1 x2.1.1 := by
    cases n <;> rfl
  have h2 : (cycleAdd C.toChainComplex n ⟨x1.1.1, by cases n with | zero => trivial | succ m => exact congrArg Subtype.val x1.2⟩
      ⟨x2.1.1, by cases n with | zero => trivial | succ m => exact congrArg Subtype.val x2.2⟩).1 =
      (C.obj n).add x1.1.1 x2.1.1 := by cases n <;> rfl
  change (C.obj n).zero = (C.obj n).add ((cycleAdd (fixedComplex C) n x1 x2).1).1
    ((C.obj n).neg (cycleAdd C.toChainComplex n _ _).1)
  rw [h1, h2, ab_add_neg_cancel]

private theorem inclHomology_nsmul {G : FiniteGroup} (C : GChainComplex G) (n : Nat) :
    ∀ k (y : Homology (fixedComplex C) n),
      inclHomology C n (homologyNsmul (fixedComplex C) n k y) =
        homologyFixedNsmul C n k (inclHomology C n y)
  | 0, y => by
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨(C.obj (n + 1)).zero, ?_⟩
      rw [abHom_map_zero]
      have h1 : ((cycleZero (fixedComplex C) n).1).1 = (C.obj n).zero := by cases n <;> rfl
      have h2 : (cycleZero C.toChainComplex n).1 = (C.obj n).zero := by cases n <;> rfl
      change (C.obj n).zero = (C.obj n).add ((cycleZero (fixedComplex C) n).1).1
        ((C.obj n).neg (cycleZero C.toChainComplex n).1)
      rw [h1, h2, ab_add_neg_cancel]
  | k + 1, y => by
      apply Subtype.ext
      dsimp only [homologyNsmul, homologyFixedNsmul]
      rw [inclHomology_add, inclHomology_nsmul C n k y]

/-! ## Section 2: Proof of Part 1 (Transfer Identities & Bijectivity) -/

private theorem part1 (G : FiniteGroup) (C : GChainComplex G) (n : Nat) :
    (∀ y : Homology (fixedComplex C) n,
      transferHomology C n (inclHomology C n y) = homologyNsmul (fixedComplex C) n G.order y) ∧
    (∀ z : HomologyFixed C n,
      inclHomology C n (transferHomology C n z) = homologyFixedNsmul C n G.order z) ∧
    ((∀ k, Function.Bijective (nsmul (C.obj k) G.order)) →
      Function.Bijective (inclHomology C n)) := by
  have h1a : ∀ y : Homology (fixedComplex C) n,
      transferHomology C n (inclHomology C n y) = homologyNsmul (fixedComplex C) n G.order y := by
    intro y
    rcases Quotient.exists_rep y with ⟨x, rfl⟩
    rw [homologyNsmul_mk]
    apply Quotient.sound
    refine ⟨((fixedComplex C).obj (n + 1)).zero, ?_⟩
    rw [cycleNsmul_val]
    apply Subtype.ext
    let x1 : (fixedObj C n).Carrier := x.1
    have hns : (nsmul (fixedObj C n) G.order x1).1 = nsmul (C.obj n) G.order x1.1 :=
      fixed_nsmul_val C n G.order x1
    change (C.d n).toFun (C.obj (n + 1)).zero =
      (C.obj n).add (finSum (C.obj n) G.order (fun g => (C.act g n).toFun x1.1))
        ((C.obj n).neg (nsmul (fixedObj C n) G.order x1).1)
    rw [abHom_map_zero, hns]
    have hnorm : finSum (C.obj n) G.order (fun g => (C.act g n).toFun x.1.1) =
        nsmul (C.obj n) G.order x.1.1 := by
      rw [finSum_congr (C.obj n) (fun g => x.1.2 g), finSum_const]
    rw [hnorm, ab_add_neg_cancel]
  have h1b : ∀ z : HomologyFixed C n,
      inclHomology C n (transferHomology C n z) = homologyFixedNsmul C n G.order z := by
    intro z
    apply Subtype.ext
    rw [homologyFixedNsmul_val]
    rcases z with ⟨zval, hzfix⟩
    rcases Quotient.exists_rep zval with ⟨x, hx⟩
    subst hx
    have hpartial : ∀ (k : Nat) (hk : k ≤ G.order),
        mkHomology C.toChainComplex n
          ⟨finSum (C.obj n) k (fun i => (C.act ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ n).toFun x.1),
            by
              cases n with
              | zero => trivial
              | succ m =>
                  dsimp only [IsCycle]
                  rw [finSum_hom (C.d m)]
                  exact finSum_zero (C.obj m) k _ (fun i => by rw [C.act_d, x.2, abHom_map_zero])⟩ =
        homologyNsmul C.toChainComplex n k (mkHomology C.toChainComplex n x) := by
      intro k hk
      induction k with
      | zero =>
          apply Quotient.sound
          refine ⟨(C.obj (n + 1)).zero, ?_⟩
          rw [abHom_map_zero]
          have h0 : (cycleZero C.toChainComplex n).1 = (C.obj n).zero := by cases n <;> rfl
          change (C.obj n).zero = (C.obj n).add (C.obj n).zero ((C.obj n).neg (cycleZero C.toChainComplex n).1)
          rw [h0, ab_add_neg_cancel]
      | succ k ih =>
          have ih' := ih (Nat.le_of_succ_le hk)
          have hgk := hzfix ⟨k, hk⟩
          have hcyc_succ : IsCycle C.toChainComplex n
              (finSum (C.obj n) (k + 1) (fun i => (C.act ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ n).toFun x.1)) := by
            cases n with
            | zero => trivial
            | succ m =>
                dsimp only [IsCycle]
                rw [finSum_hom (C.d m)]
                exact finSum_zero (C.obj m) (k + 1) _ (fun i => by
                  have hcx : (C.d m).toFun x.1 = (C.obj m).zero := x.2
                  rw [C.act_d, hcx, abHom_map_zero])
          have hstep : mkHomology C.toChainComplex n
              ⟨finSum (C.obj n) (k + 1) (fun i => (C.act ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩ n).toFun x.1), hcyc_succ⟩ =
              homologyAdd C.toChainComplex n
                (mkHomology C.toChainComplex n
                  ⟨finSum (C.obj n) k (fun i => (C.act ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩ n).toFun x.1),
                    by
                      cases n with
                      | zero => trivial
                      | succ m =>
                          dsimp only [IsCycle]
                          rw [finSum_hom (C.d m)]
                          exact finSum_zero (C.obj m) k _ (fun i => by rw [C.act_d, x.2, abHom_map_zero])⟩)
                (actHomology C ⟨k, hk⟩ n (mkHomology C.toChainComplex n x)) := by
            apply Quotient.sound
            refine ⟨(C.obj (n + 1)).zero, ?_⟩
            rw [abHom_map_zero]
            cases n with
            | zero => dsimp only [cycleAdd]; exact (ab_add_neg_cancel _ _).symm
            | succ m => dsimp only [cycleAdd]; exact (ab_add_neg_cancel _ _).symm
          exact Eq.trans hstep (congrArg₂ (homologyAdd C.toChainComplex n) ih' hgk)
    have hfull := hpartial G.order (Nat.le_refl G.order)
    refine Eq.trans ?_ hfull
    apply Quotient.sound
    refine ⟨(C.obj (n + 1)).zero, ?_⟩
    dsimp only [normChain]
    rw [abHom_map_zero, ab_add_neg_cancel]
  refine ⟨h1a, h1b, ?_⟩
  intro hbij
  have hnsmul_hom_inj : ∀ a b : Homology C.toChainComplex n,
      homologyNsmul C.toChainComplex n G.order a = homologyNsmul C.toChainComplex n G.order b → a = b := by
    intro a b hab
    rcases Quotient.exists_rep a with ⟨xa, rfl⟩
    rcases Quotient.exists_rep b with ⟨xb, rfl⟩
    rw [homologyNsmul_mk, homologyNsmul_mk] at hab
    rcases Quotient.exact hab with ⟨bnd, hbnd⟩
    rw [cycleNsmul_val, cycleNsmul_val, ← nsmul_neg, ← nsmul_add] at hbnd
    rcases (hbij (n + 1)).2 bnd with ⟨b0, hb0⟩
    apply Quotient.sound
    refine ⟨b0, ?_⟩
    apply (hbij n).1
    rw [← nsmul_hom (C.d n), hb0, hbnd]
  constructor
  · intro y1 y2 heq
    have ht := congrArg (transferHomology C n) heq
    rw [h1a y1, h1a y2] at ht
    rcases Quotient.exists_rep y1 with ⟨x1, rfl⟩
    rcases Quotient.exists_rep y2 with ⟨x2, rfl⟩
    rw [homologyNsmul_mk, homologyNsmul_mk] at ht
    rcases Quotient.exact ht with ⟨bnd, hbnd⟩
    rw [cycleNsmul_val, cycleNsmul_val] at hbnd
    have hbndv := congrArg Subtype.val hbnd
    let fx1 : (fixedObj C n).Carrier := x1.1
    let fx2 : (fixedObj C n).Carrier := x2.1
    have hns1 : (nsmul (fixedObj C n) G.order fx1).1 = nsmul (C.obj n) G.order fx1.1 :=
      fixed_nsmul_val C n G.order fx1
    have hns2 : (nsmul (fixedObj C n) G.order fx2).1 = nsmul (C.obj n) G.order fx2.1 :=
      fixed_nsmul_val C n G.order fx2
    change (C.d n).toFun bnd.1 =
      (C.obj n).add (nsmul (fixedObj C n) G.order fx1).1 ((C.obj n).neg (nsmul (fixedObj C n) G.order fx2).1) at hbndv
    rw [hns1, hns2, ← nsmul_neg, ← nsmul_add] at hbndv
    rcases (hbij (n + 1)).2 bnd.1 with ⟨b0, hb0⟩
    have hb0_fix : ∀ g, (C.act g (n + 1)).toFun b0 = b0 := by
      intro g
      apply (hbij (n + 1)).1
      rw [← nsmul_hom (C.act g (n + 1)), hb0, bnd.2 g]
    apply Quotient.sound
    refine ⟨⟨b0, hb0_fix⟩, ?_⟩
    apply Subtype.ext
    dsimp only [fixedComplex, fixedObj]
    apply (hbij n).1
    rw [← nsmul_hom (C.d n), hb0, hbndv]
  · intro z
    let y0 := transferHomology C n z
    rcases Quotient.exists_rep y0 with ⟨x0, hx0⟩
    rcases (hbij n).2 x0.1.1 with ⟨u, hu⟩
    have hu_fix : ∀ g, (C.act g n).toFun u = u := by
      intro g
      apply (hbij n).1
      rw [← nsmul_hom (C.act g n), hu, x0.1.2 g]
    have hu_cyc : IsCycle (fixedComplex C) n ⟨u, hu_fix⟩ := by
      cases n with
      | zero => trivial
      | succ m =>
          apply Subtype.ext
          dsimp only [fixedComplex, fixedObj]
          apply (hbij m).1
          rw [← nsmul_hom (C.d m), hu, nsmul_zero]
          exact congrArg Subtype.val x0.2
    let uc : Cycle (fixedComplex C) n := ⟨⟨u, hu_fix⟩, hu_cyc⟩
    let y : Homology (fixedComplex C) n := Quotient.mk (homologySetoid (fixedComplex C) n) uc
    have hny : homologyNsmul (fixedComplex C) n G.order y = y0 := by
      rw [← hx0, homologyNsmul_mk]
      apply Quotient.sound
      refine ⟨((fixedComplex C).obj (n + 1)).zero, ?_⟩
      rw [cycleNsmul_val]
      apply Subtype.ext
      let fu : (fixedObj C n).Carrier := ⟨u, hu_fix⟩
      have hnsu : (nsmul (fixedObj C n) G.order fu).1 = nsmul (C.obj n) G.order u :=
        fixed_nsmul_val C n G.order fu
      change (C.d n).toFun (C.obj (n + 1)).zero =
        (C.obj n).add (nsmul (fixedObj C n) G.order fu).1 ((C.obj n).neg x0.1.1)
      rw [abHom_map_zero, hnsu, hu, ab_add_neg_cancel]
    refine ⟨y, ?_⟩
    apply Subtype.ext
    apply hnsmul_hom_inj
    rw [← homologyFixedNsmul_val, ← homologyFixedNsmul_val, ← inclHomology_nsmul, hny]
    exact congrArg Subtype.val (h1b z)

/-! ## Section 3: FreeAb helpers & Proof of Part 2 (Free-action Isomorphism) -/

private def intAbGroup : AbGroup where
  Carrier := Int
  add := Int.add
  zero := 0
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg

private theorem listCoeff_append {α : Type} [DecidableEq α] :
    ∀ (L1 L2 : List (Int × α)) (a : α), listCoeff (L1 ++ L2) a = listCoeff L1 a + listCoeff L2 a
  | [], _, _ => (Int.zero_add _).symm
  | (c, x) :: rest, L2, a => by
      dsimp only [List.cons_append, listCoeff]
      rw [listCoeff_append rest L2 a, Int.add_assoc]

private def freeAbCoeffFun {α : Type} [DecidableEq α] (a : α) : (freeAbGroup α).Carrier → Int :=
  Quotient.lift (fun L => listCoeff L a) (fun _ _ h => h a)

private def freeAbCoeff {α : Type} [DecidableEq α] (a : α) :
    AbHom (freeAbGroup α) intAbGroup where
  toFun := freeAbCoeffFun a
  map_add := fun x y => by
    rcases Quotient.exists_rep x with ⟨L1, rfl⟩
    rcases Quotient.exists_rep y with ⟨L2, rfl⟩
    exact listCoeff_append L1 L2 a

private theorem freeAbCoeffFun_add {α : Type} [DecidableEq α] (a : α)
    (x y : (freeAbGroup α).Carrier) :
    freeAbCoeffFun a ((freeAbGroup α).add x y) = freeAbCoeffFun a x + freeAbCoeffFun a y :=
  (freeAbCoeff a).map_add x y

private theorem freeAbCoeffFun_neg {α : Type} [DecidableEq α] (a : α)
    (x : (freeAbGroup α).Carrier) :
    freeAbCoeffFun a ((freeAbGroup α).neg x) = - freeAbCoeffFun a x :=
  abHom_map_neg (freeAbCoeff a) x

private theorem freeAbCoeffFun_gen {α : Type} [DecidableEq α] (a b : α) :
    freeAbCoeffFun b (freeAbGen a) = if a = b then 1 else 0 := by
  change (if a = b then 1 else 0) + 0 = if a = b then 1 else 0
  exact Int.add_zero _

private theorem freeAb_ext {α : Type} [DecidableEq α] {x y : (freeAbGroup α).Carrier}
    (h : ∀ a, freeAbCoeffFun a x = freeAbCoeffFun a y) : x = y := by
  rcases Quotient.exists_rep x with ⟨L1, rfl⟩
  rcases Quotient.exists_rep y with ⟨L2, rfl⟩
  exact Quotient.sound h

private theorem listCoeff_map_inj {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (a : α) :
    ∀ L : List (Int × α), listCoeff (L.map (fun p => (p.1, f p.2))) (f a) = listCoeff L a
  | [] => rfl
  | (c, x) :: rest => by
      dsimp only [List.map, listCoeff]
      rw [listCoeff_map_inj f hf a rest]
      by_cases h : x = a
      · subst h; simp
      · have hne : f x ≠ f a := fun heq => h (hf heq)
        simp [h, hne]

private def zsmul (A : AbGroup) (c : Int) (x : A.Carrier) : A.Carrier :=
  match c with
  | Int.ofNat n => nsmul A n x
  | Int.negSucc n => A.neg (nsmul A (n + 1) x)

private theorem zsmul_zero_left (A : AbGroup) (x : A.Carrier) : zsmul A 0 x = A.zero := rfl

private theorem zsmul_one_left (A : AbGroup) (x : A.Carrier) : zsmul A 1 x = x := by
  dsimp only [zsmul, nsmul]; exact A.zero_add x

private theorem nsmul_add_left (A : AbGroup) (m : Nat) : ∀ (n : Nat) (x : A.Carrier),
    nsmul A (m + n) x = A.add (nsmul A m x) (nsmul A n x)
  | 0, x => (ab_add_zero A _).symm
  | n + 1, x => by
      have hmn : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1 |>.symm
      rw [hmn]
      dsimp only [nsmul]
      rw [nsmul_add_left A m n x, A.add_assoc]

private theorem zsmul_add_left (A : AbGroup) (c d : Int) (x : A.Carrier) :
    zsmul A (c + d) x = A.add (zsmul A c x) (zsmul A d x) := by
  have hsub : ∀ (m n : Nat),
      zsmul A (Int.ofNat m + Int.negSucc n) x = A.add (nsmul A m x) (A.neg (nsmul A (n + 1) x)) := by
    intro m n
    by_cases hle : n + 1 ≤ m
    · have hk : m = (m - (n + 1)) + (n + 1) := by omega
      have hint : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
        change (m : Int) + (- ((n + 1 : Nat) : Int)) = ((m - (n + 1) : Nat) : Int); omega
      rw [hint]
      dsimp only [zsmul]
      have h2 : A.add (nsmul A (m - (n + 1)) x) (nsmul A (n + 1) x) = nsmul A m x := by
        rw [← nsmul_add_left, ← hk]
      rw [← h2, A.add_assoc, ab_add_neg_cancel, ab_add_zero]
    · have hk : n + 1 = m + (n - m + 1) := by omega
      have hint : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
        change (m : Int) + (- ((n + 1 : Nat) : Int)) = - ((n - m + 1 : Nat) : Int); omega
      rw [hint]
      dsimp only [zsmul]
      have h2 : nsmul A (n + 1) x = A.add (nsmul A m x) (nsmul A (n - m + 1) x) := by
        rw [← nsmul_add_left, ← hk]
      rw [h2, ab_neg_add, ← A.add_assoc, ab_add_neg_cancel, A.zero_add]
  cases c with
  | ofNat m =>
      cases d with
      | ofNat n => exact nsmul_add_left A m n x
      | negSucc n => exact hsub m n
  | negSucc m =>
      cases d with
      | ofNat n =>
          rw [Int.add_comm, A.add_comm]
          exact hsub n m
      | negSucc n =>
          have hint : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := by
            change (- ((m + 1 : Nat) : Int)) + (- ((n + 1 : Nat) : Int)) = - ((m + n + 2 : Nat) : Int); omega
          rw [hint]
          dsimp only [zsmul]
          have hnat : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
          rw [hnat, nsmul_add_left, ab_neg_add]

private theorem zsmul_hom {A B : AbGroup} (f : AbHom A B) (c : Int) (x : A.Carrier) :
    f.toFun (zsmul A c x) = zsmul B c (f.toFun x) := by
  cases c with
  | ofNat n => exact nsmul_hom f n x
  | negSucc n => dsimp only [zsmul]; rw [abHom_map_neg, nsmul_hom f (n + 1) x]

private def abListEval (A : AbGroup) {α : Type} (f : α → A.Carrier) : List (Int × α) → A.Carrier
  | [] => A.zero
  | (c, x) :: rest => A.add (zsmul A c (f x)) (abListEval A f rest)

private def listEraseAllP {α : Type} [DecidableEq α] (a : α) : List (Int × α) → List (Int × α)
  | [] => []
  | (c, x) :: rest => if x = a then listEraseAllP a rest else (c, x) :: listEraseAllP a rest

private theorem listCoeff_eraseAllP_self {α : Type} [DecidableEq α] (a : α) :
    ∀ L : List (Int × α), listCoeff (listEraseAllP a L) a = 0
  | [] => rfl
  | (c, x) :: rest => by
      dsimp only [listEraseAllP]
      by_cases h : x = a
      · simp only [h, ↓reduceIte]; exact listCoeff_eraseAllP_self a rest
      · simp only [h, ↓reduceIte, listCoeff]; rw [listCoeff_eraseAllP_self a rest]; rfl

private theorem listCoeff_eraseAllP_ne {α : Type} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ L : List (Int × α), listCoeff (listEraseAllP a L) b = listCoeff L b
  | [] => rfl
  | (c, x) :: rest => by
      dsimp only [listEraseAllP, listCoeff]
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, hab, Int.zero_add]; exact listCoeff_eraseAllP_ne hab rest
      · simp only [hxa, ↓reduceIte, listCoeff]; rw [listCoeff_eraseAllP_ne hab rest]

private theorem listEraseAllP_len_le {α : Type} [DecidableEq α] (a : α) :
    ∀ L : List (Int × α), (listEraseAllP a L).length ≤ L.length
  | [] => Nat.le_refl 0
  | (_, x) :: rest => by
      dsimp only [listEraseAllP, List.length]
      by_cases h : x = a
      · simp only [h, ↓reduceIte]; exact Nat.le_succ_of_le (listEraseAllP_len_le a rest)
      · simp only [h, ↓reduceIte, List.length]; exact Nat.succ_le_succ (listEraseAllP_len_le a rest)

private theorem abListEval_eraseAllP (A : AbGroup) {α : Type} [DecidableEq α]
    (a : α) (f : α → A.Carrier) :
    ∀ L : List (Int × α),
      abListEval A f L = A.add (zsmul A (listCoeff L a) (f a)) (abListEval A f (listEraseAllP a L))
  | [] => by dsimp only [abListEval, listCoeff, listEraseAllP, zsmul, nsmul]; exact (A.zero_add A.zero).symm
  | (c, x) :: rest => by
      dsimp only [abListEval, listCoeff, listEraseAllP]
      rw [abListEval_eraseAllP A a f rest]
      by_cases h : x = a
      · subst h; simp only [↓reduceIte]; rw [zsmul_add_left, A.add_assoc]
      · simp only [h, ↓reduceIte, abListEval, Int.zero_add]
        rw [← A.add_assoc, A.add_comm (zsmul A c (f x)), A.add_assoc]

private theorem abListEval_eq_of_coeff_eq (A : AbGroup) {α : Type} [DecidableEq α]
    (f : α → A.Carrier) :
    ∀ (n : Nat) (L1 L2 : List (Int × α)), L1.length + L2.length ≤ n →
      (∀ a, listCoeff L1 a = listCoeff L2 a) → abListEval A f L1 = abListEval A f L2
  | 0, L1, L2, hlen, _ => by
      cases L1 with
      | nil => cases L2 with | nil => rfl | cons _ _ => simp at hlen
      | cons _ _ => simp at hlen
  | n + 1, L1, L2, hlen, hcoeff => by
      cases L1 with
      | nil =>
          cases L2 with
          | nil => rfl
          | cons p rest2 =>
              have hc : listCoeff (p :: rest2) p.2 = 0 := (hcoeff p.2).symm
              have h1 := abListEval_eraseAllP A p.2 f (p :: rest2)
              rw [hc, zsmul_zero_left, A.zero_add] at h1
              rw [h1]
              have hlen2 : ([] : List (Int × α)).length + (listEraseAllP p.2 (p :: rest2)).length ≤ n := by
                have hle := listEraseAllP_len_le p.2 rest2
                dsimp only [listEraseAllP]
                simp only [↓reduceIte, List.length] at hlen ⊢
                omega
              exact abListEval_eq_of_coeff_eq A f n [] (listEraseAllP p.2 (p :: rest2)) hlen2 (fun a => by
                by_cases ha : p.2 = a
                · subst ha; rw [listCoeff_eraseAllP_self]; rfl
                · rw [listCoeff_eraseAllP_ne ha, ← hcoeff a])
      | cons p rest1 =>
          have h1 := abListEval_eraseAllP A p.2 f (p :: rest1)
          have h2 := abListEval_eraseAllP A p.2 f L2
          rw [h1, h2, hcoeff p.2]
          congr 1
          have hlen2 : (listEraseAllP p.2 (p :: rest1)).length + (listEraseAllP p.2 L2).length ≤ n := by
            have hle1 := listEraseAllP_len_le p.2 rest1
            have hle2 := listEraseAllP_len_le p.2 L2
            dsimp only [listEraseAllP]
            simp only [↓reduceIte, List.length] at hlen ⊢
            omega
          exact abListEval_eq_of_coeff_eq A f n (listEraseAllP p.2 (p :: rest1)) (listEraseAllP p.2 L2) hlen2 (fun a => by
            by_cases ha : p.2 = a
            · subst ha; rw [listCoeff_eraseAllP_self, listCoeff_eraseAllP_self]
            · rw [listCoeff_eraseAllP_ne ha, listCoeff_eraseAllP_ne ha, hcoeff a])

private theorem abListEval_append (A : AbGroup) {α : Type} (f : α → A.Carrier) :
    ∀ (L1 L2 : List (Int × α)),
      abListEval A f (L1 ++ L2) = A.add (abListEval A f L1) (abListEval A f L2)
  | [], _ => (A.zero_add _).symm
  | (c, x) :: rest, L2 => by
      dsimp only [List.cons_append, abListEval]
      rw [abListEval_append A f rest L2, A.add_assoc]

private def freeAbLift {α : Type} [DecidableEq α] (A : AbGroup) (f : α → A.Carrier) :
    AbHom (freeAbGroup α) A where
  toFun := Quotient.lift (abListEval A f) (fun L1 L2 h =>
    abListEval_eq_of_coeff_eq A f (L1.length + L2.length) L1 L2 (Nat.le_refl _) h)
  map_add := fun x y => by
    rcases Quotient.exists_rep x with ⟨L1, rfl⟩
    rcases Quotient.exists_rep y with ⟨L2, rfl⟩
    exact abListEval_append A f L1 L2

private theorem freeAbLift_gen {α : Type} [DecidableEq α] (A : AbGroup) (f : α → A.Carrier) (a : α) :
    (freeAbLift A f).toFun (freeAbGen a) = f a := by
  change A.add (zsmul A 1 (f a)) A.zero = f a
  rw [zsmul_one_left, ab_add_zero]

private def intVal (x : intAbGroup.Carrier) : Int := x

private theorem int_nsmul_eq_mul (m : Nat) (v : Int) :
    intVal (nsmul intAbGroup m v) = Int.ofNat m * v := by
  induction m with
  | zero => exact (Int.zero_mul v).symm
  | succ m ih =>
      change intVal (nsmul intAbGroup m v) + v = Int.ofNat (m + 1) * v
      rw [ih]
      change (m : Int) * v + v = ((m : Int) + 1) * v
      rw [Int.add_mul, Int.one_mul]

private theorem int_zsmul_eq_mul (k v : Int) : intVal (zsmul intAbGroup k v) = k * v := by
  cases k with
  | ofNat m => exact int_nsmul_eq_mul m v
  | negSucc m =>
      change - intVal (nsmul intAbGroup (m + 1) v) = Int.negSucc m * v
      rw [int_nsmul_eq_mul]
      have h2 : Int.negSucc m = - Int.ofNat (m + 1) := rfl
      rw [h2, Int.neg_mul]

private theorem freeAbHom_ext {α : Type} [DecidableEq α] {A : AbGroup}
    (φ ψ : AbHom (freeAbGroup α) A) (h : ∀ a, φ.toFun (freeAbGen a) = ψ.toFun (freeAbGen a)) :
    ∀ x, φ.toFun x = ψ.toFun x := by
  intro x
  rcases Quotient.exists_rep x with ⟨L, rfl⟩
  induction L with
  | nil => exact Eq.trans (abHom_map_zero φ) (abHom_map_zero ψ).symm
  | cons p rest ih =>
      rcases p with ⟨c, a⟩
      let genA : (freeAbGroup α).Carrier := freeAbGen a
      let restQ : (freeAbGroup α).Carrier := Quotient.mk (freeAbSetoid α) rest
      have hsplit : (Quotient.mk (freeAbSetoid α) ((c, a) :: rest) : (freeAbGroup α).Carrier) =
          (freeAbGroup α).add (zsmul (freeAbGroup α) c genA) restQ := by
        apply freeAb_ext
        intro b
        rw [freeAbCoeffFun_add]
        have hz : freeAbCoeffFun b (zsmul (freeAbGroup α) c genA) =
            intVal (zsmul intAbGroup c (freeAbCoeffFun b genA)) :=
          zsmul_hom (freeAbCoeff b) c genA
        rw [hz, int_zsmul_eq_mul, freeAbCoeffFun_gen]
        change (if a = b then c else 0) + listCoeff rest b = c * (if a = b then 1 else 0) + listCoeff rest b
        by_cases hab : a = b <;> simp [hab]
      change φ.toFun (Quotient.mk (freeAbSetoid α) ((c, a) :: rest) : (freeAbGroup α).Carrier) =
        ψ.toFun (Quotient.mk (freeAbSetoid α) ((c, a) :: rest) : (freeAbGroup α).Carrier)
      rw [hsplit, φ.map_add, ψ.map_add, zsmul_hom φ, zsmul_hom ψ, h a, ih]

private theorem group_mul_inv_cancel (G : FiniteGroup) (h : Fin G.order) :
    G.mul h (G.inv h) = G.one := by
  have h1 := G.inv_mul_cancel (G.inv h)
  have h2 : G.mul (G.inv (G.inv h)) (G.mul (G.inv h) h) = G.mul (G.inv (G.inv h)) G.one :=
    congrArg (G.mul (G.inv (G.inv h))) (G.inv_mul_cancel h)
  rw [← G.mul_assoc, h1, G.one_mul, G.mul_one] at h2
  exact Eq.trans (congrArg (fun t => G.mul t (G.inv h)) h2) (G.inv_mul_cancel (G.inv h))

private theorem finSum_bij (A : AbGroup) (m : Nat) (u v : Fin m → A.Carrier)
    (e eInv : Fin m → Fin m)
    (hl : ∀ i, eInv (e i) = i) (hr : ∀ i, e (eInv i) = i) (huv : ∀ i, u i = v (e i)) :
    finSum A m u = finSum A m v := by
  have hrow : ∀ i : Fin m,
      finSum A m (fun j => if e i = j then v j else A.zero) = v (e i) := by
    intro i
    have hgen : ∀ (k : Nat) (hk : k ≤ m) (target : Fin m),
        finSum A k (fun j => if target.val = j.val then v target else A.zero) =
        if target.val < k then v target else A.zero := by
      intro k hk target
      induction k with
      | zero => rfl
      | succ k ih =>
          dsimp only [finSum]
          rw [ih (Nat.le_of_succ_le hk)]
          by_cases hlt : target.val < k
          · have hne : target.val ≠ k := by omega
            have hlt2 : target.val < k + 1 := by omega
            simp [hlt, hne, hlt2, ab_add_zero]
          · by_cases heq : target.val = k
            · have hlt2 : target.val < k + 1 := by omega
              simp [heq, A.zero_add]
            · have hlt2 : ¬ target.val < k + 1 := by omega
              simp [hlt, heq, hlt2, A.zero_add]
    have h1 := hgen m (Nat.le_refl m) (e i)
    simp only [(e i).isLt, ↓reduceIte] at h1
    refine Eq.trans (finSum_congr A (fun j => ?_)) h1
    by_cases hEq : e i = j
    · subst hEq; simp
    · have hne : (e i).val ≠ j.val := fun hv => hEq (Fin.ext hv)
      simp [hEq, hne]
  have hcol : ∀ j : Fin m,
      finSum A m (fun i => if e i = j then v j else A.zero) = v j := by
    intro j
    have hgen : ∀ (k : Nat) (hk : k ≤ m) (target : Fin m),
        finSum A k (fun i => if target.val = i.val then v j else A.zero) =
        if target.val < k then v j else A.zero := by
      intro k hk target
      induction k with
      | zero => rfl
      | succ k ih =>
          dsimp only [finSum]
          rw [ih (Nat.le_of_succ_le hk)]
          by_cases hlt : target.val < k
          · have hne : target.val ≠ k := by omega
            have hlt2 : target.val < k + 1 := by omega
            simp [hlt, hne, hlt2, ab_add_zero]
          · by_cases heq : target.val = k
            · have hlt2 : target.val < k + 1 := by omega
              simp [heq, A.zero_add]
            · have hlt2 : ¬ target.val < k + 1 := by omega
              simp [hlt, heq, hlt2, A.zero_add]
    have h1 := hgen m (Nat.le_refl m) (eInv j)
    simp only [(eInv j).isLt, ↓reduceIte] at h1
    refine Eq.trans (finSum_congr A (fun i => ?_)) h1
    by_cases hEq : e i = j
    · have h2 : eInv j = i := by rw [← hEq, hl]
      simp [hEq, h2]
    · have hne : (eInv j).val ≠ i.val := fun hv => hEq (by rw [← Fin.ext hv, hr])
      simp [hEq, hne]
  have hswap : ∀ (a b : Nat) (F : Fin a → Fin b → A.Carrier),
      finSum A a (fun i => finSum A b (fun j => F i j)) =
      finSum A b (fun j => finSum A a (fun i => F i j)) := by
    intro a b F
    induction a with
    | zero => exact (finSum_zero A b _ (fun _ => rfl)).symm
    | succ a ih => dsimp only [finSum]; rw [ih, ← finSum_add]
  calc finSum A m u
      = finSum A m (fun i => v (e i)) := finSum_congr A huv
    _ = finSum A m (fun i => finSum A m (fun j => if e i = j then v j else A.zero)) :=
        finSum_congr A (fun i => (hrow i).symm)
    _ = finSum A m (fun j => finSum A m (fun i => if e i = j then v j else A.zero)) :=
        hswap m m _
    _ = finSum A m v := finSum_congr A hcol

private theorem normChain_act_right {G : FiniteGroup} (C : GChainComplex G) (n : Nat)
    (g : Fin G.order) (x : (C.obj n).Carrier) :
    normChain C n ((C.act g n).toFun x) = normChain C n x := by
  apply Subtype.ext
  dsimp only [normChain]
  have hstep : finSum (C.obj n) G.order (fun h => (C.act h n).toFun ((C.act g n).toFun x)) =
      finSum (C.obj n) G.order (fun h => (C.act (G.mul h g) n).toFun x) :=
    finSum_congr (C.obj n) (fun h => (C.act_mul h g n x).symm)
  rw [hstep]
  exact finSum_bij (C.obj n) G.order
    (fun h => (C.act (G.mul h g) n).toFun x) (fun h => (C.act h n).toFun x)
    (fun h => G.mul h g) (fun h => G.mul h (G.inv g))
    (fun h => by rw [G.mul_assoc, group_mul_inv_cancel, G.mul_one])
    (fun h => by rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one])
    (fun _ => rfl)

private def orbAvgCoeff {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (L : List (Int × S.simplex k)) (s : S.simplex k) : Int :=
  intVal (finSum intAbGroup G.order (fun g => @listCoeff (S.simplex k) (S.dec k) L (S.act g k s))) /
    Int.ofNat G.order

private theorem orbAvgCoeff_act {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (L : List (Int × S.simplex k)) (h : Fin G.order) (s : S.simplex k) :
    orbAvgCoeff S k L (S.act h k s) = orbAvgCoeff S k L s := by
  dsimp only [orbAvgCoeff]
  congr 1
  apply congrArg intVal
  have hstep : finSum intAbGroup G.order (fun g => @listCoeff (S.simplex k) (S.dec k) L (S.act g k (S.act h k s))) =
      finSum intAbGroup G.order (fun g => @listCoeff (S.simplex k) (S.dec k) L (S.act (G.mul g h) k s)) :=
    finSum_congr intAbGroup (fun g => by rw [S.act_mul])
  rw [hstep]
  exact finSum_bij intAbGroup G.order
    (fun g => @listCoeff (S.simplex k) (S.dec k) L (S.act (G.mul g h) k s))
    (fun g => @listCoeff (S.simplex k) (S.dec k) L (S.act g k s))
    (fun g => G.mul g h) (fun g => G.mul g (G.inv h))
    (fun g => by rw [G.mul_assoc, group_mul_inv_cancel, G.mul_one])
    (fun g => by rw [G.mul_assoc, G.inv_mul_cancel, G.mul_one])
    (fun _ => rfl)

private def orbExtractAvg {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (L0 : List (Int × S.simplex k)) :
    List (Int × S.simplex k) → List (Orbit S k) → List (Int × Orbit S k)
  | [], _ => []
  | (_, s) :: rest, seen =>
      letI := orbitDecEq S k
      let o : Orbit S k := Quotient.mk (orbitSetoid S k) s
      if o ∈ seen then orbExtractAvg S k L0 rest seen
      else (orbAvgCoeff S k L0 s, o) :: orbExtractAvg S k L0 rest (o :: seen)

private theorem orbExtractAvg_mem_seen {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (L0 : List (Int × S.simplex k)) :
    ∀ (L : List (Int × S.simplex k)) (seen : List (Orbit S k)) (o : Orbit S k),
      o ∈ seen →
      @listCoeff (Orbit S k) (orbitDecEq S k) (orbExtractAvg S k L0 L seen) o = 0
  | [], _, _, _ => rfl
  | (_, s) :: rest, seen, o, ho => by
      let _ := orbitDecEq S k
      dsimp only [orbExtractAvg]
      let os : Orbit S k := Quotient.mk (orbitSetoid S k) s
      by_cases hmem : os ∈ seen
      · change listCoeff (if os ∈ seen then orbExtractAvg S k L0 rest seen else (orbAvgCoeff S k L0 s, os) :: orbExtractAvg S k L0 rest (os :: seen)) o = 0
        rw [if_pos hmem]
        exact orbExtractAvg_mem_seen S k L0 rest seen o ho
      · change listCoeff (if os ∈ seen then orbExtractAvg S k L0 rest seen else (orbAvgCoeff S k L0 s, os) :: orbExtractAvg S k L0 rest (os :: seen)) o = 0
        rw [if_neg hmem]
        dsimp only [listCoeff]
        have hne : os ≠ o := fun heq => hmem (heq ▸ ho)
        rw [if_neg hne, Int.zero_add]
        exact orbExtractAvg_mem_seen S k L0 rest (os :: seen) o (List.mem_cons_of_mem _ ho)

private theorem orbExtractAvg_hit {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (L0 : List (Int × S.simplex k)) :
    ∀ (L : List (Int × S.simplex k)) (seen : List (Orbit S k)) (s : S.simplex k),
      Quotient.mk (orbitSetoid S k) s ∉ seen →
      (∃ p ∈ L, Quotient.mk (orbitSetoid S k) p.2 = Quotient.mk (orbitSetoid S k) s) →
      @listCoeff (Orbit S k) (orbitDecEq S k) (orbExtractAvg S k L0 L seen)
        (Quotient.mk (orbitSetoid S k) s) =
      orbAvgCoeff S k L0 s
  | [], _, _, _, ⟨_, hmem, _⟩ => False.elim (List.not_mem_nil hmem)
  | (c, t) :: rest, seen, s, hnotseen, ⟨p, hpmem, hpeq⟩ => by
      let _ := orbitDecEq S k
      dsimp only [orbExtractAvg]
      let ot : Orbit S k := Quotient.mk (orbitSetoid S k) t
      let os : Orbit S k := Quotient.mk (orbitSetoid S k) s
      by_cases htseen : ot ∈ seen
      · change listCoeff (if ot ∈ seen then orbExtractAvg S k L0 rest seen else (orbAvgCoeff S k L0 t, ot) :: orbExtractAvg S k L0 rest (ot :: seen)) os = orbAvgCoeff S k L0 s
        rw [if_pos htseen]
        rcases List.mem_cons.mp hpmem with rfl | hprest
        · exact False.elim (hnotseen (hpeq ▸ htseen))
        · exact orbExtractAvg_hit S k L0 rest seen s hnotseen ⟨p, hprest, hpeq⟩
      · change listCoeff (if ot ∈ seen then orbExtractAvg S k L0 rest seen else (orbAvgCoeff S k L0 t, ot) :: orbExtractAvg S k L0 rest (ot :: seen)) os = orbAvgCoeff S k L0 s
        rw [if_neg htseen]
        dsimp only [listCoeff]
        by_cases hts : ot = os
        · rw [if_pos hts]
          rw [orbExtractAvg_mem_seen S k L0 rest (ot :: seen) os (by rw [← hts]; exact List.mem_cons_self)]
          rw [Int.add_zero]
          rcases Quotient.exact hts with ⟨g, hg⟩
          rw [← hg, orbAvgCoeff_act]
        · rw [if_neg hts, Int.zero_add]
          rcases List.mem_cons.mp hpmem with rfl | hprest
          · exact False.elim (hts hpeq)
          · exact orbExtractAvg_hit S k L0 rest (ot :: seen) s
              (fun hm => by rcases List.mem_cons.mp hm with h1 | h2; exact hts h1.symm; exact hnotseen h2)
              ⟨p, hprest, hpeq⟩

private theorem orbExtractAvg_miss {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (L0 : List (Int × S.simplex k)) :
    ∀ (L : List (Int × S.simplex k)) (seen : List (Orbit S k)) (o : Orbit S k),
      (∀ p ∈ L, Quotient.mk (orbitSetoid S k) p.2 ≠ o) →
      @listCoeff (Orbit S k) (orbitDecEq S k) (orbExtractAvg S k L0 L seen) o = 0
  | [], _, _, _ => rfl
  | (c, t) :: rest, seen, o, hmiss => by
      let _ := orbitDecEq S k
      dsimp only [orbExtractAvg]
      have hrest : ∀ p ∈ rest, Quotient.mk (orbitSetoid S k) p.2 ≠ o :=
        fun p hp => hmiss p (List.mem_cons_of_mem _ hp)
      let ot : Orbit S k := Quotient.mk (orbitSetoid S k) t
      by_cases htseen : ot ∈ seen
      · change listCoeff (if ot ∈ seen then orbExtractAvg S k L0 rest seen else (orbAvgCoeff S k L0 t, ot) :: orbExtractAvg S k L0 rest (ot :: seen)) o = 0
        rw [if_pos htseen]
        exact orbExtractAvg_miss S k L0 rest seen o hrest
      · change listCoeff (if ot ∈ seen then orbExtractAvg S k L0 rest seen else (orbAvgCoeff S k L0 t, ot) :: orbExtractAvg S k L0 rest (ot :: seen)) o = 0
        rw [if_neg htseen]
        dsimp only [listCoeff]
        have htne : ot ≠ o := hmiss (c, t) List.mem_cons_self
        rw [if_neg htne, Int.zero_add]
        exact orbExtractAvg_miss S k L0 rest (ot :: seen) o hrest

private theorem listCoeff_eq_zero_of_not_mem {α : Type} [DecidableEq α] (a : α) :
    ∀ L : List (Int × α), (∀ p ∈ L, p.2 ≠ a) → listCoeff L a = 0
  | [], _ => rfl
  | (c, x) :: rest, h => by
      dsimp only [listCoeff]
      have hx : x ≠ a := h (c, x) List.mem_cons_self
      rw [if_neg hx, Int.zero_add]
      exact listCoeff_eq_zero_of_not_mem a rest (fun p hp => h p (List.mem_cons_of_mem _ hp))

private theorem orbExtractAvg_coeff {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (L : List (Int × S.simplex k)) (s : S.simplex k) :
    @listCoeff (Orbit S k) (orbitDecEq S k) (orbExtractAvg S k L L [])
      (Quotient.mk (orbitSetoid S k) s) =
    orbAvgCoeff S k L s := by
  let _ := orbitDecEq S k
  let _ := S.dec k
  have hdec : ∀ (M : List (Int × S.simplex k)),
      (∃ p ∈ M, Quotient.mk (orbitSetoid S k) p.2 = Quotient.mk (orbitSetoid S k) s) ∨
      (∀ p ∈ M, Quotient.mk (orbitSetoid S k) p.2 ≠ Quotient.mk (orbitSetoid S k) s) := by
    intro M
    induction M with
    | nil => exact Or.inr (fun _ hp => False.elim (List.not_mem_nil hp))
    | cons p rest ih =>
        by_cases hp : Quotient.mk (orbitSetoid S k) p.2 = Quotient.mk (orbitSetoid S k) s
        · exact Or.inl ⟨p, List.mem_cons_self, hp⟩
        · rcases ih with ⟨q, hq, hqe⟩ | hnone
          · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hqe⟩
          · exact Or.inr (fun q hq => by
              rcases List.mem_cons.mp hq with rfl | hqr
              · exact hp
              · exact hnone q hqr)
  rcases hdec L with hhit | hmiss
  · exact orbExtractAvg_hit S k L L [] s (fun h => List.not_mem_nil h) hhit
  · rw [orbExtractAvg_miss S k L L [] _ hmiss]
    symm
    dsimp only [orbAvgCoeff]
    have hzero : finSum intAbGroup G.order (fun g => listCoeff L (S.act g k s)) = intAbGroup.zero := by
      exact finSum_zero intAbGroup G.order _ (fun g =>
        listCoeff_eq_zero_of_not_mem (S.act g k s) L (fun p hp heq =>
          hmiss p hp (by rw [heq]; exact (Quotient.sound (s := orbitSetoid S k) ⟨g, rfl⟩).symm)))
    rw [hzero]
    exact Int.zero_ediv _

/-! ### Modular Part 2 helpers -/

private def orbNorm {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat) :
    Orbit S k → (fixedObj (simplicialGChain S) k).Carrier :=
  letI := S.dec k
  Quotient.lift
    (fun s => normChain (simplicialGChain S) k (freeAbGen s))
    (fun s1 s2 ⟨g, hg⟩ => by
      rw [← hg]
      have hact : freeAbGen (S.act g k s1) = ((simplicialGChain S).act g k).toFun (freeAbGen s1) := rfl
      rw [hact]
      exact (normChain_act_right (simplicialGChain S) k g (freeAbGen s1)).symm)

private def orbPhi {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat) :
    AbHom ((simplicialGChain (quotientSimplicialSet S)).obj k)
      ((fixedComplex (simplicialGChain S)).obj k) :=
  letI : DecidableEq (Orbit S k) := orbitDecEq S k
  freeAbLift (fixedObj (simplicialGChain S) k) (orbNorm S k)

private def orbPsiFun {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (x : ((fixedComplex (simplicialGChain S)).obj k).Carrier) :
    ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier :=
  letI := S.dec k
  letI := orbitDecEq S k
  Quotient.lift
    (fun L => Quotient.mk (freeAbSetoid (Orbit S k)) (orbExtractAvg S k L L []))
    (fun L1 L2 hL => Quotient.sound (fun o => by
      rcases Quotient.exists_rep o with ⟨s, rfl⟩
      rw [orbExtractAvg_coeff, orbExtractAvg_coeff]
      dsimp only [orbAvgCoeff]
      congr 1
      apply congrArg intVal
      exact finSum_congr intAbGroup (fun g => hL (S.act g k s))))
    x.1

private theorem orbPhi_coeff {G : FiniteGroup} (S : GSimplicialSet G) (hfree : IsFreeAction S)
    (k : Nat) (y : ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier) (s : S.simplex k) :
    @freeAbCoeffFun (S.simplex k) (S.dec k) s ((orbPhi S k).toFun y).1 =
    @freeAbCoeffFun (Orbit S k) (orbitDecEq S k) (Quotient.mk (orbitSetoid S k) s) y := by
  let _ := S.dec k
  let _ := orbitDecEq S k
  let lhs : AbHom (freeAbGroup (Orbit S k)) intAbGroup := {
    toFun := fun z => freeAbCoeffFun s ((orbPhi S k).toFun z).1
    map_add := fun a b => by
      have hadd : (orbPhi S k).toFun ((freeAbGroup (Orbit S k)).add a b) =
          (fixedObj (simplicialGChain S) k).add ((orbPhi S k).toFun a) ((orbPhi S k).toFun b) :=
        (orbPhi S k).map_add a b
      change freeAbCoeffFun s (((orbPhi S k).toFun ((freeAbGroup (Orbit S k)).add a b)).1) = _
      rw [hadd]
      exact freeAbCoeffFun_add s _ _
  }
  let rhs : AbHom (freeAbGroup (Orbit S k)) intAbGroup :=
    freeAbCoeff (Quotient.mk (orbitSetoid S k) s)
  change lhs.toFun y = rhs.toFun y
  refine freeAbHom_ext lhs rhs (fun o => ?_) y
  rcases Quotient.exists_rep o with ⟨t, rfl⟩
  let ot : Orbit S k := Quotient.mk (orbitSetoid S k) t
  let os : Orbit S k := Quotient.mk (orbitSetoid S k) s
  change freeAbCoeffFun s ((orbPhi S k).toFun (freeAbGen ot)).1 =
    freeAbCoeffFun os (freeAbGen ot)
  rw [freeAbCoeffFun_gen]
  have hgen : (orbPhi S k).toFun (freeAbGen ot) =
      normChain (simplicialGChain S) k (freeAbGen t) :=
    freeAbLift_gen (fixedObj (simplicialGChain S) k) (orbNorm S k) ot
  rw [hgen]
  dsimp only [normChain]
  change freeAbCoeffFun s (finSum (freeAbGroup (S.simplex k)) G.order
      (fun g => ((simplicialGChain S).act g k).toFun (freeAbGen t))) = _
  have hsum : freeAbCoeffFun s (finSum (freeAbGroup (S.simplex k)) G.order
      (fun g => ((simplicialGChain S).act g k).toFun (freeAbGen t))) =
      finSum intAbGroup G.order (fun g => freeAbCoeffFun s (((simplicialGChain S).act g k).toFun (freeAbGen t))) :=
    finSum_hom (freeAbCoeff s) G.order _
  rw [hsum]
  have hterm : ∀ g : Fin G.order,
      freeAbCoeffFun s (((simplicialGChain S).act g k).toFun (freeAbGen t)) =
      if S.act g k t = s then 1 else 0 := by
    intro g
    have hact : ((simplicialGChain S).act g k).toFun (freeAbGen t) = freeAbGen (S.act g k t) := rfl
    rw [hact, freeAbCoeffFun_gen]
  rw [finSum_congr intAbGroup hterm]
  by_cases horb : ot = os
  · rw [if_pos horb]
    rcases Quotient.exact horb with ⟨g0, hg0⟩
    have huniq : ∀ g : Fin G.order, S.act g k t = s ↔ g = g0 := by
      intro g
      constructor
      · intro hg
        have h1 : S.act (G.mul (G.inv g0) g) k t = t := by
          rw [S.act_mul, hg, ← hg0, ← S.act_mul, G.inv_mul_cancel, S.act_one]
        have h2 := hfree k t (G.mul (G.inv g0) g) h1
        calc g = G.mul G.one g := (G.one_mul g).symm
          _ = G.mul (G.mul g0 (G.inv g0)) g := by rw [group_mul_inv_cancel]
          _ = G.mul g0 (G.mul (G.inv g0) g) := G.mul_assoc _ _ _
          _ = G.mul g0 G.one := by rw [h2]
          _ = g0 := G.mul_one g0
      · intro hg; rw [hg, hg0]
    have hgenSum : ∀ (m : Nat) (hm : m ≤ G.order),
        intVal (finSum intAbGroup m (fun i => (if i.val = g0.val then (1 : Int) else (0 : Int) : intAbGroup.Carrier))) =
        if g0.val < m then (1 : Int) else (0 : Int) := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m ihm =>
          have hstep : intVal (finSum intAbGroup (m + 1) (fun i => (if i.val = g0.val then (1 : Int) else (0 : Int) : intAbGroup.Carrier))) =
              intVal (finSum intAbGroup m (fun i => (if i.val = g0.val then (1 : Int) else (0 : Int) : intAbGroup.Carrier))) +
              (if m = g0.val then (1 : Int) else (0 : Int)) := rfl
          rw [hstep, ihm (Nat.le_of_succ_le hm)]
          by_cases hlt : g0.val < m
          · have hne : m ≠ g0.val := by omega
            have hlt2 : g0.val < m + 1 := by omega
            simp [hlt, hne, hlt2]
          · by_cases heq : m = g0.val
            · simp [heq]
            · have hlt2 : ¬ g0.val < m + 1 := by omega
              simp [hlt, heq, hlt2]
    have h1 : finSum intAbGroup G.order (fun i => (if i.val = g0.val then (1 : Int) else (0 : Int) : intAbGroup.Carrier)) = (1 : Int) := by
      have hh := hgenSum G.order (Nat.le_refl G.order)
      rw [if_pos g0.isLt] at hh
      exact hh
    refine Eq.trans (finSum_congr intAbGroup (fun g => ?_)) h1
    by_cases hg : g = g0
    · subst hg; simp [hg0]; rfl
    · have hne1 : S.act g k t ≠ s := fun hs => hg ((huniq g).mp hs)
      have hne2 : g.val ≠ g0.val := fun hv => hg (Fin.ext hv)
      simp [hne1, hne2]; rfl
  · rw [if_neg horb]
    exact finSum_zero intAbGroup G.order _ (fun g => by
      have hne : S.act g k t ≠ s := fun hg => horb (Quotient.sound ⟨g, hg⟩)
      simp [hne]; rfl)

private theorem orbPsi_coeff {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (x : ((fixedComplex (simplicialGChain S)).obj k).Carrier) (s : S.simplex k) :
    @freeAbCoeffFun (Orbit S k) (orbitDecEq S k) (Quotient.mk (orbitSetoid S k) s) (orbPsiFun S k x) =
    @freeAbCoeffFun (S.simplex k) (S.dec k) s x.1 := by
  let _ := S.dec k
  let _ := orbitDecEq S k
  rcases x with ⟨xv, hxf⟩
  rcases Quotient.exists_rep xv with ⟨L, hL⟩
  subst hL
  change listCoeff (orbExtractAvg S k L L []) (Quotient.mk (orbitSetoid S k) s) = listCoeff L s
  rw [orbExtractAvg_coeff]
  dsimp only [orbAvgCoeff]
  have hinv : ∀ g : Fin G.order, listCoeff L (S.act g k s) = listCoeff L s := by
    intro g
    have hact_inj : Function.Injective (S.act g k) := fun a b hab => by
      have h1 := congrArg (S.act (G.inv g) k) hab
      rw [← S.act_mul, ← S.act_mul, G.inv_mul_cancel, S.act_one, S.act_one] at h1
      exact h1
    have hcoef := Quotient.exact (hxf g) (S.act g k s)
    change listCoeff (L.map (fun p => (p.1, S.act g k p.2))) (S.act g k s) = listCoeff L (S.act g k s) at hcoef
    rw [listCoeff_map_inj (S.act g k) hact_inj s L] at hcoef
    exact hcoef.symm
  let c0 : intAbGroup.Carrier := listCoeff L s
  have hinv' : ∀ g : Fin G.order, (listCoeff L (S.act g k s) : intAbGroup.Carrier) = c0 := hinv
  rw [finSum_congr intAbGroup hinv', finSum_const intAbGroup G.order c0, int_nsmul_eq_mul]
  have hpos : Int.ofNat G.order ≠ 0 := Int.ofNat_ne_zero.mpr (Nat.ne_of_gt G.order_pos)
  exact Int.mul_ediv_cancel_left (listCoeff L s) hpos

private def orbPsi {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat) :
    AbHom ((fixedComplex (simplicialGChain S)).obj k)
      ((simplicialGChain (quotientSimplicialSet S)).obj k) where
  toFun := orbPsiFun S k
  map_add := fun a b => by
    let _ := S.dec k
    let _ := orbitDecEq S k
    apply freeAb_ext
    intro o
    rcases Quotient.exists_rep o with ⟨s, rfl⟩
    have hL := orbPsi_coeff S k (((fixedComplex (simplicialGChain S)).obj k).add a b) s
    have hR := @freeAbCoeffFun_add (Orbit S k) (orbitDecEq S k) (Quotient.mk (orbitSetoid S k) s) (orbPsiFun S k a) (orbPsiFun S k b)
    have hA := orbPsi_coeff S k a s
    have hB := orbPsi_coeff S k b s
    have hS := @freeAbCoeffFun_add (S.simplex k) (S.dec k) s a.1 b.1
    exact Eq.trans hL (Eq.trans hS (Eq.trans (congrArg₂ (· + ·) hA.symm hB.symm) hR.symm))

private theorem orbPhi_d {G : FiniteGroup} (S : GSimplicialSet G) (k : Nat)
    (y : ((simplicialGChain (quotientSimplicialSet S)).obj (k + 1)).Carrier) :
    ((fixedComplex (simplicialGChain S)).d k).toFun ((orbPhi S (k + 1)).toFun y) =
    (orbPhi S k).toFun (((simplicialGChain (quotientSimplicialSet S)).d k).toFun y) := by
  let _ := S.dec (k + 1)
  let _ := S.dec k
  let _ := orbitDecEq S (k + 1)
  let _ := orbitDecEq S k
  let lhs : AbHom (freeAbGroup (Orbit S (k + 1))) (fixedObj (simplicialGChain S) k) := {
    toFun := fun z => ((fixedComplex (simplicialGChain S)).d k).toFun ((orbPhi S (k + 1)).toFun z)
    map_add := fun a b => by
      have h1 : (orbPhi S (k + 1)).toFun ((freeAbGroup (Orbit S (k + 1))).add a b) =
          ((fixedComplex (simplicialGChain S)).obj (k + 1)).add ((orbPhi S (k + 1)).toFun a) ((orbPhi S (k + 1)).toFun b) :=
        (orbPhi S (k + 1)).map_add a b
      change ((fixedComplex (simplicialGChain S)).d k).toFun ((orbPhi S (k + 1)).toFun ((freeAbGroup (Orbit S (k + 1))).add a b)) = _
      rw [h1, ((fixedComplex (simplicialGChain S)).d k).map_add]; rfl
  }
  let rhs : AbHom (freeAbGroup (Orbit S (k + 1))) (fixedObj (simplicialGChain S) k) := {
    toFun := fun z => (orbPhi S k).toFun (((simplicialGChain (quotientSimplicialSet S)).d k).toFun z)
    map_add := fun a b => by
      have h1 : ((simplicialGChain (quotientSimplicialSet S)).d k).toFun ((freeAbGroup (Orbit S (k + 1))).add a b) =
          ((simplicialGChain (quotientSimplicialSet S)).obj k).add
            (((simplicialGChain (quotientSimplicialSet S)).d k).toFun a)
            (((simplicialGChain (quotientSimplicialSet S)).d k).toFun b) :=
        ((simplicialGChain (quotientSimplicialSet S)).d k).map_add a b
      change (orbPhi S k).toFun (((simplicialGChain (quotientSimplicialSet S)).d k).toFun ((freeAbGroup (Orbit S (k + 1))).add a b)) = _
      rw [h1, (orbPhi S k).map_add]; rfl
  }
  change lhs.toFun y = rhs.toFun y
  refine freeAbHom_ext lhs rhs (fun o => ?_) y
  rcases Quotient.exists_rep o with ⟨s, rfl⟩
  let os : Orbit S (k + 1) := Quotient.mk (orbitSetoid S (k + 1)) s
  apply Subtype.ext
  have hgen1 : (orbPhi S (k + 1)).toFun (freeAbGen os) =
      normChain (simplicialGChain S) (k + 1) (freeAbGen s) :=
    freeAbLift_gen (fixedObj (simplicialGChain S) (k + 1)) (orbNorm S (k + 1)) os
  change ((simplicialGChain S).d k).toFun ((orbPhi S (k + 1)).toFun (freeAbGen os)).1 =
    ((orbPhi S k).toFun (((simplicialGChain (quotientSimplicialSet S)).d k).toFun (freeAbGen os))).1
  rw [hgen1]
  dsimp only [normChain]
  rw [finSum_hom ((simplicialGChain S).d k)]
  have hd_rhs : ((simplicialGChain (quotientSimplicialSet S)).d k).toFun (freeAbGen os) =
      finSum ((simplicialGChain (quotientSimplicialSet S)).obj k) (k + 2) (fun i =>
        signAct ((simplicialGChain (quotientSimplicialSet S)).obj k) i.val
          (freeAbGen (Quotient.mk (orbitSetoid S k) (S.face k i s)))) := rfl
  rw [hd_rhs, finSum_hom (orbPhi S k)]
  have hval_sum : ∀ (m : Nat) (f : Fin m → ((fixedComplex (simplicialGChain S)).obj k).Carrier),
      (finSum ((fixedComplex (simplicialGChain S)).obj k) m f).1 =
      finSum ((simplicialGChain S).obj k) m (fun i => (f i).1) := by
    intro m f
    induction m with
    | zero => rfl
    | succ m ihm =>
        change ((simplicialGChain S).obj k).add (finSum ((fixedComplex (simplicialGChain S)).obj k) m _).1 _ = _
        rw [ihm]; rfl
  rw [hval_sum (k + 2)]
  have hsign_hom : ∀ (i : Fin (k + 2)),
      ((orbPhi S k).toFun (signAct ((simplicialGChain (quotientSimplicialSet S)).obj k) i.val
        (freeAbGen (Quotient.mk (orbitSetoid S k) (S.face k i s))))).1 =
      signAct ((simplicialGChain S).obj k) i.val
        (finSum ((simplicialGChain S).obj k) G.order (fun g =>
          ((simplicialGChain S).act g k).toFun (freeAbGen (S.face k i s)))) := by
    intro i
    let ofi : Orbit S k := Quotient.mk (orbitSetoid S k) (S.face k i s)
    have hgen_i : (orbPhi S k).toFun (freeAbGen ofi) =
        normChain (simplicialGChain S) k (freeAbGen (S.face k i s)) :=
      freeAbLift_gen (fixedObj (simplicialGChain S) k) (orbNorm S k) ofi
    by_cases hev : i.val % 2 = 0
    · have hl : signAct ((simplicialGChain (quotientSimplicialSet S)).obj k) i.val (freeAbGen ofi) = freeAbGen ofi :=
        if_pos hev
      have hr : signAct ((simplicialGChain S).obj k) i.val
          (finSum ((simplicialGChain S).obj k) G.order (fun g => ((simplicialGChain S).act g k).toFun (freeAbGen (S.face k i s)))) =
          finSum ((simplicialGChain S).obj k) G.order (fun g => ((simplicialGChain S).act g k).toFun (freeAbGen (S.face k i s))) :=
        if_pos hev
      exact Eq.trans (congrArg (fun z => ((orbPhi S k).toFun z).1) hl) (Eq.trans (congrArg Subtype.val hgen_i) hr.symm)
    · have hl : signAct ((simplicialGChain (quotientSimplicialSet S)).obj k) i.val (freeAbGen ofi) =
          ((simplicialGChain (quotientSimplicialSet S)).obj k).neg (freeAbGen ofi) :=
        if_neg hev
      have hr : signAct ((simplicialGChain S).obj k) i.val
          (finSum ((simplicialGChain S).obj k) G.order (fun g => ((simplicialGChain S).act g k).toFun (freeAbGen (S.face k i s)))) =
          ((simplicialGChain S).obj k).neg
            (finSum ((simplicialGChain S).obj k) G.order (fun g => ((simplicialGChain S).act g k).toFun (freeAbGen (S.face k i s)))) :=
        if_neg hev
      have hneg : (orbPhi S k).toFun (((simplicialGChain (quotientSimplicialSet S)).obj k).neg (freeAbGen ofi)) =
          ((fixedComplex (simplicialGChain S)).obj k).neg ((orbPhi S k).toFun (freeAbGen ofi)) :=
        abHom_map_neg (orbPhi S k) (freeAbGen ofi)
      exact Eq.trans (congrArg (fun z => ((orbPhi S k).toFun z).1) hl)
        (Eq.trans (congrArg Subtype.val hneg)
          (Eq.trans (congrArg ((simplicialGChain S).obj k).neg (congrArg Subtype.val hgen_i)) hr.symm))
  rw [finSum_congr ((simplicialGChain S).obj k) hsign_hom]
  have hswap : ∀ (a b : Nat) (F : Fin a → Fin b → ((simplicialGChain S).obj k).Carrier),
      finSum ((simplicialGChain S).obj k) a (fun i => finSum ((simplicialGChain S).obj k) b (fun j => F i j)) =
      finSum ((simplicialGChain S).obj k) b (fun j => finSum ((simplicialGChain S).obj k) a (fun i => F i j)) := by
    intro a b F
    induction a with
    | zero => exact (finSum_zero _ b _ (fun _ => rfl)).symm
    | succ a iha => dsimp only [finSum]; rw [iha, ← finSum_add]
  have hsign_sum : ∀ (i : Fin (k + 2)) (m : Nat) (f : Fin m → ((simplicialGChain S).obj k).Carrier),
      signAct ((simplicialGChain S).obj k) i.val (finSum ((simplicialGChain S).obj k) m f) =
      finSum ((simplicialGChain S).obj k) m (fun j => signAct ((simplicialGChain S).obj k) i.val (f j)) := by
    intro i m f
    by_cases hev : i.val % 2 = 0
    · simp only [signAct, if_pos hev]
    · simp only [signAct, if_neg hev]
      induction m with
      | zero => exact ab_neg_zero _
      | succ m ihm => dsimp only [finSum]; rw [ab_neg_add, ihm]
  have hstep1 : finSum ((simplicialGChain S).obj k) G.order (fun g =>
        ((simplicialGChain S).d k).toFun (((simplicialGChain S).act g (k + 1)).toFun (freeAbGen s))) =
      finSum ((simplicialGChain S).obj k) G.order (fun g =>
        finSum ((simplicialGChain S).obj k) (k + 2) (fun i =>
          signAct ((simplicialGChain S).obj k) i.val (((simplicialGChain S).act g k).toFun (freeAbGen (S.face k i s))))) := by
    apply finSum_congr
    intro g
    let gs : ((simplicialGChain S).obj (k + 1)).Carrier := freeAbGen s
    refine Eq.trans ((simplicialGChain S).act_d g k gs) ?_
    have hd_s : ((simplicialGChain S).d k).toFun gs =
        finSum ((simplicialGChain S).obj k) (k + 2) (fun i =>
          signAct ((simplicialGChain S).obj k) i.val (freeAbGen (S.face k i s))) := rfl
    rw [hd_s, finSum_hom ((simplicialGChain S).act g k)]
    apply finSum_congr
    intro i
    let fi : ((simplicialGChain S).obj k).Carrier := freeAbGen (S.face k i s)
    by_cases hev : i.val % 2 = 0
    · have hl : signAct ((simplicialGChain S).obj k) i.val fi = fi := if_pos hev
      have hr : signAct ((simplicialGChain S).obj k) i.val (((simplicialGChain S).act g k).toFun fi) =
          ((simplicialGChain S).act g k).toFun fi := if_pos hev
      exact Eq.trans (congrArg ((simplicialGChain S).act g k).toFun hl) hr.symm
    · have hl : signAct ((simplicialGChain S).obj k) i.val fi = ((simplicialGChain S).obj k).neg fi := if_neg hev
      have hr : signAct ((simplicialGChain S).obj k) i.val (((simplicialGChain S).act g k).toFun fi) =
          ((simplicialGChain S).obj k).neg (((simplicialGChain S).act g k).toFun fi) := if_neg hev
      exact Eq.trans (congrArg ((simplicialGChain S).act g k).toFun hl)
        (Eq.trans (abHom_map_neg ((simplicialGChain S).act g k) fi) hr.symm)
  rw [hstep1, hswap G.order (k + 2)]
  apply finSum_congr
  intro i
  exact (hsign_sum i G.order _).symm

private theorem chainIso_homology_equiv (C D : ChainComplex)
    (f : ∀ k, AbHom (C.obj k) (D.obj k))
    (g : ∀ k, AbHom (D.obj k) (C.obj k))
    (hfg : ∀ k y, (f k).toFun ((g k).toFun y) = y)
    (hgf : ∀ k x, (g k).toFun ((f k).toFun x) = x)
    (hfd : ∀ k x, (D.d k).toFun ((f (k + 1)).toFun x) = (f k).toFun ((C.d k).toFun x))
    (hgd : ∀ k y, (C.d k).toFun ((g (k + 1)).toFun y) = (g k).toFun ((D.d k).toFun y))
    (n : Nat) :
    ∃ e : Homology C n ≃ Homology D n,
      ∀ x y, e (homologyAdd C n x y) = homologyAdd D n (e x) (e y) := by
  let toH : Homology C n → Homology D n :=
    Quotient.lift
      (fun x => mkHomology D n ⟨(f n).toFun x.1, by
        cases n with
        | zero => trivial
        | succ m => dsimp only [IsCycle]; rw [hfd m x.1, x.2, abHom_map_zero]⟩)
      (fun x y ⟨b, hb⟩ => Quotient.sound ⟨(f (n + 1)).toFun b, by
        rw [hfd n b, hb, (f n).map_add, abHom_map_neg]⟩)
  let invH : Homology D n → Homology C n :=
    Quotient.lift
      (fun y => mkHomology C n ⟨(g n).toFun y.1, by
        cases n with
        | zero => trivial
        | succ m => dsimp only [IsCycle]; rw [hgd m y.1, y.2, abHom_map_zero]⟩)
      (fun x y ⟨b, hb⟩ => Quotient.sound ⟨(g (n + 1)).toFun b, by
        rw [hgd n b, hb, (g n).map_add, abHom_map_neg]⟩)
  refine ⟨{
    toFun := toH
    invFun := invH
    left_inv := fun x => by
      rcases Quotient.exists_rep x with ⟨c, rfl⟩
      apply Quotient.sound
      refine ⟨(C.obj (n + 1)).zero, ?_⟩
      change (C.d n).toFun (C.obj (n + 1)).zero = (C.obj n).add ((g n).toFun ((f n).toFun c.1)) ((C.obj n).neg c.1)
      rw [abHom_map_zero, hgf n c.1, ab_add_neg_cancel]
    right_inv := fun y => by
      rcases Quotient.exists_rep y with ⟨c, rfl⟩
      apply Quotient.sound
      refine ⟨(D.obj (n + 1)).zero, ?_⟩
      change (D.d n).toFun (D.obj (n + 1)).zero = (D.obj n).add ((f n).toFun ((g n).toFun c.1)) ((D.obj n).neg c.1)
      rw [abHom_map_zero, hfg n c.1, ab_add_neg_cancel]
  }, ?_⟩
  intro x y
  rcases Quotient.exists_rep x with ⟨cx, rfl⟩
  rcases Quotient.exists_rep y with ⟨cy, rfl⟩
  apply Quotient.sound
  refine ⟨(D.obj (n + 1)).zero, ?_⟩
  rw [abHom_map_zero]
  cases n with
  | zero => dsimp only [cycleAdd]; rw [(f 0).map_add, ab_add_neg_cancel]
  | succ m => dsimp only [cycleAdd]; rw [(f (m + 1)).map_add, ab_add_neg_cancel]

private theorem part2 (G : FiniteGroup) (S : GSimplicialSet G) (hfree : IsFreeAction S) (n : Nat) :
    ∃ e : Homology (fixedComplex (simplicialGChain S)) n ≃
        Homology (simplicialGChain (quotientSimplicialSet S)).toChainComplex n,
      ∀ x y, e (homologyAdd (fixedComplex (simplicialGChain S)) n x y) =
        homologyAdd (simplicialGChain (quotientSimplicialSet S)).toChainComplex n (e x) (e y) := by
  have hpsi_phi : ∀ k (y : ((simplicialGChain (quotientSimplicialSet S)).obj k).Carrier),
      (orbPsi S k).toFun ((orbPhi S k).toFun y) = y := by
    intro k y
    let _ := S.dec k
    let _ := orbitDecEq S k
    apply freeAb_ext
    intro o
    rcases Quotient.exists_rep o with ⟨s, rfl⟩
    exact Eq.trans (orbPsi_coeff S k ((orbPhi S k).toFun y) s) (orbPhi_coeff S hfree k y s)
  have hphi_psi : ∀ k (x : ((fixedComplex (simplicialGChain S)).obj k).Carrier),
      (orbPhi S k).toFun ((orbPsi S k).toFun x) = x := by
    intro k x
    let _ := S.dec k
    let _ := orbitDecEq S k
    apply Subtype.ext
    apply freeAb_ext
    intro s
    rw [orbPhi_coeff S hfree k ((orbPsi S k).toFun x) s]
    exact orbPsi_coeff S k x s
  have hpsi_d : ∀ k (x : ((fixedComplex (simplicialGChain S)).obj (k + 1)).Carrier),
      ((simplicialGChain (quotientSimplicialSet S)).d k).toFun ((orbPsi S (k + 1)).toFun x) =
      (orbPsi S k).toFun (((fixedComplex (simplicialGChain S)).d k).toFun x) := by
    intro k x
    have h1 := orbPhi_d S k ((orbPsi S (k + 1)).toFun x)
    rw [hphi_psi (k + 1) x] at h1
    have h2 := congrArg (orbPsi S k).toFun h1
    rw [hpsi_phi k] at h2
    exact h2.symm
  exact chainIso_homology_equiv
    (fixedComplex (simplicialGChain S))
    (simplicialGChain (quotientSimplicialSet S)).toChainComplex
    (orbPsi S) (orbPhi S) hpsi_phi hphi_psi hpsi_d (orbPhi_d S) n

/-! ## Section 4: Concrete Z/2 Witnesses (Parts 3, 4, 5) -/

private theorem fin2_all {P : Fin 2 → Prop} (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩) :
    ∀ x : Fin 2, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨n + 2, h⟩ => False.elim (by omega)

private theorem fin4_all {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) :
    ∀ x : Fin 4, P x
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨n + 4, h⟩ => False.elim (by omega)

private def z2Group : FiniteGroup where
  order := 2
  order_pos := by decide
  mul := fun a b => ⟨(a.val + b.val) % 2, Nat.mod_lt _ (by decide)⟩
  one := ⟨0, by decide⟩
  inv := fun a => a
  mul_assoc := fun a b c => Fin.ext (by
    change ((a.val + b.val) % 2 + c.val) % 2 = (a.val + (b.val + c.val) % 2) % 2; omega)
  one_mul := fun a => Fin.ext (by have := a.isLt; change (0 + a.val) % 2 = a.val; omega)
  mul_one := fun a => Fin.ext (by have := a.isLt; change (a.val + 0) % 2 = a.val; omega)
  inv_mul_cancel := fun a => Fin.ext (by have := a.isLt; change (a.val + a.val) % 2 = 0; omega)

/-! ### Part 3: Free 2-point action (iota_* not surjective) -/

private def witnessA : GSimplicialSet z2Group where
  simplex := fun n => match n with | 0 => Fin 2 | _ + 1 => Empty
  dec := fun n => match n with | 0 => inferInstance | _ + 1 => inferInstance
  face := fun n _ x => match n with | 0 => x.elim | _ + 1 => x.elim
  face_face := fun n _ _ x _ => match n with | 0 => x.elim | _ + 1 => x.elim
  act := fun g n => match n with
    | 0 => fun x => ⟨(g.val + x.val) % 2, Nat.mod_lt _ (by decide)⟩
    | _ + 1 => fun x => x.elim
  act_one := fun n x => match n with
    | 0 => Fin.ext (by have := x.isLt; change (0 + x.val) % 2 = x.val; omega)
    | _ + 1 => x.elim
  act_mul := fun g h n x => match n with
    | 0 => Fin.ext (by change ((g.val + h.val) % 2 + x.val) % 2 = (g.val + (h.val + x.val) % 2) % 2; omega)
    | _ + 1 => x.elim
  act_face := fun _ n _ x => match n with | 0 => x.elim | _ + 1 => x.elim

private theorem part3 :
    ∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧ IsFreeAction S ∧
      (∀ a : Homology (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0,
        a = homologyZero (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0) ∧
      ∃ y : Homology (fixedComplex (simplicialGChain S)) 0,
        y ≠ homologyZero (fixedComplex (simplicialGChain S)) 0 ∧
        ∀ a, fixedSimplicialIncl S 0 a ≠ y := by
  refine ⟨z2Group, witnessA, rfl, ?_, ?_, ?_⟩
  · intro n x g hg
    cases n with
    | zero =>
        have hv := congrArg Fin.val hg
        change (g.val + x.val) % 2 = x.val at hv
        have hg2 : g.val < 2 := g.isLt
        have hx2 : x.val < 2 := x.isLt
        exact Fin.ext (by change g.val = 0; omega)
    | succ _ => exact x.elim
  · intro a
    rcases Quotient.exists_rep a with ⟨c, rfl⟩
    apply Quotient.sound
    refine ⟨((simplicialGChain (fixedSimplicialSet witnessA)).obj 1).zero, ?_⟩
    rw [abHom_map_zero]
    let _ := (fixedSimplicialSet witnessA).dec 0
    apply freeAb_ext
    intro s
    exfalso
    have hv := congrArg Fin.val (s.2 ⟨1, by decide⟩)
    change (1 + s.1.val) % 2 = s.1.val at hv
    have hs2 : s.1.val < 2 := s.1.isLt
    omega
  · let v0 : Fin 2 := ⟨0, by decide⟩
    let v1 : Fin 2 := ⟨1, by decide⟩
    let y0 : (freeAbGroup (Fin 2)).Carrier := Quotient.mk (freeAbSetoid (Fin 2)) [(1, v0), (1, v1)]
    have hy0_fix : ∀ g : Fin z2Group.order, ((simplicialGChain witnessA).act g 0).toFun y0 = y0 := by
      intro g
      apply Quotient.sound
      intro a
      revert g a
      exact fin2_all (fin2_all (by decide) (by decide)) (fin2_all (by decide) (by decide))
    let y : Homology (fixedComplex (simplicialGChain witnessA)) 0 :=
      mkHomology (fixedComplex (simplicialGChain witnessA)) 0 ⟨⟨y0, hy0_fix⟩, trivial⟩
    have hy_ne : y ≠ homologyZero (fixedComplex (simplicialGChain witnessA)) 0 := by
      intro heq
      rcases Quotient.exact heq with ⟨b, hb⟩
      have hbv := congrArg Subtype.val hb
      have hb0 : b.1 = ((simplicialGChain witnessA).obj 1).zero := by
        apply freeAb_ext; intro e; exact e.elim
      change ((simplicialGChain witnessA).d 0).toFun b.1 =
        (freeAbGroup (Fin 2)).add y0 ((freeAbGroup (Fin 2)).neg (freeAbGroup (Fin 2)).zero) at hbv
      rw [hb0, abHom_map_zero] at hbv
      have hc := congrArg (freeAbCoeffFun v0) hbv
      rw [freeAbCoeffFun_add, freeAbCoeffFun_neg] at hc
      change (0 : Int) = 1 + -0 at hc
      omega
    refine ⟨y, hy_ne, fun a ha => ?_⟩
    have ha0 : a = homologyZero (simplicialGChain (fixedSimplicialSet witnessA)).toChainComplex 0 := by
      rcases Quotient.exists_rep a with ⟨c, rfl⟩
      apply Quotient.sound
      refine ⟨((simplicialGChain (fixedSimplicialSet witnessA)).obj 1).zero, ?_⟩
      rw [abHom_map_zero]
      let _ := (fixedSimplicialSet witnessA).dec 0
      apply freeAb_ext
      intro s
      exfalso
      have hv := congrArg Fin.val (s.2 ⟨1, by decide⟩)
      change (1 + s.1.val) % 2 = s.1.val at hv
      have hs2 : s.1.val < 2 := s.1.isLt
      omega
    rw [ha0] at ha
    have hzero : fixedSimplicialIncl witnessA 0
        (homologyZero (simplicialGChain (fixedSimplicialSet witnessA)).toChainComplex 0) =
        homologyZero (fixedComplex (simplicialGChain witnessA)) 0 := by
      apply Quotient.sound
      refine ⟨((fixedComplex (simplicialGChain witnessA)).obj 1).zero, ?_⟩
      apply Subtype.ext
      rw [abHom_map_zero]
      apply freeAb_ext
      exact fin2_all rfl rfl
    exact hy_ne (Eq.trans ha.symm hzero)

/-! ### Part 4: Antipodal action on 2-vertex, 2-edge S^1 (j_* not surjective) -/

private def witnessB : GSimplicialSet z2Group where
  simplex := fun n => match n with
    | 0 => Fin 2
    | 1 => Fin 2
    | _ + 2 => Empty
  dec := fun n => match n with
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  face := fun n i x => match n with
    | 0 =>
        if i.val = 0 then ⟨(x.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
        else x
    | _ + 1 => x.elim
  face_face := fun n _ _ x _ => match n with | 0 => x.elim | _ + 1 => x.elim
  act := fun g n => match n with
    | 0 => fun x => ⟨(g.val + x.val) % 2, Nat.mod_lt _ (by decide)⟩
    | 1 => fun x => ⟨(g.val + x.val) % 2, Nat.mod_lt _ (by decide)⟩
    | _ + 2 => fun x => x.elim
  act_one := fun n x => match n with
    | 0 => Fin.ext (by have := x.isLt; change (0 + x.val) % 2 = x.val; omega)
    | 1 => Fin.ext (by have := x.isLt; change (0 + x.val) % 2 = x.val; omega)
    | _ + 2 => x.elim
  act_mul := fun g h n x => match n with
    | 0 => Fin.ext (by change ((g.val + h.val) % 2 + x.val) % 2 = (g.val + (h.val + x.val) % 2) % 2; omega)
    | 1 => Fin.ext (by change ((g.val + h.val) % 2 + x.val) % 2 = (g.val + (h.val + x.val) % 2) % 2; omega)
    | _ + 2 => x.elim
  act_face := fun g n i x => match n with
    | 0 => by
        dsimp only
        split
        · exact Fin.ext (by change ((g.val + x.val) % 2 + 1) % 2 = (g.val + (x.val + 1) % 2) % 2; omega)
        · rfl
    | _ + 1 => x.elim

private theorem part4 :
    ∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧ IsFreeAction S ∧
      ∃ z : HomologyFixed (simplicialGChain S) 0,
        (∀ y, inclHomology (simplicialGChain S) 0 y ≠ z) ∧
        ∃ y, inclHomology (simplicialGChain S) 0 y = homologyFixedNsmul (simplicialGChain S) 0 2 z := by
  refine ⟨z2Group, witnessB, rfl, ?_, ?_⟩
  · intro n x g hg
    cases n with
    | zero =>
        have hv := congrArg Fin.val hg
        change (g.val + x.val) % 2 = x.val at hv
        have hg2 : g.val < 2 := g.isLt; have hx2 : x.val < 2 := x.isLt
        exact Fin.ext (by change g.val = 0; omega)
    | succ m =>
        cases m with
        | zero =>
            have hv := congrArg Fin.val hg
            change (g.val + x.val) % 2 = x.val at hv
            have hg2 : g.val < 2 := g.isLt; have hx2 : x.val < 2 := x.isLt
            exact Fin.ext (by change g.val = 0; omega)
        | succ _ => exact x.elim
  · let v0 : Fin 2 := ⟨0, by decide⟩
    let v1 : Fin 2 := ⟨1, by decide⟩
    let e0 : Fin 2 := ⟨0, by decide⟩
    let gen0 : ((simplicialGChain witnessB).obj 0).Carrier := freeAbGen v0
    have hzfix : ∀ g : Fin z2Group.order,
        actHomology (simplicialGChain witnessB) g 0
          (mkHomology (simplicialGChain witnessB).toChainComplex 0 ⟨gen0, trivial⟩) =
        mkHomology (simplicialGChain witnessB).toChainComplex 0 ⟨gen0, trivial⟩ := by
      refine fin2_all ?_ ?_
      · apply Quotient.sound
        refine ⟨((simplicialGChain witnessB).obj 1).zero, ?_⟩
        rw [abHom_map_zero]
        apply freeAb_ext; exact fin2_all (by decide) (by decide)
      · apply Quotient.sound
        refine ⟨freeAbGen e0, ?_⟩
        apply freeAb_ext; exact fin2_all (by decide) (by decide)
    let z : HomologyFixed (simplicialGChain witnessB) 0 :=
      ⟨mkHomology (simplicialGChain witnessB).toChainComplex 0 ⟨gen0, trivial⟩, hzfix⟩
    let augFun : (freeAbGroup (Fin 2)).Carrier → Int :=
      fun x => freeAbCoeffFun v0 x + freeAbCoeffFun v1 x
    let aug : AbHom (freeAbGroup (Fin 2)) intAbGroup := {
      toFun := augFun
      map_add := fun a b => by
        change freeAbCoeffFun v0 ((freeAbGroup (Fin 2)).add a b) +
          freeAbCoeffFun v1 ((freeAbGroup (Fin 2)).add a b) =
          (freeAbCoeffFun v0 a + freeAbCoeffFun v1 a) + (freeAbCoeffFun v0 b + freeAbCoeffFun v1 b)
        rw [freeAbCoeffFun_add, freeAbCoeffFun_add]; omega
    }
    have haug_d : ∀ b : (freeAbGroup (Fin 2)).Carrier,
        augFun (((simplicialGChain witnessB).d 0).toFun b) = 0 := by
      let comp : AbHom (freeAbGroup (Fin 2)) intAbGroup := {
        toFun := fun b => augFun (((simplicialGChain witnessB).d 0).toFun b)
        map_add := fun a b => by
          have hd : ((simplicialGChain witnessB).d 0).toFun ((freeAbGroup (Fin 2)).add a b) =
              (freeAbGroup (Fin 2)).add (((simplicialGChain witnessB).d 0).toFun a) (((simplicialGChain witnessB).d 0).toFun b) :=
            ((simplicialGChain witnessB).d 0).map_add a b
          change augFun (((simplicialGChain witnessB).d 0).toFun ((freeAbGroup (Fin 2)).add a b)) = _
          rw [hd]; exact aug.map_add _ _
      }
      let zeroHom : AbHom (freeAbGroup (Fin 2)) intAbGroup := {
        toFun := fun _ => (0 : Int)
        map_add := fun _ _ => rfl
      }
      exact freeAbHom_ext comp zeroHom (fin2_all rfl rfl)
    refine ⟨z, ?_, ?_⟩
    · intro y hy
      rcases Quotient.exists_rep y with ⟨c, rfl⟩
      rcases Quotient.exact (congrArg Subtype.val hy) with ⟨b, hb⟩
      have h1 := congrArg augFun hb
      have haug_b : augFun (((simplicialGChain witnessB).d 0).toFun b) = 0 := haug_d b
      let c1 : (freeAbGroup (Fin 2)).Carrier := c.1.1
      let g0 : (freeAbGroup (Fin 2)).Carrier := gen0
      have h1' : (0 : Int) = aug.toFun ((freeAbGroup (Fin 2)).add c1 ((freeAbGroup (Fin 2)).neg g0)) := by
        rw [← haug_b]; exact h1
      rw [aug.map_add c1 ((freeAbGroup (Fin 2)).neg g0), abHom_map_neg aug g0] at h1'
      have hfix1 : freeAbCoeffFun v1 (((simplicialGChain witnessB).act ⟨1, by decide⟩ 0).toFun c.1.1) =
          freeAbCoeffFun v1 c.1.1 := congrArg (freeAbCoeffFun v1) (c.1.2 ⟨1, by decide⟩)
      have hswap : freeAbCoeffFun v1 (((simplicialGChain witnessB).act ⟨1, by decide⟩ 0).toFun c.1.1) =
          freeAbCoeffFun v0 c.1.1 := by
        rcases Quotient.exists_rep c.1.1 with ⟨L, hL⟩
        rw [← hL]
        have hinj : Function.Injective (witnessB.act ⟨1, by decide⟩ 0) :=
          fun a b hab => by
            have hv := congrArg Fin.val hab
            change (1 + a.val) % 2 = (1 + b.val) % 2 at hv
            have ha := a.isLt; have hb := b.isLt
            exact Fin.ext (by omega)
        have hv1 : witnessB.act ⟨1, by decide⟩ 0 v0 = v1 := rfl
        rw [← hv1]
        exact listCoeff_map_inj (witnessB.act ⟨1, by decide⟩ 0) hinj v0 L
      rw [hswap] at hfix1
      have haug_z : augFun gen0 = 1 := by decide
      change (0 : Int) = (freeAbCoeffFun v0 c.1.1 + freeAbCoeffFun v1 c.1.1) + - (augFun gen0) at h1'
      rw [hfix1, haug_z] at h1'
      omega
    · let y0 : FreeAb (Fin 2) := Quotient.mk (freeAbSetoid (Fin 2)) [(1, v0), (1, v1)]
      have hy0_fix : ∀ g : Fin z2Group.order, ((simplicialGChain witnessB).act g 0).toFun y0 = y0 := by
        intro g
        apply Quotient.sound
        intro a
        revert g a
        exact fin2_all (fin2_all (by decide) (by decide)) (fin2_all (by decide) (by decide))
      refine ⟨mkHomology (fixedComplex (simplicialGChain witnessB)) 0 ⟨⟨y0, hy0_fix⟩, trivial⟩, ?_⟩
      apply Subtype.ext
      apply Quotient.sound
      refine ⟨freeAbGen e0, ?_⟩
      apply freeAb_ext
      exact fin2_all rfl rfl

/-! ### Part 5: Reflection on 4-vertex, 4-edge S^1 (both j_* and iota_* non-injective) -/

private def witnessC : GSimplicialSet z2Group where
  simplex := fun n => match n with
    | 0 => Fin 4
    | 1 => Fin 4
    | _ + 2 => Empty
  dec := fun n => match n with
    | 0 => inferInstance
    | 1 => inferInstance
    | _ + 2 => inferInstance
  face := fun n i x => match n with
    | 0 =>
        if i.val = 0 then
          match x.val with
          | 0 => ⟨2, by decide⟩
          | 1 => ⟨1, by decide⟩
          | 2 => ⟨3, by decide⟩
          | _ => ⟨1, by decide⟩
        else
          match x.val with
          | 0 => ⟨0, by decide⟩
          | 1 => ⟨2, by decide⟩
          | 2 => ⟨0, by decide⟩
          | _ => ⟨3, by decide⟩
    | _ + 1 => x.elim
  face_face := fun n _ _ x _ => match n with | 0 => x.elim | _ + 1 => x.elim
  act := fun g n => match n with
    | 0 => fun x =>
        if g.val = 0 then x
        else match x.val with
          | 0 => ⟨0, by decide⟩
          | 1 => ⟨1, by decide⟩
          | 2 => ⟨3, by decide⟩
          | _ => ⟨2, by decide⟩
    | 1 => fun x =>
        if g.val = 0 then x
        else match x.val with
          | 0 => ⟨2, by decide⟩
          | 1 => ⟨3, by decide⟩
          | 2 => ⟨0, by decide⟩
          | _ => ⟨1, by decide⟩
    | _ + 2 => fun x => x.elim
  act_one := fun n x => match n with
    | 0 => rfl
    | 1 => rfl
    | _ + 2 => x.elim
  act_mul := fun g h n x => match n with
    | 0 => by
        revert g h x
        exact fin2_all
          (fin2_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl))
          (fin2_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl))
    | 1 => by
        revert g h x
        exact fin2_all
          (fin2_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl))
          (fin2_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl))
    | _ + 2 => x.elim
  act_face := fun g n i x => match n with
    | 0 => by
        revert g i x
        exact fin2_all
          (fin2_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl))
          (fin2_all (fin4_all rfl rfl rfl rfl) (fin4_all rfl rfl rfl rfl))
    | _ + 1 => x.elim

private theorem part5 :
    ∃ (G : FiniteGroup) (S : GSimplicialSet G),
      G.order = 2 ∧
      (∃ w : Homology (fixedComplex (simplicialGChain S)) 0,
        w ≠ homologyZero (fixedComplex (simplicialGChain S)) 0 ∧
        (inclHomology (simplicialGChain S) 0 w).1 = homologyZero (simplicialGChain S).toChainComplex 0 ∧
        homologyNsmul (fixedComplex (simplicialGChain S)) 0 2 w =
          homologyZero (fixedComplex (simplicialGChain S)) 0) ∧
      (∃ a : Homology (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0,
        a ≠ homologyZero (simplicialGChain (fixedSimplicialSet S)).toChainComplex 0 ∧
        fixedSimplicialIncl S 0 a = homologyZero (fixedComplex (simplicialGChain S)) 0) := by
  refine ⟨z2Group, witnessC, rfl, ?_, ?_⟩
  · let v0 : Fin 4 := ⟨0, by decide⟩
    let v1 : Fin 4 := ⟨1, by decide⟩
    let e0 : Fin 4 := ⟨0, by decide⟩
    let e1 : Fin 4 := ⟨1, by decide⟩
    let e2 : Fin 4 := ⟨2, by decide⟩
    let e3 : Fin 4 := ⟨3, by decide⟩
    let w0 : (freeAbGroup (Fin 4)).Carrier := Quotient.mk (freeAbSetoid (Fin 4)) [(1, v1), (-1, v0)]
    have hw0_fix : ∀ g : Fin z2Group.order, ((simplicialGChain witnessC).act g 0).toFun w0 = w0 := by
      intro g; apply Quotient.sound; intro a
      revert g a
      exact fin2_all (fin4_all (by decide) (by decide) (by decide) (by decide))
        (fin4_all (by decide) (by decide) (by decide) (by decide))
    let w : Homology (fixedComplex (simplicialGChain witnessC)) 0 :=
      mkHomology (fixedComplex (simplicialGChain witnessC)) 0 ⟨⟨w0, hw0_fix⟩, trivial⟩
    have hd_v1 : ∀ b : (freeAbGroup (Fin 4)).Carrier,
        freeAbCoeffFun v1 (((simplicialGChain witnessC).d 0).toFun b) =
        freeAbCoeffFun e1 b + freeAbCoeffFun e3 b := by
      let lhs : AbHom (freeAbGroup (Fin 4)) intAbGroup := {
        toFun := fun b => freeAbCoeffFun v1 (((simplicialGChain witnessC).d 0).toFun b)
        map_add := fun a b => by
          have hd : ((simplicialGChain witnessC).d 0).toFun ((freeAbGroup (Fin 4)).add a b) =
              (freeAbGroup (Fin 4)).add (((simplicialGChain witnessC).d 0).toFun a) (((simplicialGChain witnessC).d 0).toFun b) :=
            ((simplicialGChain witnessC).d 0).map_add a b
          change freeAbCoeffFun v1 (((simplicialGChain witnessC).d 0).toFun ((freeAbGroup (Fin 4)).add a b)) = _
          rw [hd]; exact freeAbCoeffFun_add v1 _ _
      }
      let rhs : AbHom (freeAbGroup (Fin 4)) intAbGroup := {
        toFun := fun b => freeAbCoeffFun e1 b + freeAbCoeffFun e3 b
        map_add := fun a b => by
          change freeAbCoeffFun e1 ((freeAbGroup (Fin 4)).add a b) +
            freeAbCoeffFun e3 ((freeAbGroup (Fin 4)).add a b) =
            (freeAbCoeffFun e1 a + freeAbCoeffFun e3 a) + (freeAbCoeffFun e1 b + freeAbCoeffFun e3 b)
          rw [freeAbCoeffFun_add, freeAbCoeffFun_add]; omega
      }
      exact freeAbHom_ext lhs rhs (fin4_all rfl rfl rfl rfl)
    let bsum : FreeAb (Fin 4) := Quotient.mk (freeAbSetoid (Fin 4)) [(1, e0), (1, e1), (1, e2), (1, e3)]
    have hbsum_fix : ∀ g : Fin z2Group.order, ((simplicialGChain witnessC).act g 1).toFun bsum = bsum := by
      intro g; apply Quotient.sound; intro e
      revert g e
      exact fin2_all (fin4_all (by decide) (by decide) (by decide) (by decide))
        (fin4_all (by decide) (by decide) (by decide) (by decide))
    refine ⟨w, ?_, ?_, ?_⟩
    · intro heq
      rcases Quotient.exact heq with ⟨b, hb⟩
      have hbv : freeAbCoeffFun v1 (((simplicialGChain witnessC).d 0).toFun b.1) =
          freeAbCoeffFun v1 ((freeAbGroup (Fin 4)).add w0 ((freeAbGroup (Fin 4)).neg (freeAbGroup (Fin 4)).zero)) :=
        congrArg (fun u => freeAbCoeffFun v1 u.1) hb
      rw [hd_v1 b.1, freeAbCoeffFun_add, freeAbCoeffFun_neg] at hbv
      have hfix3 := congrArg (freeAbCoeffFun e3) (b.2 ⟨1, by decide⟩)
      have hswap : freeAbCoeffFun e3 (((simplicialGChain witnessC).act ⟨1, by decide⟩ 1).toFun b.1) =
          freeAbCoeffFun e1 b.1 := by
        rcases Quotient.exists_rep b.1 with ⟨L, hL⟩
        rw [← hL]
        have hinj : Function.Injective (witnessC.act ⟨1, by decide⟩ 1) := by
          intro x y hxy
          have hinv : ∀ u : Fin 4, witnessC.act ⟨1, by decide⟩ 1 (witnessC.act ⟨1, by decide⟩ 1 u) = u :=
            fin4_all rfl rfl rfl rfl
          rw [← hinv x, ← hinv y, hxy]
        have he3 : witnessC.act ⟨1, by decide⟩ 1 e1 = e3 := rfl
        rw [← he3]
        exact listCoeff_map_inj (witnessC.act ⟨1, by decide⟩ 1) hinj e1 L
      change freeAbCoeffFun e3 (((simplicialGChain witnessC).act ⟨1, by decide⟩ 1).toFun b.1) = freeAbCoeffFun e3 b.1 at hfix3
      rw [hswap] at hfix3
      have hw1 : freeAbCoeffFun v1 w0 = 1 := by decide
      have hz1 : freeAbCoeffFun v1 (freeAbGroup (Fin 4)).zero = 0 := rfl
      have hbv' : @freeAbCoeffFun (Fin 4) (instDecidableEqFin 4) e1 b.1 +
          @freeAbCoeffFun (Fin 4) (instDecidableEqFin 4) e3 b.1 = 1 + -0 :=
        Eq.trans hbv (by rw [hw1, hz1])
      have hfix3' : @freeAbCoeffFun (Fin 4) (instDecidableEqFin 4) e1 b.1 =
          @freeAbCoeffFun (Fin 4) (instDecidableEqFin 4) e3 b.1 := hfix3
      omega
    · apply Quotient.sound
      refine ⟨Quotient.mk (freeAbSetoid (Fin 4)) [(1, e0), (1, e1)], ?_⟩
      apply freeAb_ext; exact fin4_all rfl rfl rfl rfl
    · apply Quotient.sound
      refine ⟨⟨bsum, hbsum_fix⟩, ?_⟩
      apply Subtype.ext
      apply freeAb_ext; exact fin4_all rfl rfl rfl rfl
  · let fv0 : (fixedSimplicialSet witnessC).simplex 0 :=
      ⟨⟨0, by decide⟩, fin2_all rfl rfl⟩
    let fv1 : (fixedSimplicialSet witnessC).simplex 0 :=
      ⟨⟨1, by decide⟩, fin2_all rfl rfl⟩
    let _ := (fixedSimplicialSet witnessC).dec 0
    let a0 : (freeAbGroup ((fixedSimplicialSet witnessC).simplex 0)).Carrier :=
      Quotient.mk (freeAbSetoid ((fixedSimplicialSet witnessC).simplex 0)) [(2, fv1), (-2, fv0)]
    let a : Homology (simplicialGChain (fixedSimplicialSet witnessC)).toChainComplex 0 :=
      mkHomology (simplicialGChain (fixedSimplicialSet witnessC)).toChainComplex 0 ⟨a0, trivial⟩
    let e0 : Fin 4 := ⟨0, by decide⟩
    let e1 : Fin 4 := ⟨1, by decide⟩
    let e2 : Fin 4 := ⟨2, by decide⟩
    let e3 : Fin 4 := ⟨3, by decide⟩
    let bsum : FreeAb (Fin 4) := Quotient.mk (freeAbSetoid (Fin 4)) [(1, e0), (1, e1), (1, e2), (1, e3)]
    have hbsum_fix : ∀ g : Fin z2Group.order, ((simplicialGChain witnessC).act g 1).toFun bsum = bsum := by
      intro g; apply Quotient.sound; intro e
      revert g e
      exact fin2_all (fin4_all (by decide) (by decide) (by decide) (by decide))
        (fin4_all (by decide) (by decide) (by decide) (by decide))
    refine ⟨a, ?_, ?_⟩
    · intro heq
      rcases Quotient.exact heq with ⟨b, hb⟩
      have hb0 : b = ((simplicialGChain (fixedSimplicialSet witnessC)).obj 1).zero := by
        let _ := (fixedSimplicialSet witnessC).dec 1
        apply freeAb_ext
        intro e
        exfalso
        rcases e with ⟨ev, hev⟩
        have hfix := hev ⟨1, by decide⟩
        clear hev
        revert hfix
        revert ev
        exact fin4_all (fun h => by cases h) (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
      rw [hb0, abHom_map_zero] at hb
      have hc : freeAbCoeffFun fv1 (freeAbGroup ((fixedSimplicialSet witnessC).simplex 0)).zero =
          freeAbCoeffFun fv1 ((freeAbGroup ((fixedSimplicialSet witnessC).simplex 0)).add a0
            ((freeAbGroup ((fixedSimplicialSet witnessC).simplex 0)).neg
              (freeAbGroup ((fixedSimplicialSet witnessC).simplex 0)).zero)) :=
        congrArg (freeAbCoeffFun fv1) hb
      rw [freeAbCoeffFun_add, freeAbCoeffFun_neg] at hc
      have hne : fv0 ≠ fv1 := fun h => by
        have hv := congrArg (fun t => t.1.val) h
        exact absurd hv (by decide)
      have ha1 : freeAbCoeffFun fv1 a0 = 2 := by
        change (if fv1 = fv1 then (2 : Int) else 0) + ((if fv0 = fv1 then (-2 : Int) else 0) + 0) = 2
        simp [hne]
      have hz1 : freeAbCoeffFun fv1 (freeAbGroup ((fixedSimplicialSet witnessC).simplex 0)).zero = 0 := rfl
      rw [ha1, hz1] at hc
      omega
    · apply Quotient.sound
      refine ⟨⟨bsum, hbsum_fix⟩, ?_⟩
      apply Subtype.ext
      apply freeAb_ext; exact fin4_all rfl rfl rfl rfl

end OMA.P_mo_163011

theorem OMA.solution : type_of% @OMA.S_mo_163011.main :=
  ⟨OMA.P_mo_163011.part1, OMA.P_mo_163011.part2,
   OMA.P_mo_163011.part3, OMA.P_mo_163011.part4, OMA.P_mo_163011.part5⟩
