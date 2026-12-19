import OMAReductions.R_wpc_jones_unknot_R1

-- Step wpc-jones-unknot.R1.H1: hypothesis H1 of reduction wpc-jones-unknot.R1
-- Credit: @rongou

namespace JonesUnknotH1

open OMA.S_wpc_jones_unknot
open OMA.R_wpc_jones_unknot_R1
open LaurentPolynomial
open scoped BigOperators Classical

-- ============================================================================
-- SECTION 1: LaurentPolynomial Z helpers (delta, lift4, evalNeg1, coeff)
-- ============================================================================

noncomputable abbrev LP := LaurentPolynomial ℤ

noncomputable def delta : LP := -T 2 - T (-2)

lemma coeff_T_eq (m n : ℤ) : (T n : LP).coeff m = if n = m then 1 else 0 :=
  LaurentPolynomial.T_apply m n

lemma coeff_one_eq (m : ℤ) : (1 : LP).coeff m = if (0 : ℤ) = m then 1 else 0 := by
  rw [← LaurentPolynomial.T_zero]
  exact coeff_T_eq m 0

lemma coeff_add' (p q : LP) (m : ℤ) : (p + q).coeff m = p.coeff m + q.coeff m := rfl
lemma coeff_sub' (p q : LP) (m : ℤ) : (p - q).coeff m = p.coeff m - q.coeff m := rfl
lemma coeff_neg' (p : LP) (m : ℤ) : (-p).coeff m = -(p.coeff m) := rfl

lemma T_mul_T (a b : ℤ) : (T a : LP) * T b = T (a + b) :=
  (LaurentPolynomial.T_add a b).symm

lemma C_neg_one : (C (-1 : ℤ) : LP) = -1 := by
  rw [map_neg, map_one]

lemma C_one' : (C (1 : ℤ) : LP) = 1 := map_one C

-- Homomorphism lift4 : LP ->+* LP sending T k |-> T (4 * k)
noncomputable def lift4 : LP →+* LP :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    ({ toFun := fun k : ℤ => 4 * k
       map_zero' := by ring
       map_add' := fun a b => by ring } : ℤ →+ ℤ)

@[simp] lemma lift4_T (k : ℤ) : lift4 (T k) = T (4 * k) := by
  exact AddMonoidAlgebra.mapDomain_single

lemma lift4_injective : Function.Injective lift4 := by
  have hinj : Function.Injective (fun k : ℤ => 4 * k) := fun a b h => by dsimp at h; omega
  exact AddMonoidAlgebra.mapDomain_injective hinj

-- Ring homomorphism evalNeg1 : LP ->+* Z sending T k |-> (-1)^k
def sgnZ (k : ℤ) : ℤ := if k % 2 = 0 then 1 else -1

lemma sgnZ_zero : sgnZ 0 = 1 := rfl
lemma sgnZ_one : sgnZ 1 = -1 := rfl
lemma sgnZ_neg_one : sgnZ (-1) = -1 := rfl

lemma sgnZ_add (a b : ℤ) : sgnZ (a + b) = sgnZ a * sgnZ b := by
  unfold sgnZ
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
  rcases ha with ha | ha <;> rcases hb with hb | hb <;>
    (have : (a + b) % 2 = (a % 2 + b % 2) % 2 := Int.add_emod a b 2; simp [ha, hb, this])

lemma sgnZ_neg (a : ℤ) : sgnZ (-a) = sgnZ a := by
  unfold sgnZ
  have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
  rcases ha with ha | ha
  · have : (-a) % 2 = 0 := by omega
    simp [ha, this]
  · have : (-a) % 2 = 1 := by omega
    simp [ha, this]

lemma sgnZ_mul_self (a : ℤ) : sgnZ a * sgnZ a = 1 := by
  unfold sgnZ; split_ifs <;> norm_num

noncomputable def evalNeg1Fun (p : LP) : ℤ :=
  p.coeff.sum (fun k c => c * sgnZ k)

lemma evalNeg1Fun_C_mul_T (a : ℤ) (k : ℤ) : evalNeg1Fun (C a * T k) = a * sgnZ k := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]
  unfold evalNeg1Fun
  change (Finsupp.single k a).sum (fun k c => c * sgnZ k) = a * sgnZ k
  rw [Finsupp.sum_single_index (by simp)]

lemma evalNeg1Fun_add (p q : LP) : evalNeg1Fun (p + q) = evalNeg1Fun p + evalNeg1Fun q := by
  unfold evalNeg1Fun
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma evalNeg1Fun_mul (p q : LP) : evalNeg1Fun (p * q) = evalNeg1Fun p * evalNeg1Fun q := by
  induction p using LaurentPolynomial.induction_on' with
  | add p1 p2 ih1 ih2 =>
    rw [add_mul, evalNeg1Fun_add, ih1, ih2, evalNeg1Fun_add, add_mul]
  | C_mul_T m a =>
    induction q using LaurentPolynomial.induction_on' with
    | add q1 q2 ih1 ih2 =>
      rw [mul_add, evalNeg1Fun_add, ih1, ih2, evalNeg1Fun_add, mul_add]
    | C_mul_T k b =>
      have hmul : (C a * T m : LP) * (C b * T k) = C (a * b) * T (m + k) := by
        rw [map_mul, T_add]; ring
      rw [hmul, evalNeg1Fun_C_mul_T, evalNeg1Fun_C_mul_T, evalNeg1Fun_C_mul_T, sgnZ_add]
      ring

noncomputable def evalNeg1 : LP →+* ℤ where
  toFun := evalNeg1Fun
  map_one' := by
    have h1 : (1 : LP) = C 1 * T 0 := by simp
    rw [h1, evalNeg1Fun_C_mul_T, sgnZ_zero]; ring
  map_mul' := evalNeg1Fun_mul
  map_zero' := by
    have h0 : (0 : LP) = C 0 * T 0 := by simp
    rw [h0, evalNeg1Fun_C_mul_T]; ring
  map_add' := evalNeg1Fun_add

@[simp] lemma evalNeg1_T (k : ℤ) : evalNeg1 (T k) = sgnZ k := by
  have h : (T k : LP) = C 1 * T k := by simp
  change evalNeg1Fun (T k) = sgnZ k
  rw [h, evalNeg1Fun_C_mul_T, one_mul]

@[simp] lemma evalNeg1_C (a : ℤ) : evalNeg1 (C a) = a := by
  have h : (C a : LP) = C a * T 0 := by simp
  change evalNeg1Fun (C a) = a
  rw [h, evalNeg1Fun_C_mul_T, sgnZ_zero, mul_one]

-- ============================================================================
-- SECTION 2: General boundary-gluing connected-component machinery
-- ============================================================================

def symmRefl {m : ℕ} (R : Fin m → Fin m → Bool) (a b : Fin m) : Bool :=
  (a == b) || R a b || R b a

def relSq {m : ℕ} (R : Fin m → Fin m → Bool) (a b : Fin m) : Bool :=
  (List.finRange m).any (fun c => R a c && R c b)

def eqvClose {m : ℕ} (R : Fin m → Fin m → Bool) : Fin m → Fin m → Bool :=
  relSq (relSq (relSq (relSq (symmRefl R))))

def isEqvBool {m : ℕ} (R : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all (fun a => R a a) &&
  (List.finRange m).all (fun a => (List.finRange m).all (fun b => !(R a b) || R b a)) &&
  (List.finRange m).all (fun a => (List.finRange m).all (fun b =>
    (List.finRange m).all (fun c => !(R a b && R b c) || R a c)))

def relSubBool {m : ℕ} (R1 R2 : Fin m → Fin m → Bool) : Bool :=
  (List.finRange m).all (fun a => (List.finRange m).all (fun b => !(R1 a b) || R2 a b))

lemma eqvGen_of_symmRefl {m : ℕ} {R : Fin m → Fin m → Bool} {a b : Fin m}
    (h : symmRefl R a b = true) :
    Relation.EqvGen (fun x y => R x y = true) a b := by
  simp only [symmRefl, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | h1) | h2
  · exact Relation.EqvGen.refl _
  · exact Relation.EqvGen.rel _ _ h1
  · exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ h2)

lemma eqvGen_of_relSq {m : ℕ} {P : Fin m → Fin m → Prop}
    {R : Fin m → Fin m → Bool}
    (hR : ∀ x y, R x y = true → Relation.EqvGen P x y)
    {a b : Fin m} (h : relSq R a b = true) :
    Relation.EqvGen P a b := by
  simp only [relSq, List.any_eq_true, Bool.and_eq_true] at h
  obtain ⟨c, -, h1, h2⟩ := h
  exact Relation.EqvGen.trans _ _ _ (hR a c h1) (hR c b h2)

lemma eqvGen_of_eqvClose {m : ℕ} {R : Fin m → Fin m → Bool} {a b : Fin m}
    (h : eqvClose R a b = true) :
    Relation.EqvGen (fun x y => R x y = true) a b :=
  eqvGen_of_relSq (fun _ _ h1 => eqvGen_of_relSq (fun _ _ h2 =>
    eqvGen_of_relSq (fun _ _ h3 => eqvGen_of_relSq (fun _ _ h4 =>
      eqvGen_of_symmRefl h4) h3) h2) h1) h

lemma eqvGen_iff_bool {m : ℕ} {R E : Fin m → Fin m → Bool}
    (hsub : relSubBool R E = true)
    (heqv : isEqvBool E = true)
    (hrev : relSubBool E (eqvClose R) = true) :
    ∀ a b : Fin m, Relation.EqvGen (fun x y => R x y = true) a b ↔ E a b = true := by
  have hRE : ∀ a b, R a b = true → E a b = true := by
    intro a b hab
    simp only [relSubBool, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true'] at hsub
    rcases hsub a b with h | h
    · rw [hab] at h; simp at h
    · exact h
  have hEC : ∀ a b, E a b = true → eqvClose R a b = true := by
    intro a b hab
    simp only [relSubBool, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true'] at hrev
    rcases hrev a b with h | h
    · rw [hab] at h; simp at h
    · exact h
  simp only [isEqvBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true'] at heqv
  obtain ⟨⟨hrefl, hsymm⟩, htrans⟩ := heqv
  intro a b
  constructor
  · intro h
    induction h with
    | rel x y hxy => exact hRE x y hxy
    | refl x => exact hrefl x
    | symm x y _ ih =>
      rcases hsymm x y with h | h
      · rw [ih] at h; simp at h
      · exact h
    | trans x y z _ _ ih1 ih2 =>
      rcases htrans x y z with h | h
      · rw [ih1, ih2] at h; simp at h
      · exact h
  · intro hab
    exact eqvGen_of_eqvClose (hEC a b hab)

def isMinRep {m : ℕ} (E : Fin m → Fin m → Bool) (x : Fin m) : Bool :=
  (List.finRange m).all (fun y => !(E x y) || decide (x.val ≤ y.val))

def countClasses {m : ℕ} (E : Fin m → Fin m → Bool) : ℕ :=
  ((List.finRange m).filter (isMinRep E)).length

lemma card_quot_eq_countClasses {m : ℕ} {E : Fin m → Fin m → Bool}
    (heqv : isEqvBool E = true) :
    Nat.card (Quot (fun a b : Fin m => E a b = true)) = countClasses E := by
  simp only [isEqvBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true'] at heqv
  obtain ⟨⟨hrefl, hsymm⟩, htrans⟩ := heqv
  have hsymm' : ∀ x y, E x y = true → E y x = true := fun x y h => by
    rcases hsymm x y with h1 | h1
    · rw [h] at h1; simp at h1
    · exact h1
  have htrans' : ∀ x y z, E x y = true → E y z = true → E x z = true := fun x y z h1 h2 => by
    rcases htrans x y z with h | h
    · rw [h1, h2] at h; simp at h
    · exact h
  have hquot_eq : ∀ a b : Fin m,
      Quot.mk (fun x y => E x y = true) a = Quot.mk (fun x y => E x y = true) b ↔ E a b = true := by
    intro a b
    constructor
    · intro h
      have he := Quot.eq.mp h
      clear h
      induction he with
      | rel x y hxy => exact hxy
      | refl x => exact hrefl x
      | symm x y _ ih => exact hsymm' x y ih
      | trans x y z _ _ ih1 ih2 => exact htrans' x y z ih1 ih2
    · intro h
      exact Quot.sound h
  have hmin_spec : ∀ x : Fin m, isMinRep E x = true ↔ ∀ y : Fin m, E x y = true → x.val ≤ y.val := by
    intro x
    simp only [isMinRep, List.all_eq_true, List.mem_finRange, true_implies,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    constructor
    · intro h y hy
      rcases h y with h1 | h1
      · rw [hy] at h1; simp at h1
      · exact h1
    · intro h y
      by_cases hy : E x y = true
      · exact Or.inr (h y hy)
      · exact Or.inl (Bool.eq_false_iff.mpr hy)
  let Reps := { x : Fin m // isMinRep E x = true }
  have hbij : Function.Bijective (fun r : Reps => Quot.mk (fun a b => E a b = true) r.1) := by
    constructor
    · intro r1 r2 h
      have he := (hquot_eq r1.1 r2.1).mp h
      have hle1 : r1.1.val ≤ r2.1.val := (hmin_spec r1.1).mp r1.2 r2.1 he
      have hle2 : r2.1.val ≤ r1.1.val := (hmin_spec r2.1).mp r2.2 r1.1 (hsymm' _ _ he)
      exact Subtype.ext (Fin.ext (le_antisymm hle1 hle2))
    · intro q
      refine Quot.inductionOn q (fun a => ?_)
      let cls := Finset.univ.filter (fun y : Fin m => E a y = true)
      have hne : cls.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl a⟩⟩
      let xmin := cls.min' hne
      have hxmin_mem : E a xmin = true := (Finset.mem_filter.mp (Finset.min'_mem cls hne)).2
      have hxmin_rep : isMinRep E xmin = true := by
        rw [hmin_spec]
        intro y hy
        exact Finset.min'_le cls y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans' a xmin y hxmin_mem hy⟩)
      exact ⟨⟨xmin, hxmin_rep⟩, (hquot_eq xmin a).mpr (hsymm' a xmin hxmin_mem)⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card]
  have hcard : Fintype.card Reps = (Finset.univ.filter (fun x : Fin m => isMinRep E x = true)).card :=
    Fintype.card_subtype _
  rw [hcard]
  have hnd : ((List.finRange m).filter (isMinRep E)).Nodup := (List.nodup_finRange m).filter _
  rw [countClasses, ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext x
  simp

-- Abstract boundary-edge gluing theorem
def addBdGraph {V B : Type*} (G : SimpleGraph V) (f : B → V) (E : B → B → Prop) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ (G.Adj u v ∨
    ∃ a b : B, ((f a = u ∧ f b = v) ∨ (f a = v ∧ f b = u)) ∧ E a b)
  symm.symm _ _ h := ⟨h.1.symm, h.2.imp (fun h' => h'.symm) (fun ⟨a, b, hor, hab⟩ => ⟨a, b, hor.symm, hab⟩)⟩
  loopless.irrefl _ h := h.1 rfl

lemma addBdGraph_le {V B : Type*} (G : SimpleGraph V) (f : B → V) (E : B → B → Prop)
    {u v : V} (h : G.Adj u v) : (addBdGraph G f E).Adj u v :=
  ⟨G.ne_of_adj h, Or.inl h⟩

lemma addBdGraph_reachable_of_G {V B : Type*} {G : SimpleGraph V} {f : B → V} {E : B → B → Prop}
    {u v : V} (h : G.Reachable u v) : (addBdGraph G f E).Reachable u v := by
  obtain ⟨w⟩ := h
  exact ⟨w.mapLe (fun _ _ hadj => addBdGraph_le G f E hadj)⟩

lemma addBdGraph_reachable_int {V B : Type*} {G : SimpleGraph V} {f : B → V} {E : B → B → Prop}
    {u v : V} (hint : ∀ a : B, ¬ G.Reachable u (f a))
    (h : (addBdGraph G f E).Reachable u v) : G.Reachable u v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact SimpleGraph.Reachable.refl _
  | @cons x y z hxy w' ih =>
    have hxyG : G.Adj x y := by
      rcases hxy.2 with hG | ⟨a, b, hor, _⟩
      · exact hG
      · exfalso
        rcases hor with ⟨hax, _⟩ | ⟨_, hbx⟩
        · exact hint a (by rw [hax])
        · exact hint b (by rw [hbx])
    have hint_y : ∀ a : B, ¬ G.Reachable y (f a) := fun a hya =>
      hint a (SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hxyG) hya)
    exact SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable hxyG) (ih hint_y)

lemma addBdGraph_reachable_bd_aux {V B : Type*} {G : SimpleGraph V} {f : B → V} {E : B → B → Prop}
    {u v : V} (w : (addBdGraph G f E).Walk u v) :
    ∀ (a : B), G.Reachable (f a) u →
      ∀ b : B, G.Reachable v (f b) →
      Relation.EqvGen (fun x y : B => G.Reachable (f x) (f y) ∨ E x y) a b := by
  induction w with
  | nil =>
    intro a hau b hvb
    exact Relation.EqvGen.rel a b (Or.inl (hau.trans hvb))
  | @cons x y z hxy w' ih =>
    intro a hax b hzb
    rcases hxy.2 with hG | ⟨a1, b1, hor, hab1⟩
    · exact ih a (hax.trans hG.reachable) b hzb
    · rcases hor with ⟨h1x, h1y⟩ | ⟨h1y, h1x⟩
      · have h1 : Relation.EqvGen (fun x y : B => G.Reachable (f x) (f y) ∨ E x y) a a1 :=
          Relation.EqvGen.rel a a1 (Or.inl (h1x.symm ▸ hax))
        have h2 : Relation.EqvGen (fun x y : B => G.Reachable (f x) (f y) ∨ E x y) a1 b1 :=
          Relation.EqvGen.rel a1 b1 (Or.inr hab1)
        have h3 := ih b1 (by rw [h1y]) b hzb
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3
      · have h1 : Relation.EqvGen (fun x y : B => G.Reachable (f x) (f y) ∨ E x y) a b1 :=
          Relation.EqvGen.rel a b1 (Or.inl (h1x.symm ▸ hax))
        have h2 : Relation.EqvGen (fun x y : B => G.Reachable (f x) (f y) ∨ E x y) b1 a1 :=
          Relation.EqvGen.symm _ _ (Relation.EqvGen.rel a1 b1 (Or.inr hab1))
        have h3 := ih a1 (by rw [h1y]) b hzb
        exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.trans _ _ _ h1 h2) h3

lemma addBdGraph_reachable_bd_iff {V B : Type*} {G : SimpleGraph V} {f : B → V} {E : B → B → Prop}
    (a b : B) :
    (addBdGraph G f E).Reachable (f a) (f b) ↔
      Relation.EqvGen (fun x y : B => G.Reachable (f x) (f y) ∨ E x y) a b := by
  constructor
  · rintro ⟨w⟩
    exact addBdGraph_reachable_bd_aux w a (SimpleGraph.Reachable.refl _) b (SimpleGraph.Reachable.refl _)
  · intro h
    induction h with
    | rel x y hxy =>
      rcases hxy with hG | hE
      · exact addBdGraph_reachable_of_G hG
      · by_cases heq : f x = f y
        · rw [heq]
        · exact SimpleGraph.Adj.reachable ⟨heq, Or.inr ⟨x, y, Or.inl ⟨rfl, rfl⟩, hE⟩⟩
    | refl x => exact SimpleGraph.Reachable.refl _
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

noncomputable def addBdGraph_comp_equiv {V B : Type*} (G : SimpleGraph V) (f : B → V)
    (E : B → B → Prop) :
    let R' := Relation.EqvGen (fun x y : B => G.Reachable (f x) (f y) ∨ E x y)
    { c : G.ConnectedComponent // ∀ a : B, c ≠ G.connectedComponentMk (f a) } ⊕ Quot R' ≃
      (addBdGraph G f E).ConnectedComponent := by
  intro R'
  let toFun : { c : G.ConnectedComponent // ∀ a : B, c ≠ G.connectedComponentMk (f a) } ⊕ Quot R' →
      (addBdGraph G f E).ConnectedComponent := fun s =>
    match s with
    | Sum.inl ⟨c, _⟩ =>
      Quot.lift (fun v => (addBdGraph G f E).connectedComponentMk v)
        (fun _ _ h => SimpleGraph.ConnectedComponent.eq.mpr (addBdGraph_reachable_of_G h)) c
    | Sum.inr q =>
      Quot.lift (fun a : B => (addBdGraph G f E).connectedComponentMk (f a))
        (fun a b hab => SimpleGraph.ConnectedComponent.eq.mpr
          ((addBdGraph_reachable_bd_iff a b).mpr hab)) q
  refine Equiv.ofBijective toFun ⟨?_, ?_⟩
  · intro s1 s2 h
    rcases s1 with ⟨c1, hc1⟩ | q1 <;> rcases s2 with ⟨c2, hc2⟩ | q2
    · induction c1 using SimpleGraph.ConnectedComponent.ind with | _ v1 =>
      induction c2 using SimpleGraph.ConnectedComponent.ind with | _ v2 =>
      have hreach : (addBdGraph G f E).Reachable v1 v2 :=
        SimpleGraph.ConnectedComponent.eq.mp h
      have hint1 : ∀ a : B, ¬ G.Reachable v1 (f a) := fun a hr =>
        hc1 a (SimpleGraph.ConnectedComponent.eq.mpr hr)
      have hG : G.Reachable v1 v2 := addBdGraph_reachable_int hint1 hreach
      exact congrArg Sum.inl (Subtype.ext (SimpleGraph.ConnectedComponent.eq.mpr hG))
    · induction c1 using SimpleGraph.ConnectedComponent.ind with | _ v1 =>
      induction q2 using Quot.ind with | _ a2 =>
      exfalso
      have hreach : (addBdGraph G f E).Reachable v1 (f a2) :=
        SimpleGraph.ConnectedComponent.eq.mp h
      have hint1 : ∀ a : B, ¬ G.Reachable v1 (f a) := fun a hr =>
        hc1 a (SimpleGraph.ConnectedComponent.eq.mpr hr)
      exact hint1 a2 (addBdGraph_reachable_int hint1 hreach)
    · induction q1 using Quot.ind with | _ a1 =>
      induction c2 using SimpleGraph.ConnectedComponent.ind with | _ v2 =>
      exfalso
      have hreach : (addBdGraph G f E).Reachable v2 (f a1) :=
        (SimpleGraph.ConnectedComponent.eq.mp h).symm
      have hint2 : ∀ a : B, ¬ G.Reachable v2 (f a) := fun a hr =>
        hc2 a (SimpleGraph.ConnectedComponent.eq.mpr hr)
      exact hint2 a1 (addBdGraph_reachable_int hint2 hreach)
    · induction q1 using Quot.ind with | _ a1 =>
      induction q2 using Quot.ind with | _ a2 =>
      have hreach : (addBdGraph G f E).Reachable (f a1) (f a2) :=
        SimpleGraph.ConnectedComponent.eq.mp h
      exact congrArg Sum.inr (Quot.sound ((addBdGraph_reachable_bd_iff a1 a2).mp hreach))
  · intro c
    induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
    by_cases hbd : ∃ a : B, G.Reachable v (f a)
    · obtain ⟨a, ha⟩ := hbd
      refine ⟨Sum.inr (Quot.mk R' a), ?_⟩
      exact SimpleGraph.ConnectedComponent.eq.mpr (addBdGraph_reachable_of_G ha.symm)
    · push Not at hbd
      refine ⟨Sum.inl ⟨G.connectedComponentMk v, fun a h => hbd a (SimpleGraph.ConnectedComponent.eq.mp h)⟩, rfl⟩

lemma addBdGraph_comp_equiv_inr {V B : Type*} (G : SimpleGraph V) (f : B → V)
    (E : B → B → Prop) (a : B) :
    addBdGraph_comp_equiv G f E (Sum.inr (Quot.mk _ a)) =
      (addBdGraph G f E).connectedComponentMk (f a) := rfl

-- Open state graph on Fin (L + 1) x Fin (n + 1)
def openArcGen (n L : ℕ) (gen : Fin L → Fin n) (s : Fin L → Bool)
    (a b : Fin (L + 1) × Fin (n + 1)) : Prop :=
  ∃ k : Fin L,
    let i := (gen k).val
    let straight := a.1.val = k.val ∧ b.1.val = k.val + 1 ∧ a.2 = b.2
    if s k then
      (straight ∧ a.2.val ≠ i ∧ a.2.val ≠ i + 1) ∨
      (a.1.val = k.val ∧ b.1.val = k.val ∧ a.2.val = i ∧ b.2.val = i + 1) ∨
      (a.1.val = k.val + 1 ∧ b.1.val = k.val + 1 ∧ a.2.val = i ∧ b.2.val = i + 1)
    else straight

def openGraphGen (n L : ℕ) (gen : Fin L → Fin n) (s : Fin L → Bool) :
    SimpleGraph (Fin (L + 1) × Fin (n + 1)) where
  Adj a b := a ≠ b ∧ (openArcGen n L gen s a b ∨ openArcGen n L gen s b a)
  symm.symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless.irrefl _ h := h.1 rfl

-- Boundary points indexed by Fin (2 * (n + 1)): 0..n = left (col 0), n+1..2n+1 = right (col L)
def embedBd (n L : ℕ) (p : Fin (2 * (n + 1))) : Fin (L + 1) × Fin (n + 1) :=
  if h : p.val < n + 1 then
    (⟨0, Nat.zero_lt_succ L⟩, ⟨p.val, h⟩)
  else
    (⟨L, Nat.lt_succ_self L⟩, ⟨p.val - (n + 1), by omega⟩)

def closeEdge (n : ℕ) (p q : Fin (2 * (n + 1))) : Bool :=
  decide (p.val < n + 1 ∧ q.val = p.val + (n + 1))

def intComps (n L : ℕ) (gen : Fin L → Fin n) (s : Fin L → Bool) : Type :=
  { c : (openGraphGen n L gen s).ConnectedComponent //
    ∀ p : Fin (2 * (n + 1)), c ≠ (openGraphGen n L gen s).connectedComponentMk (embedBd n L p) }

lemma stateGraph_eq_addBdGraph {n : ℕ} (w : Word n) (s : Fin w.length → Bool) :
    stateGraph w s =
      addBdGraph (openGraphGen n w.length (fun k => (w.get k).1) s)
        (embedBd n w.length) (fun p q => closeEdge n p q = true) := by
  ext a b
  simp only [stateGraph, addBdGraph, openGraphGen, closeEdge, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, harc | harc⟩
    · rcases harc with ⟨ha0, hbl, h2⟩ | hopen
      · refine ⟨hne, Or.inr ⟨⟨a.2.val, by omega⟩, ⟨a.2.val + (n + 1), by omega⟩,
          Or.inl ⟨?_, ?_⟩, by dsimp only; omega, rfl⟩⟩
        · simp [embedBd, a.2.isLt]; exact Prod.ext (Fin.ext ha0.symm) rfl
        · have hnot : ¬ a.2.val + (n + 1) < n + 1 := by omega
          simp only [embedBd, hnot, ↓reduceDIte, Nat.add_sub_cancel]
          exact Prod.ext (Fin.ext hbl.symm) h2
      · exact ⟨hne, Or.inl ⟨hne, Or.inl hopen⟩⟩
    · rcases harc with ⟨hb0, hal, h2⟩ | hopen
      · refine ⟨hne, Or.inr ⟨⟨b.2.val, by omega⟩, ⟨b.2.val + (n + 1), by omega⟩,
          Or.inr ⟨?_, ?_⟩, by dsimp only; omega, rfl⟩⟩
        · simp [embedBd, b.2.isLt]; exact Prod.ext (Fin.ext hb0.symm) rfl
        · have hnot : ¬ b.2.val + (n + 1) < n + 1 := by omega
          simp only [embedBd, hnot, ↓reduceDIte, Nat.add_sub_cancel]
          exact Prod.ext (Fin.ext hal.symm) h2
      · exact ⟨hne, Or.inl ⟨hne, Or.inr hopen⟩⟩
  · rintro ⟨hne, ⟨_, hopen | hopen⟩ | ⟨p, q, hor, hp, hq⟩⟩
    · exact ⟨hne, Or.inl (Or.inr hopen)⟩
    · exact ⟨hne, Or.inr (Or.inr hopen)⟩
    · rcases hor with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨hne, Or.inl (Or.inl ?_)⟩
        have hnot : ¬ q.val < n + 1 := by omega
        simp only [embedBd, hp, hnot, ↓reduceDIte]
        exact ⟨trivial, trivial, Fin.ext (by dsimp only; omega)⟩
      · refine ⟨hne, Or.inr (Or.inl ?_)⟩
        have hnot : ¬ q.val < n + 1 := by omega
        simp only [embedBd, hp, hnot, ↓reduceDIte]
        exact ⟨trivial, trivial, Fin.ext (by dsimp only; omega)⟩

lemma card_stateGraph_eq {n : ℕ} (w : Word n) (s : Fin w.length → Bool)
    (P : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) → Bool)
    (hP : ∀ p q, (openGraphGen n w.length (fun k => (w.get k).1) s).Reachable
        (embedBd n w.length p) (embedBd n w.length q) ↔ P p q = true)
    (E : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) → Bool)
    (hE : ∀ p q, Relation.EqvGen (fun x y => P x y = true ∨ closeEdge n x y = true) p q ↔
        E p q = true)
    (hEeqv : isEqvBool E = true) :
    Nat.card (stateGraph w s).ConnectedComponent =
      Nat.card (intComps n w.length (fun k => (w.get k).1) s) + countClasses E := by
  rw [stateGraph_eq_addBdGraph]
  let G := openGraphGen n w.length (fun k => (w.get k).1) s
  let R' := Relation.EqvGen (fun x y : Fin (2 * (n + 1)) =>
    G.Reachable (embedBd n w.length x) (embedBd n w.length y) ∨ closeEdge n x y = true)
  have heq := addBdGraph_comp_equiv G (embedBd n w.length) (fun p q => closeEdge n p q = true)
  rw [← Nat.card_congr heq, Nat.card_sum]
  congr 1
  have hReq : R' = (fun x y => E x y = true) := by
    ext x y
    have hrel : (fun a b => G.Reachable (embedBd n w.length a) (embedBd n w.length b) ∨
        closeEdge n a b = true) = (fun a b => P a b = true ∨ closeEdge n a b = true) := by
      ext a b; rw [hP a b]
    show R' x y ↔ E x y = true
    unfold R'
    rw [hrel]
    exact hE x y
  change Nat.card (Quot R') = countClasses E
  rw [hReq]
  exact card_quot_eq_countClasses hEeqv

-- Gluing one slice (L -> L + 1)
-- 3-column boundary indexed by Fin (3 * (n + 1)): 0..n = col 0, n+1..2n+1 = col L, 2n+2..3n+2 = col L+1
def embed3 (n L : ℕ) (p : Fin (3 * (n + 1))) : Fin (L + 2) × Fin (n + 1) :=
  if h1 : p.val < n + 1 then
    (⟨0, by omega⟩, ⟨p.val, h1⟩)
  else if h2 : p.val < 2 * (n + 1) then
    (⟨L, by omega⟩, ⟨p.val - (n + 1), by omega⟩)
  else
    (⟨L + 1, by omega⟩, ⟨p.val - 2 * (n + 1), by omega⟩)

def bdTo3 (n : ℕ) (p : Fin (2 * (n + 1))) : Fin (3 * (n + 1)) :=
  if h : p.val < n + 1 then ⟨p.val, by omega⟩
  else ⟨p.val + (n + 1), by omega⟩

lemma embed3_bdTo3 (n L : ℕ) (p : Fin (2 * (n + 1))) :
    embed3 n L (bdTo3 n p) = embedBd n (L + 1) p := by
  by_cases h : p.val < n + 1
  · simp [embed3, bdTo3, embedBd, h]
  · have h1 : ¬ p.val + (n + 1) < n + 1 := by omega
    have h2 : ¬ p.val + (n + 1) < 2 * (n + 1) := by omega
    simp only [embed3, bdTo3, embedBd, h, h1, h2, ↓reduceDIte]
    exact Prod.ext rfl (Fin.ext (by dsimp only; omega))

def liftP3 (n : ℕ) (P : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) → Bool)
    (p q : Fin (3 * (n + 1))) : Bool :=
  if hp : p.val < 2 * (n + 1) then
    if hq : q.val < 2 * (n + 1) then P ⟨p.val, hp⟩ ⟨q.val, hq⟩
    else false
  else false

def sliceEdge3 (n : ℕ) (i : Fin n) (b : Bool) (p q : Fin (3 * (n + 1))) : Bool :=
  let m := n + 1
  if b then
    decide (
      (m ≤ p.val ∧ p.val < 2 * m ∧ q.val = p.val + m ∧ p.val - m ≠ i.val ∧ p.val - m ≠ i.val + 1) ∨
      (p.val = m + i.val ∧ q.val = m + i.val + 1) ∨
      (p.val = 2 * m + i.val ∧ q.val = 2 * m + i.val + 1))
  else
    decide (m ≤ p.val ∧ p.val < 2 * m ∧ q.val = p.val + m)

def glueStepRel (n : ℕ) (P : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) → Bool)
    (i : Fin n) (b : Bool) (p q : Fin (3 * (n + 1))) : Bool :=
  liftP3 n P p q || sliceEdge3 n i b p q

def isIntMinRep3 (n : ℕ) (E : Fin (3 * (n + 1)) → Fin (3 * (n + 1)) → Bool)
    (x : Fin (3 * (n + 1))) : Bool :=
  isMinRep E x &&
  (List.finRange (3 * (n + 1))).all (fun y =>
    !(E x y) || decide (n + 1 ≤ y.val ∧ y.val < 2 * (n + 1)))

def countIntClasses3 (n : ℕ) (E : Fin (3 * (n + 1)) → Fin (3 * (n + 1)) → Bool) : ℕ :=
  ((List.finRange (3 * (n + 1))).filter (isIntMinRep3 n E)).length

def disjOpenGraph (n L : ℕ) (gen : Fin L → Fin n) (s : Fin L → Bool) :
    SimpleGraph (Fin (L + 2) × Fin (n + 1)) where
  Adj a b := ∃ (a1 b1 : Fin (L + 1)), a.1 = a1.castSucc ∧ b.1 = b1.castSucc ∧
    (openGraphGen n L gen s).Adj (a1, a.2) (b1, b.2)
  symm.symm _ _ := fun ⟨a1, b1, ha, hb, hadj⟩ => ⟨b1, a1, hb, ha, hadj.symm⟩
  loopless.irrefl _ := fun ⟨a1, b1, ha, hb, hadj⟩ => by
    have h1 : a1 = b1 := Fin.castSucc_injective _ (ha.symm.trans hb)
    subst h1
    exact (openGraphGen n L gen s).loopless.irrefl _ hadj

lemma disjOpenGraph_reachable_iff {n L : ℕ} {gen : Fin L → Fin n} {s : Fin L → Bool}
    (a b : Fin (L + 2) × Fin (n + 1)) :
    (disjOpenGraph n L gen s).Reachable a b ↔
      a = b ∨ ∃ (a1 b1 : Fin (L + 1)), a.1 = a1.castSucc ∧ b.1 = b1.castSucc ∧
        (openGraphGen n L gen s).Reachable (a1, a.2) (b1, b.2) := by
  constructor
  · rintro ⟨w⟩
    induction w with
    | nil => exact Or.inl rfl
    | @cons x y z hxy w' ih =>
      obtain ⟨x1, y1, hx1, hy1, hadj⟩ := hxy
      rcases ih with rfl | ⟨y1', z1, hy1', hz1, hreach⟩
      · exact Or.inr ⟨x1, y1, hx1, hy1, hadj.reachable⟩
      · have hy_eq : y1 = y1' := Fin.castSucc_injective _ (hy1.symm.trans hy1')
        subst hy_eq
        exact Or.inr ⟨x1, z1, hx1, hz1, hadj.reachable.trans hreach⟩
  · rintro (rfl | ⟨a1, b1, ha1, hb1, ⟨w⟩⟩)
    · exact SimpleGraph.Reachable.refl _
    · have hw : ∀ {u v : Fin (L + 1) × Fin (n + 1)}, (openGraphGen n L gen s).Walk u v →
          (disjOpenGraph n L gen s).Reachable (u.1.castSucc, u.2) (v.1.castSucc, v.2) := by
        intro u v w0
        induction w0 with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons p q r hpq _ ih =>
          have hadj : (disjOpenGraph n L gen s).Adj (p.1.castSucc, p.2) (q.1.castSucc, q.2) :=
            ⟨p.1, q.1, rfl, rfl, hpq⟩
          exact hadj.reachable.trans ih
      have ha : a = (a1.castSucc, a.2) := Prod.ext ha1 rfl
      have hb : b = (b1.castSucc, b.2) := Prod.ext hb1 rfl
      rw [ha, hb]
      exact hw w

lemma openGraphGen_succ_eq_addBdGraph {n L : ℕ} (gen : Fin (L + 1) → Fin n) (s : Fin (L + 1) → Bool) :
    openGraphGen n (L + 1) gen s =
      addBdGraph (disjOpenGraph n L (fun k => gen k.castSucc) (fun k => s k.castSucc))
        (embed3 n L) (fun p q => sliceEdge3 n (gen (Fin.last L)) (s (Fin.last L)) p q = true) := by
  ext a b
  let G0 := disjOpenGraph n L (fun k => gen k.castSucc) (fun k => s k.castSucc)
  let i := gen (Fin.last L)
  let bL := s (Fin.last L)
  have hslice_iff : ∀ u v : Fin (L + 2) × Fin (n + 1),
      (∃ p q : Fin (3 * (n + 1)), embed3 n L p = u ∧ embed3 n L q = v ∧ sliceEdge3 n i bL p q = true) ↔
      (let straight := u.1.val = L ∧ v.1.val = L + 1 ∧ u.2 = v.2
       if bL then
         (straight ∧ u.2.val ≠ i.val ∧ u.2.val ≠ i.val + 1) ∨
         (u.1.val = L ∧ v.1.val = L ∧ u.2.val = i.val ∧ v.2.val = i.val + 1) ∨
         (u.1.val = L + 1 ∧ v.1.val = L + 1 ∧ u.2.val = i.val ∧ v.2.val = i.val + 1)
       else straight) := by
    intro u v
    constructor
    · rintro ⟨p, q, rfl, rfl, hs⟩
      simp only [sliceEdge3] at hs
      cases hbL : bL
      · rw [hbL] at hs
        simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hs ⊢
        have h1 : ¬ p.val < n + 1 := by omega
        have h2 : p.val < 2 * (n + 1) := by omega
        have h3 : ¬ q.val < n + 1 := by omega
        have h4 : ¬ q.val < 2 * (n + 1) := by omega
        simp only [embed3, h1, h2, h3, h4, ↓reduceDIte]
        exact ⟨trivial, trivial, Fin.ext (by dsimp only; omega)⟩
      · rw [hbL] at hs
        simp only [↓reduceIte, decide_eq_true_eq] at hs ⊢
        rcases hs with ⟨hp1, hp2, hq, hne1, hne2⟩ | ⟨hp, hq⟩ | ⟨hp, hq⟩
        · left
          have h1 : ¬ p.val < n + 1 := by omega
          have h2 : p.val < 2 * (n + 1) := by omega
          have h3 : ¬ q.val < n + 1 := by omega
          have h4 : ¬ q.val < 2 * (n + 1) := by omega
          simp only [embed3, h1, h2, h3, h4, ↓reduceDIte]
          exact ⟨⟨trivial, trivial, Fin.ext (by dsimp only; omega)⟩, hne1, hne2⟩
        · right; left
          have h1 : ¬ p.val < n + 1 := by omega
          have h2 : p.val < 2 * (n + 1) := by omega
          have h3 : ¬ q.val < n + 1 := by omega
          have h4 : q.val < 2 * (n + 1) := by omega
          simp only [embed3, h1, h2, h3, h4, ↓reduceDIte]
          exact ⟨trivial, trivial, by omega, by omega⟩
        · right; right
          have h1 : ¬ p.val < n + 1 := by omega
          have h2 : ¬ p.val < 2 * (n + 1) := by omega
          have h3 : ¬ q.val < n + 1 := by omega
          have h4 : ¬ q.val < 2 * (n + 1) := by omega
          simp only [embed3, h1, h2, h3, h4, ↓reduceDIte]
          exact ⟨trivial, trivial, by omega, by omega⟩
    · intro h
      cases hbL : bL
      · rw [hbL] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨hu1, hv1, h2⟩ := h
        refine ⟨⟨n + 1 + u.2.val, by omega⟩, ⟨2 * (n + 1) + u.2.val, by omega⟩, ?_, ?_, ?_⟩
        · have h1 : ¬ n + 1 + u.2.val < n + 1 := by omega
          have h2' : n + 1 + u.2.val < 2 * (n + 1) := by omega
          simp only [embed3, h1, h2', ↓reduceDIte]
          exact Prod.ext (Fin.ext hu1.symm) (Fin.ext (by dsimp only; omega))
        · have h1 : ¬ 2 * (n + 1) + u.2.val < n + 1 := by omega
          have h2' : ¬ 2 * (n + 1) + u.2.val < 2 * (n + 1) := by omega
          simp only [embed3, h1, h2', ↓reduceDIte]
          exact Prod.ext (Fin.ext hv1.symm) (by rw [← h2]; exact Fin.ext (by dsimp only; omega))
        · simp only [sliceEdge3, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
          omega
      · rw [hbL] at h
        simp only [↓reduceIte] at h
        rcases h with ⟨⟨hu1, hv1, h2⟩, hne1, hne2⟩ | ⟨hu1, hv1, hu2, hv2⟩ | ⟨hu1, hv1, hu2, hv2⟩
        · refine ⟨⟨n + 1 + u.2.val, by omega⟩, ⟨2 * (n + 1) + u.2.val, by omega⟩, ?_, ?_, ?_⟩
          · have h1 : ¬ n + 1 + u.2.val < n + 1 := by omega
            have h2' : n + 1 + u.2.val < 2 * (n + 1) := by omega
            simp only [embed3, h1, h2', ↓reduceDIte]
            exact Prod.ext (Fin.ext hu1.symm) (Fin.ext (by dsimp only; omega))
          · have h1 : ¬ 2 * (n + 1) + u.2.val < n + 1 := by omega
            have h2' : ¬ 2 * (n + 1) + u.2.val < 2 * (n + 1) := by omega
            simp only [embed3, h1, h2', ↓reduceDIte]
            exact Prod.ext (Fin.ext hv1.symm) (by rw [← h2]; exact Fin.ext (by dsimp only; omega))
          · simp only [sliceEdge3, ↓reduceIte, decide_eq_true_eq]
            left; omega
        · refine ⟨⟨n + 1 + i.val, by omega⟩, ⟨n + 1 + i.val + 1, by omega⟩, ?_, ?_, ?_⟩
          · have h1 : ¬ n + 1 + i.val < n + 1 := by omega
            have h2' : n + 1 + i.val < 2 * (n + 1) := by omega
            simp only [embed3, h1, h2', ↓reduceDIte]
            exact Prod.ext (Fin.ext hu1.symm) (Fin.ext (by dsimp only; omega))
          · have h1 : ¬ n + 1 + i.val + 1 < n + 1 := by omega
            have h2' : n + 1 + i.val + 1 < 2 * (n + 1) := by omega
            simp only [embed3, h1, h2', ↓reduceDIte]
            exact Prod.ext (Fin.ext hv1.symm) (Fin.ext (by dsimp only; omega))
          · simp only [sliceEdge3, ↓reduceIte, decide_eq_true_eq]
            right; left; exact ⟨trivial, trivial⟩
        · refine ⟨⟨2 * (n + 1) + i.val, by omega⟩, ⟨2 * (n + 1) + i.val + 1, by omega⟩, ?_, ?_, ?_⟩
          · have h1 : ¬ 2 * (n + 1) + i.val < n + 1 := by omega
            have h2' : ¬ 2 * (n + 1) + i.val < 2 * (n + 1) := by omega
            simp only [embed3, h1, h2', ↓reduceDIte]
            exact Prod.ext (Fin.ext hu1.symm) (Fin.ext (by dsimp only; omega))
          · have h1 : ¬ 2 * (n + 1) + i.val + 1 < n + 1 := by omega
            have h2' : ¬ 2 * (n + 1) + i.val + 1 < 2 * (n + 1) := by omega
            simp only [embed3, h1, h2', ↓reduceDIte]
            exact Prod.ext (Fin.ext hv1.symm) (Fin.ext (by dsimp only; omega))
          · simp only [sliceEdge3, ↓reduceIte, decide_eq_true_eq]
            right; right; exact ⟨trivial, trivial⟩
  have harc_split : ∀ u v : Fin (L + 2) × Fin (n + 1),
      openArcGen n (L + 1) gen s u v ↔
      (∃ (u1 v1 : Fin (L + 1)), u.1 = u1.castSucc ∧ v.1 = v1.castSucc ∧
        openArcGen n L (fun k => gen k.castSucc) (fun k => s k.castSucc) (u1, u.2) (v1, v.2)) ∨
      (∃ p q : Fin (3 * (n + 1)), embed3 n L p = u ∧ embed3 n L q = v ∧ sliceEdge3 n i bL p q = true) := by
    intro u v
    rw [hslice_iff u v]
    constructor
    · rintro ⟨k, hk⟩
      revert hk
      refine Fin.lastCases ?_ ?_ k
      · intro hk'
        right
        simpa [i, bL] using hk'
      · intro k' hk'
        left
        have hklt : k'.castSucc.val < L := k'.isLt
        have hu_lt : u.1.val < L + 1 := by
          dsimp only at hk'
          cases hsk : s k'.castSucc <;> simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hk'
          · omega
          · rcases hk' with ⟨⟨_, _, _⟩, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
        have hv_lt : v.1.val < L + 1 := by
          dsimp only at hk'
          cases hsk : s k'.castSucc <;> simp only [hsk, Bool.false_eq_true, ↓reduceIte] at hk'
          · omega
          · rcases hk' with ⟨⟨_, _, _⟩, _, _⟩ | ⟨_, _, _, _⟩ | ⟨_, _, _, _⟩ <;> omega
        exact ⟨⟨u.1.val, hu_lt⟩, ⟨v.1.val, hv_lt⟩, rfl, rfl, ⟨k', hk'⟩⟩
    · rintro (⟨u1, v1, hu1, hv1, ⟨k', hk'⟩⟩ | hlast)
      · refine ⟨k'.castSucc, ?_⟩
        simpa [hu1, hv1] using hk'
      · exact ⟨Fin.last L, by simpa [i, bL] using hlast⟩
  simp only [openGraphGen, addBdGraph, disjOpenGraph]
  constructor
  · rintro ⟨hne, h1 | h2⟩
    · rcases (harc_split a b).mp h1 with ⟨a1, b1, ha1, hb1, ho⟩ | ⟨p, q, hp, hq, hs⟩
      · refine ⟨hne, Or.inl ⟨a1, b1, ha1, hb1, ?_, Or.inl ho⟩⟩
        intro heq
        apply hne
        have h1' := congrArg Prod.fst heq
        have h2' := congrArg Prod.snd heq
        exact Prod.ext (ha1.trans ((congrArg Fin.castSucc h1').trans hb1.symm)) h2'
      · exact ⟨hne, Or.inr ⟨p, q, Or.inl ⟨hp, hq⟩, hs⟩⟩
    · rcases (harc_split b a).mp h2 with ⟨b1, a1, hb1, ha1, ho⟩ | ⟨p, q, hp, hq, hs⟩
      · refine ⟨hne, Or.inl ⟨a1, b1, ha1, hb1, ?_, Or.inr ho⟩⟩
        intro heq
        apply hne
        have h1' := congrArg Prod.fst heq
        have h2' := congrArg Prod.snd heq
        exact Prod.ext (ha1.trans ((congrArg Fin.castSucc h1').trans hb1.symm)) h2'
      · exact ⟨hne, Or.inr ⟨p, q, Or.inr ⟨hp, hq⟩, hs⟩⟩
  · rintro ⟨hne, ⟨a1, b1, ha1, hb1, _, ho | ho⟩ | ⟨p, q, ⟨hp, hq⟩ | ⟨hp, hq⟩, hs⟩⟩
    · exact ⟨hne, Or.inl ((harc_split a b).mpr (Or.inl ⟨a1, b1, ha1, hb1, ho⟩))⟩
    · exact ⟨hne, Or.inr ((harc_split b a).mpr (Or.inl ⟨b1, a1, hb1, ha1, ho⟩))⟩
    · exact ⟨hne, Or.inl ((harc_split a b).mpr (Or.inr ⟨p, q, hp, hq, hs⟩))⟩
    · exact ⟨hne, Or.inr ((harc_split b a).mpr (Or.inr ⟨p, q, hp, hq, hs⟩))⟩

lemma openGraphGen_snoc {n L : ℕ} (gen : Fin (L + 1) → Fin n) (s : Fin (L + 1) → Bool)
    (P Pnew : Fin (2 * (n + 1)) → Fin (2 * (n + 1)) → Bool)
    (E : Fin (3 * (n + 1)) → Fin (3 * (n + 1)) → Bool)
    (hP : ∀ p q, (openGraphGen n L (fun k => gen k.castSucc) (fun k => s k.castSucc)).Reachable
        (embedBd n L p) (embedBd n L q) ↔ P p q = true)
    (hE : ∀ p q, Relation.EqvGen (fun x y =>
        glueStepRel n P (gen (Fin.last L)) (s (Fin.last L)) x y = true) p q ↔ E p q = true)
    (hEeqv : isEqvBool E = true)
    (hPnew : ∀ p q : Fin (2 * (n + 1)), E (bdTo3 n p) (bdTo3 n q) = Pnew p q) :
    (∀ p q, (openGraphGen n (L + 1) gen s).Reachable
        (embedBd n (L + 1) p) (embedBd n (L + 1) q) ↔ Pnew p q = true) ∧
    Nat.card (intComps n (L + 1) gen s) =
      Nat.card (intComps n L (fun k => gen k.castSucc) (fun k => s k.castSucc)) +
        countIntClasses3 n E := by
  let gen' := fun k : Fin L => gen k.castSucc
  let s' := fun k : Fin L => s k.castSucc
  let G0 := disjOpenGraph n L gen' s'
  have hG1 : openGraphGen n (L + 1) gen s = addBdGraph G0 (embed3 n L)
      (fun p q => sliceEdge3 n (gen (Fin.last L)) (s (Fin.last L)) p q = true) :=
    openGraphGen_succ_eq_addBdGraph gen s
  have hG0_bd : ∀ p q : Fin (3 * (n + 1)),
      G0.Reachable (embed3 n L p) (embed3 n L q) ↔ (p = q ∨ liftP3 n P p q = true) := by
    intro p q
    rw [disjOpenGraph_reachable_iff]
    by_cases hp : p.val < 2 * (n + 1) <;> by_cases hq : q.val < 2 * (n + 1)
    · have hep : embed3 n L p = ((embedBd n L ⟨p.val, hp⟩).1.castSucc, (embedBd n L ⟨p.val, hp⟩).2) := by
        by_cases h1 : p.val < n + 1
        · simp [embed3, embedBd, h1]
        · simp [embed3, embedBd, h1, hp]
      have heq : embed3 n L q = ((embedBd n L ⟨q.val, hq⟩).1.castSucc, (embedBd n L ⟨q.val, hq⟩).2) := by
        by_cases h1 : q.val < n + 1
        · simp [embed3, embedBd, h1]
        · simp [embed3, embedBd, h1, hq]
      simp only [liftP3, hp, hq, ↓reduceDIte, ← hP]
      constructor
      · rintro (he | ⟨a1, b1, ha1, hb1, hreach⟩)
        · right
          have hpq : embedBd n L ⟨p.val, hp⟩ = embedBd n L ⟨q.val, hq⟩ := by
            rw [hep, heq] at he
            have h1' := congrArg Prod.fst he
            have h2' := congrArg Prod.snd he
            exact Prod.ext (Fin.castSucc_injective _ h1') h2'
          rw [hpq]
        · right
          rw [hep] at ha1; rw [heq] at hb1
          have ha_eq : a1 = (embedBd n L ⟨p.val, hp⟩).1 := (Fin.castSucc_injective _ ha1).symm
          have hb_eq : b1 = (embedBd n L ⟨q.val, hq⟩).1 := (Fin.castSucc_injective _ hb1).symm
          subst ha_eq; subst hb_eq
          have hp2 : (embed3 n L p).2 = (embedBd n L ⟨p.val, hp⟩).2 := by rw [hep]
          have hq2 : (embed3 n L q).2 = (embedBd n L ⟨q.val, hq⟩).2 := by rw [heq]
          rw [hp2, hq2] at hreach
          exact hreach
      · rintro (rfl | hreach)
        · exact Or.inl rfl
        · refine Or.inr ⟨(embedBd n L ⟨p.val, hp⟩).1, (embedBd n L ⟨q.val, hq⟩).1,
            by rw [hep], by rw [heq], ?_⟩
          have hp2 : (embed3 n L p).2 = (embedBd n L ⟨p.val, hp⟩).2 := by rw [hep]
          have hq2 : (embed3 n L q).2 = (embedBd n L ⟨q.val, hq⟩).2 := by rw [heq]
          rw [hp2, hq2]
          exact hreach
    · simp only [liftP3, hp, hq, ↓reduceDIte, Bool.false_eq_true, or_false]
      have hne : p ≠ q := fun h => hq (h ▸ hp)
      have hene : embed3 n L p ≠ embed3 n L q := by
        intro h
        have h1 : (embed3 n L p).1.val = (embed3 n L q).1.val := congrArg (fun z => z.1.val) h
        have hq1 : ¬ q.val < n + 1 := by omega
        by_cases hp1 : p.val < n + 1 <;> simp [embed3, hp1, hp, hq1, hq] at h1
      have hq_last : (embed3 n L q).1.val = L + 1 := by
        have hq1 : ¬ q.val < n + 1 := by omega
        simp [embed3, hq1, hq]
      constructor
      · rintro (he | ⟨_, b1, _, hb1, _⟩)
        · exact absurd he hene
        · exfalso; have := congrArg Fin.val hb1; simp [hq_last] at this; omega
      · intro h; exact absurd h hne
    · simp only [liftP3, hp, ↓reduceDIte, Bool.false_eq_true, or_false]
      have hne : p ≠ q := fun h => hp (h ▸ hq)
      have hene : embed3 n L p ≠ embed3 n L q := by
        intro h
        have h1 : (embed3 n L p).1.val = (embed3 n L q).1.val := congrArg (fun z => z.1.val) h
        have hp1 : ¬ p.val < n + 1 := by omega
        by_cases hq1 : q.val < n + 1 <;> simp [embed3, hp1, hp, hq1, hq] at h1
      have hp_last : (embed3 n L p).1.val = L + 1 := by
        have hp1 : ¬ p.val < n + 1 := by omega
        simp [embed3, hp1, hp]
      constructor
      · rintro (he | ⟨a1, _, ha1, _, _⟩)
        · exact absurd he hene
        · exfalso; have := congrArg Fin.val ha1; simp [hp_last] at this; omega
      · intro h; exact absurd h hne
    · simp only [liftP3, hp, ↓reduceDIte, Bool.false_eq_true, or_false]
      have hp1 : ¬ p.val < n + 1 := by omega
      have hq1 : ¬ q.val < n + 1 := by omega
      have hp_last : (embed3 n L p).1.val = L + 1 := by simp [embed3, hp1, hp]
      constructor
      · rintro (he | ⟨a1, _, ha1, _, _⟩)
        · have h2 := congrArg (fun z => z.2.val) he
          simp only [embed3, hp1, hp, hq1, hq, ↓reduceDIte] at h2
          exact Fin.ext (by omega)
        · exfalso; have := congrArg Fin.val ha1; simp [hp_last] at this; omega
      · rintro rfl; exact Or.inl rfl
  let R' := Relation.EqvGen (fun x y : Fin (3 * (n + 1)) =>
    G0.Reachable (embed3 n L x) (embed3 n L y) ∨
      sliceEdge3 n (gen (Fin.last L)) (s (Fin.last L)) x y = true)
  have hR'_eq_E : ∀ p q : Fin (3 * (n + 1)), R' p q ↔ E p q = true := by
    intro p q
    rw [← hE p q]
    have h1 : ∀ a b, (G0.Reachable (embed3 n L a) (embed3 n L b) ∨
        sliceEdge3 n (gen (Fin.last L)) (s (Fin.last L)) a b = true) →
        Relation.EqvGen (fun x y => glueStepRel n P (gen (Fin.last L)) (s (Fin.last L)) x y = true) a b := by
      intro a b hab
      rcases hab with hG | hs
      · rcases (hG0_bd a b).mp hG with rfl | hP'
        · exact Relation.EqvGen.refl _
        · exact Relation.EqvGen.rel a b (by simp [glueStepRel, hP'])
      · exact Relation.EqvGen.rel a b (by simp [glueStepRel, hs])
    have h2 : ∀ a b, glueStepRel n P (gen (Fin.last L)) (s (Fin.last L)) a b = true → R' a b := by
      intro a b hab
      simp only [glueStepRel, Bool.or_eq_true] at hab
      rcases hab with hP' | hs
      · exact Relation.EqvGen.rel a b (Or.inl ((hG0_bd a b).mpr (Or.inr hP')))
      · exact Relation.EqvGen.rel a b (Or.inr hs)
    constructor
    · intro hr
      induction hr with
      | rel x y hxy => exact h1 x y hxy
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
    · intro hr
      induction hr with
      | rel x y hxy => exact h2 x y hxy
      | refl _ => exact Relation.EqvGen.refl _
      | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
      | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  constructor
  · -- Part 1: new boundary partition
    intro p q
    rw [hG1, ← embed3_bdTo3 n L p, ← embed3_bdTo3 n L q, addBdGraph_reachable_bd_iff]
    change R' (bdTo3 n p) (bdTo3 n q) ↔ Pnew p q = true
    rw [hR'_eq_E, hPnew]
  · -- Part 2: new interior component count
    have hcard_eq : ∀ {G1 G2 : SimpleGraph (Fin (L + 2) × Fin (n + 1))}, G1 = G2 →
        Nat.card { c : G1.ConnectedComponent // ∀ p : Fin (2 * (n + 1)), c ≠ G1.connectedComponentMk (embedBd n (L + 1) p) } =
        Nat.card { c : G2.ConnectedComponent // ∀ p : Fin (2 * (n + 1)), c ≠ G2.connectedComponentMk (embedBd n (L + 1) p) } := by
      rintro G1 G2 rfl; rfl
    change Nat.card { c : (openGraphGen n (L + 1) gen s).ConnectedComponent //
        ∀ p : Fin (2 * (n + 1)), c ≠ (openGraphGen n (L + 1) gen s).connectedComponentMk (embedBd n (L + 1) p) } = _
    rw [hcard_eq hG1]
    let Eslice : Fin (3 * (n + 1)) → Fin (3 * (n + 1)) → Prop :=
      fun p q => sliceEdge3 n (gen (Fin.last L)) (s (Fin.last L)) p q = true
    let Gbd := addBdGraph G0 (embed3 n L) Eslice
    let heqv_full := addBdGraph_comp_equiv G0 (embed3 n L) Eslice
    let IntG0 := { c : G0.ConnectedComponent // ∀ p : Fin (3 * (n + 1)), c ≠ G0.connectedComponentMk (embed3 n L p) }
    let IntQ := { q : Quot R' // ∀ p : Fin (2 * (n + 1)), q ≠ Quot.mk R' (bdTo3 n p) }
    have hbd_img : ∀ p : Fin (2 * (n + 1)),
        heqv_full (Sum.inr (Quot.mk R' (bdTo3 n p))) = Gbd.connectedComponentMk (embedBd n (L + 1) p) := by
      intro p
      rw [← embed3_bdTo3 n L p]
      exact addBdGraph_comp_equiv_inr G0 (embed3 n L) Eslice (bdTo3 n p)
    have hsub_eqv : IntG0 ⊕ IntQ ≃
        { c : Gbd.ConnectedComponent // ∀ p : Fin (2 * (n + 1)), c ≠ Gbd.connectedComponentMk (embedBd n (L + 1) p) } := by
      refine Equiv.ofBijective (fun x =>
        match x with
        | Sum.inl ⟨c, hc⟩ => ⟨heqv_full (Sum.inl ⟨c, hc⟩), by
            intro p heq
            rw [← hbd_img p] at heq
            exact Sum.inl_ne_inr (heqv_full.injective heq)⟩
        | Sum.inr ⟨q, hq⟩ => ⟨heqv_full (Sum.inr q), by
            intro p heq
            rw [← hbd_img p] at heq
            exact hq p (Sum.inr.inj (heqv_full.injective heq))⟩) ⟨?_, ?_⟩
      · intro x1 x2 hx
        rcases x1 with ⟨c1, hc1⟩ | ⟨q1, hq1⟩ <;> rcases x2 with ⟨c2, hc2⟩ | ⟨q2, hq2⟩
        · have hval := heqv_full.injective (congrArg Subtype.val hx)
          exact congrArg Sum.inl (Sum.inl.inj hval)
        · have hval := heqv_full.injective (congrArg Subtype.val hx)
          exact absurd hval Sum.inl_ne_inr
        · have hval := heqv_full.injective (congrArg Subtype.val hx)
          exact absurd hval.symm Sum.inl_ne_inr
        · have hval := heqv_full.injective (congrArg Subtype.val hx)
          exact congrArg Sum.inr (Subtype.ext (Sum.inr.inj hval))
      · rintro ⟨c, hc⟩
        cases hx : heqv_full.symm c with
        | inl y =>
          refine ⟨Sum.inl y, Subtype.ext ?_⟩
          have hy : heqv_full (Sum.inl y) = c := by rw [← hx, Equiv.apply_symm_apply]
          exact hy
        | inr q =>
          have hq : ∀ p : Fin (2 * (n + 1)), q ≠ Quot.mk R' (bdTo3 n p) := by
            intro p hp
            apply hc p
            have hy : heqv_full (Sum.inr q) = c := by rw [← hx, Equiv.apply_symm_apply]
            rw [← hy, hp, hbd_img p]
          refine ⟨Sum.inr ⟨q, hq⟩, Subtype.ext ?_⟩
          have hy : heqv_full (Sum.inr q) = c := by rw [← hx, Equiv.apply_symm_apply]
          exact hy
    rw [← Nat.card_congr hsub_eqv, Nat.card_sum]
    congr 1
    · -- IntG0 ≃ intComps n L gen' s'
      let liftComp : intComps n L gen' s' → IntG0 := fun ⟨c, hc⟩ =>
        ⟨Quot.lift (fun v : Fin (L + 1) × Fin (n + 1) => G0.connectedComponentMk (v.1.castSucc, v.2))
          (fun u v huv => SimpleGraph.ConnectedComponent.eq.mpr
            ((disjOpenGraph_reachable_iff _ _).mpr (Or.inr ⟨u.1, v.1, rfl, rfl, huv⟩))) c,
         by
          induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
          intro p heq
          have hr := SimpleGraph.ConnectedComponent.eq.mp heq
          rcases (disjOpenGraph_reachable_iff _ _).mp hr with h1 | ⟨a1, b1, ha1, hb1, hreach⟩
          · have hlt : (embed3 n L p).1.val < L + 1 := by
              have := congrArg (fun z => z.1.val) h1; simp at this; omega
            have hp : p.val < 2 * (n + 1) := by
              by_contra hge
              have hnot1 : ¬ p.val < n + 1 := by omega
              simp [embed3, hnot1, hge] at hlt
            have hep : embed3 n L p = ((embedBd n L ⟨p.val, hp⟩).1.castSucc, (embedBd n L ⟨p.val, hp⟩).2) := by
              by_cases h1' : p.val < n + 1 <;> simp [embed3, embedBd, h1', hp]
            rw [hep] at h1
            have h1a := congrArg Prod.fst h1
            have h1b := congrArg Prod.snd h1
            have hv_eq : v = embedBd n L ⟨p.val, hp⟩ :=
              Prod.ext (Fin.castSucc_injective _ h1a) h1b
            exact hc ⟨p.val, hp⟩ (by rw [hv_eq])
          · have hlt : (embed3 n L p).1.val < L + 1 := by
              have := congrArg Fin.val hb1; simp at this; omega
            have hp : p.val < 2 * (n + 1) := by
              by_contra hge
              have hnot1 : ¬ p.val < n + 1 := by omega
              simp [embed3, hnot1, hge] at hlt
            have hep : embed3 n L p = ((embedBd n L ⟨p.val, hp⟩).1.castSucc, (embedBd n L ⟨p.val, hp⟩).2) := by
              by_cases h1' : p.val < n + 1 <;> simp [embed3, embedBd, h1', hp]
            rw [hep] at hb1
            have ha_eq : a1 = v.1 := (Fin.castSucc_injective _ ha1).symm
            have hb_eq : b1 = (embedBd n L ⟨p.val, hp⟩).1 := (Fin.castSucc_injective _ hb1).symm
            subst ha_eq; subst hb_eq
            have hp2 : (embed3 n L p).2 = (embedBd n L ⟨p.val, hp⟩).2 := by rw [hep]
            rw [hp2] at hreach
            exact hc ⟨p.val, hp⟩ (SimpleGraph.ConnectedComponent.eq.mpr hreach)⟩
      have hbij : Function.Bijective liftComp := by
        constructor
        · rintro ⟨c1, hc1⟩ ⟨c2, hc2⟩ h
          induction c1 using SimpleGraph.ConnectedComponent.ind with | _ v1 =>
          induction c2 using SimpleGraph.ConnectedComponent.ind with | _ v2 =>
          have hr := SimpleGraph.ConnectedComponent.eq.mp (congrArg Subtype.val h)
          rcases (disjOpenGraph_reachable_iff _ _).mp hr with h1 | ⟨a1, b1, ha1, hb1, hreach⟩
          · have h1a := congrArg Prod.fst h1
            have h1b := congrArg Prod.snd h1
            have hv : v1 = v2 := Prod.ext (Fin.castSucc_injective _ h1a) h1b
            apply Subtype.ext; dsimp only; rw [hv]
          · have ha_eq : a1 = v1.1 := (Fin.castSucc_injective _ ha1).symm
            have hb_eq : b1 = v2.1 := (Fin.castSucc_injective _ hb1).symm
            subst ha_eq; subst hb_eq
            exact Subtype.ext (SimpleGraph.ConnectedComponent.eq.mpr hreach)
        · rintro ⟨c, hc⟩
          induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
          have hv_lt : v.1.val < L + 1 := by
            by_contra hge
            have hvL1 : v.1.val = L + 1 := by omega
            let p : Fin (3 * (n + 1)) := ⟨2 * (n + 1) + v.2.val, by omega⟩
            have hep : embed3 n L p = v := by
              have h1 : ¬ p.val < n + 1 := by simp [p]; omega
              have h2 : ¬ p.val < 2 * (n + 1) := by simp [p]
              simp only [embed3, h1, h2, ↓reduceDIte]
              exact Prod.ext (Fin.ext hvL1.symm) (Fin.ext (by simp [p]))
            exact hc p (by rw [hep])
          let v0 : Fin (L + 1) × Fin (n + 1) := (⟨v.1.val, hv_lt⟩, v.2)
          have hv0_int : ∀ p : Fin (2 * (n + 1)),
              (openGraphGen n L gen' s').connectedComponentMk v0 ≠
                (openGraphGen n L gen' s').connectedComponentMk (embedBd n L p) := by
            intro p heq
            have hreach := SimpleGraph.ConnectedComponent.eq.mp heq
            let p3 : Fin (3 * (n + 1)) := ⟨p.val, by omega⟩
            have hep : embed3 n L p3 = ((embedBd n L p).1.castSucc, (embedBd n L p).2) := by
              by_cases h1 : p.val < n + 1 <;> simp [embed3, embedBd, p3, h1, p.isLt]
            apply hc p3
            rw [hep]
            refine SimpleGraph.ConnectedComponent.eq.mpr ?_
            rw [disjOpenGraph_reachable_iff]
            exact Or.inr ⟨v0.1, (embedBd n L p).1, rfl, rfl, hreach⟩
          refine ⟨⟨(openGraphGen n L gen' s').connectedComponentMk v0, hv0_int⟩, Subtype.ext ?_⟩
          have hv_eq : (v0.1.castSucc, v0.2) = v := Prod.ext (Fin.ext rfl) rfl
          change G0.connectedComponentMk (v0.1.castSucc, v0.2) = G0.connectedComponentMk v
          rw [hv_eq]
      exact (Nat.card_congr (Equiv.ofBijective liftComp hbij)).symm
    · -- Nat.card IntQ = countIntClasses3 n E
      simp only [isEqvBool, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        Bool.or_eq_true, Bool.not_eq_true'] at hEeqv
      obtain ⟨⟨hrefl, hsymm⟩, htrans⟩ := hEeqv
      have hsymm' : ∀ x y, E x y = true → E y x = true := fun x y h => by
        rcases hsymm x y with h1 | h1
        · rw [h] at h1; simp at h1
        · exact h1
      have htrans' : ∀ x y z, E x y = true → E y z = true → E x z = true := fun x y z h1 h2 => by
        rcases htrans x y z with h | h
        · rw [h1, h2] at h; simp at h
        · exact h
      have hquot_eq : ∀ a b : Fin (3 * (n + 1)), Quot.mk R' a = Quot.mk R' b ↔ E a b = true := by
        intro a b
        constructor
        · intro h
          have he := Quot.eq.mp h
          clear h
          induction he with
          | rel x y hxy => exact (hR'_eq_E x y).mp hxy
          | refl x => exact hrefl x
          | symm x y _ ih => exact hsymm' x y ih
          | trans x y z _ _ ih1 ih2 => exact htrans' x y z ih1 ih2
        · intro h
          exact Quot.sound ((hR'_eq_E a b).mpr h)
      have hmid_iff : ∀ y : Fin (3 * (n + 1)),
          (n + 1 ≤ y.val ∧ y.val < 2 * (n + 1)) ↔ ∀ p : Fin (2 * (n + 1)), y ≠ bdTo3 n p := by
        intro y
        constructor
        · intro ⟨h1, h2⟩ p hp
          by_cases h : p.val < n + 1
          · have := congrArg Fin.val hp; simp [bdTo3, h] at this; omega
          · have := congrArg Fin.val hp; simp [bdTo3, h] at this; omega
        · intro h
          by_contra hnot
          by_cases h1 : y.val < n + 1
          · exact h ⟨y.val, by omega⟩ (Fin.ext (by simp [bdTo3, h1]))
          · have h2 : 2 * (n + 1) ≤ y.val := by omega
            have h3 : ¬ (y.val - (n + 1)) < n + 1 := by omega
            exact h ⟨y.val - (n + 1), by omega⟩ (Fin.ext (by simp [bdTo3, h3]; omega))
      have hint_spec : ∀ x : Fin (3 * (n + 1)),
          isIntMinRep3 n E x = true ↔
            (∀ y : Fin (3 * (n + 1)), E x y = true → x.val ≤ y.val) ∧
            (∀ p : Fin (2 * (n + 1)), Quot.mk R' x ≠ Quot.mk R' (bdTo3 n p)) := by
        intro x
        simp only [isIntMinRep3, isMinRep, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
          true_implies, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨fun y hy => ?_, fun p hp => ?_⟩
          · rcases h1 y with h | h
            · rw [hy] at h; simp at h
            · exact h
          · have hEx := (hquot_eq x (bdTo3 n p)).mp hp
            rcases h2 (bdTo3 n p) with h | h
            · rw [hEx] at h; simp at h
            · exact ((hmid_iff (bdTo3 n p)).mp h) p rfl
        · rintro ⟨h1, h2⟩
          refine ⟨fun y => ?_, fun y => ?_⟩
          · by_cases hy : E x y = true
            · exact Or.inr (h1 y hy)
            · exact Or.inl (Bool.eq_false_iff.mpr hy)
          · by_cases hy : E x y = true
            · right
              rw [hmid_iff]
              intro p hp
              exact h2 p ((hquot_eq x (bdTo3 n p)).mpr (hp ▸ hy))
            · exact Or.inl (Bool.eq_false_iff.mpr hy)
      let Reps := { x : Fin (3 * (n + 1)) // isIntMinRep3 n E x = true }
      have hbij : Function.Bijective (fun r : Reps => (⟨Quot.mk R' r.1, ((hint_spec r.1).mp r.2).2⟩ : IntQ)) := by
        constructor
        · intro r1 r2 h
          have he := (hquot_eq r1.1 r2.1).mp (congrArg Subtype.val h)
          have hle1 := ((hint_spec r1.1).mp r1.2).1 r2.1 he
          have hle2 := ((hint_spec r2.1).mp r2.2).1 r1.1 (hsymm' _ _ he)
          exact Subtype.ext (Fin.ext (le_antisymm hle1 hle2))
        · rintro ⟨q, hq⟩
          induction q using Quot.ind with | _ a =>
          let cls := Finset.univ.filter (fun y : Fin (3 * (n + 1)) => E a y = true)
          have hne : cls.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl a⟩⟩
          let xmin := cls.min' hne
          have hxmin_mem : E a xmin = true := (Finset.mem_filter.mp (Finset.min'_mem cls hne)).2
          have hq_eq : Quot.mk R' xmin = Quot.mk R' a := (hquot_eq xmin a).mpr (hsymm' a xmin hxmin_mem)
          have hxmin_rep : isIntMinRep3 n E xmin = true := by
            rw [hint_spec]
            refine ⟨fun y hy => Finset.min'_le cls y (Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrans' a xmin y hxmin_mem hy⟩),
              fun p hp => hq p (hq_eq.symm.trans hp)⟩
          exact ⟨⟨xmin, hxmin_rep⟩, Subtype.ext hq_eq⟩
      rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_eq_fintype_card, Fintype.card_subtype]
      have hnd : ((List.finRange (3 * (n + 1))).filter (isIntMinRep3 n E)).Nodup :=
        (List.nodup_finRange _).filter _
      rw [countIntClasses3, ← List.toFinset_card_of_nodup hnd]
      congr 1; ext x; simp

-- Base case L = 0 for openGraphGen
def idRel (n : ℕ) (p q : Fin (2 * (n + 1))) : Bool :=
  decide (p.val % (n + 1) = q.val % (n + 1))

lemma openGraphGen_zero (n : ℕ) (gen : Fin 0 → Fin n) (s : Fin 0 → Bool) :
    (∀ p q, (openGraphGen n 0 gen s).Reachable (embedBd n 0 p) (embedBd n 0 q) ↔ idRel n p q = true) ∧
    Nat.card (intComps n 0 gen s) = 0 := by
  have hno_adj : ∀ u v, ¬ (openGraphGen n 0 gen s).Adj u v := by
    intro u v h
    rcases h.2 with ⟨k, _⟩ | ⟨k, _⟩ <;> exact Fin.elim0 k
  have hreach_eq : ∀ u v, (openGraphGen n 0 gen s).Reachable u v ↔ u = v := by
    intro u v
    constructor
    · rintro ⟨w⟩
      cases w with
      | nil => rfl
      | cons hadj _ => exact absurd hadj (hno_adj _ _)
    · rintro rfl; exact SimpleGraph.Reachable.refl _
  constructor
  · intro p q
    rw [hreach_eq]
    simp only [idRel, decide_eq_true_eq]
    by_cases hp : p.val < n + 1 <;> by_cases hq : q.val < n + 1 <;>
      simp only [embedBd, hp, hq, ↓reduceDIte, Prod.mk.injEq, true_and, Fin.ext_iff]
    · rw [Nat.mod_eq_of_lt hp, Nat.mod_eq_of_lt hq]
    · have : q.val % (n + 1) = q.val - (n + 1) := by
        have h1 : q.val = (q.val - (n + 1)) + (n + 1) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [Nat.mod_eq_of_lt hp, this]
    · have : p.val % (n + 1) = p.val - (n + 1) := by
        have h1 : p.val = (p.val - (n + 1)) + (n + 1) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [this, Nat.mod_eq_of_lt hq]
    · have hp' : p.val % (n + 1) = p.val - (n + 1) := by
        have h1 : p.val = (p.val - (n + 1)) + (n + 1) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hq' : q.val % (n + 1) = q.val - (n + 1) := by
        have h1 : q.val = (q.val - (n + 1)) + (n + 1) := by omega
        conv_lhs => rw [h1]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hp', hq']
  · have hemp : IsEmpty (intComps n 0 gen s) := ⟨fun ⟨c, hc⟩ => by
      induction c using SimpleGraph.ConnectedComponent.ind with | _ v =>
      let p : Fin (2 * (n + 1)) := ⟨v.2.val, by omega⟩
      have hep : embedBd n 0 p = v := by
        simp only [embedBd, p, v.2.isLt, ↓reduceDIte]
        exact Prod.ext (Fin.ext (by omega)) rfl
      exact hc p (by rw [hep])⟩
    have := hemp
    simp

-- ============================================================================
-- SECTION 3: 2-strand case (n = 1) via TL2
-- ============================================================================

inductive TL2 : Type
  | id
  | e1
  deriving DecidableEq

def tl2Rel : TL2 → Fin 4 → Fin 4 → Bool
  | .id, p, q => idRel 1 p q
  | .e1, p, q => decide ((p.val < 2 ∧ q.val < 2) ∨ (2 ≤ p.val ∧ 2 ≤ q.val))

def tl2Step (m : TL2) (b : Bool) : TL2 :=
  if b then .e1 else m

def tl2Loops (m : TL2) (b : Bool) : ℕ :=
  match m, b with
  | .e1, true => 1
  | _, _ => 0

@[simp] lemma tl2Loops_false (m : TL2) : tl2Loops m false = 0 := by
  cases m <;> rfl

def tl2Close (m : TL2) : ℕ :=
  match m with
  | .id => 2
  | .e1 => 1

def tl2CloseEqv (m : TL2) : Fin 4 → Fin 4 → Bool :=
  eqvClose (fun p q => tl2Rel m p q || closeEdge 1 p q)

def tl2GlueEqv (m : TL2) (b : Bool) : Fin 6 → Fin 6 → Bool :=
  eqvClose (glueStepRel 1 (tl2Rel m) 0 b)

lemma tl2_close_facts (m : TL2) :
    relSubBool (fun p q => tl2Rel m p q || closeEdge 1 p q) (tl2CloseEqv m) = true ∧
    isEqvBool (tl2CloseEqv m) = true ∧
    relSubBool (tl2CloseEqv m) (eqvClose (fun p q => tl2Rel m p q || closeEdge 1 p q)) = true ∧
    countClasses (tl2CloseEqv m) = tl2Close m := by
  cases m <;> decide

lemma tl2_glue_facts (m : TL2) (b : Bool) :
    relSubBool (glueStepRel 1 (tl2Rel m) 0 b) (tl2GlueEqv m b) = true ∧
    isEqvBool (tl2GlueEqv m b) = true ∧
    relSubBool (tl2GlueEqv m b) (eqvClose (glueStepRel 1 (tl2Rel m) 0 b)) = true ∧
    (∀ p q : Fin 4, tl2GlueEqv m b (bdTo3 1 p) (bdTo3 1 q) = tl2Rel (tl2Step m b) p q) ∧
    countIntClasses3 1 (tl2GlueEqv m b) = tl2Loops m b := by
  cases m <;> cases b <;> decide

def evalTL2State : ∀ {L : ℕ}, (Fin L → Bool) → TL2 × ℕ
  | 0, _ => (.id, 0)
  | L + 1, s =>
    let prev := evalTL2State (fun k : Fin L => s k.castSucc)
    (tl2Step prev.1 (s (Fin.last L)), prev.2 + tl2Loops prev.1 (s (Fin.last L)))

lemma openGraphGen_one_eval : ∀ (L : ℕ) (gen : Fin L → Fin 1) (s : Fin L → Bool),
    (∀ p q, (openGraphGen 1 L gen s).Reachable (embedBd 1 L p) (embedBd 1 L q) ↔
      tl2Rel (evalTL2State s).1 p q = true) ∧
    Nat.card (intComps 1 L gen s) = (evalTL2State s).2
  | 0, gen, s => openGraphGen_zero 1 gen s
  | L + 1, gen, s => by
    have ih := openGraphGen_one_eval L (fun k => gen k.castSucc) (fun k => s k.castSucc)
    set m := (evalTL2State (fun k : Fin L => s k.castSucc)).1
    set b := s (Fin.last L)
    have hgen_last : gen (Fin.last L) = 0 := Subsingleton.elim _ _
    obtain ⟨h1, h2, h3, h4, h5⟩ := tl2_glue_facts m b
    have hE := eqvGen_iff_bool h1 h2 h3
    have hsnoc := openGraphGen_snoc gen s (tl2Rel m) (tl2Rel (tl2Step m b)) (tl2GlueEqv m b)
      ih.1 (by rw [hgen_last]; exact hE) h2 h4
    rw [ih.2, h5] at hsnoc
    exact hsnoc

lemma card_stateGraph_one (w : Word 1) (s : Fin w.length → Bool) :
    Nat.card (stateGraph w s).ConnectedComponent =
      (evalTL2State s).2 + tl2Close (evalTL2State s).1 := by
  have heval := openGraphGen_one_eval w.length (fun k => (w.get k).1) s
  set m := (evalTL2State s).1
  obtain ⟨h1, h2, h3, h4⟩ := tl2_close_facts m
  have hE := eqvGen_iff_bool h1 h2 h3
  have hE' : ∀ p q, Relation.EqvGen (fun x y => tl2Rel m x y = true ∨ closeEdge 1 x y = true) p q ↔
      tl2CloseEqv m p q = true := by
    intro p q
    have hrel : (fun x y => tl2Rel m x y = true ∨ closeEdge 1 x y = true) =
        (fun x y => (tl2Rel m x y || closeEdge 1 x y) = true) := by
      ext x y; simp
    rw [hrel]; exact hE p q
  rw [card_stateGraph_eq w s (tl2Rel m) heval.1 (tl2CloseEqv m) hE' h2, heval.2, h4]

-- Inductive evaluation of the TL2 pair (c0, c1) for a sign vector
noncomputable def tl2Sum (L : ℕ) (sgn : Fin L → Bool) : LP × LP :=
  (∑ s : Fin L → Bool, if (evalTL2State s).1 = .id then
      T (∑ k : Fin L, if s k = sgn k then -1 else 1) * delta ^ (evalTL2State s).2 else 0,
   ∑ s : Fin L → Bool, if (evalTL2State s).1 = .e1 then
      T (∑ k : Fin L, if s k = sgn k then -1 else 1) * delta ^ (evalTL2State s).2 else 0)

def writheFn {L : ℕ} (sgn : Fin L → Bool) : ℤ :=
  ∑ k : Fin L, if sgn k then (1 : ℤ) else -1

lemma tl2Sum_rec : ∀ (L : ℕ) (sgn : Fin L → Bool),
    (tl2Sum L sgn).1 = T (writheFn sgn) ∧
    (tl2Sum L sgn).1 + delta * (tl2Sum L sgn).2 =
      C (if Even (writheFn sgn) then 1 else -1) * T (-3 * writheFn sgn)
  | 0, sgn => by
    have hev : Even (0 : ℤ) := ⟨0, rfl⟩
    simp [tl2Sum, writheFn, evalTL2State, hev]
  | L + 1, sgn => by
    let sgn' : Fin L → Bool := fun k => sgn k.castSucc
    let bL := sgn (Fin.last L)
    obtain ⟨ih1, ih2⟩ := tl2Sum_rec L sgn'
    -- Split the sum over Fin (L + 1) -> Bool into (s' : Fin L -> Bool) x (b : Bool)
    let e : (Fin (L + 1) → Bool) ≃ (Fin L → Bool) × Bool :=
      { toFun := fun s => (fun k => s k.castSucc, s (Fin.last L))
        invFun := fun p => Fin.lastCases p.2 p.1
        left_inv := fun s => by ext k; refine Fin.lastCases ?_ ?_ k <;> simp
        right_inv := fun ⟨s', b⟩ => by
          ext k
          · simp
          · simp }
    have hsplit : ∀ (f : (Fin (L + 1) → Bool) → LP),
        (∑ s : Fin (L + 1) → Bool, f s) =
          (∑ s' : Fin L → Bool, f (Fin.lastCases false s')) +
          (∑ s' : Fin L → Bool, f (Fin.lastCases true s')) := by
      intro f
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      simp [e, add_comm]
    have hsum_exp : ∀ (s' : Fin L → Bool) (b : Bool),
        (∑ k : Fin (L + 1), if Fin.lastCases b s' k = sgn k then (-1 : ℤ) else 1) =
          (∑ k : Fin L, if s' k = sgn' k then (-1 : ℤ) else 1) + (if b = bL then -1 else 1) := by
      intro s' b
      rw [Fin.sum_univ_castSucc]
      simp [sgn', bL]
    have heval_eq : ∀ (s' : Fin L → Bool) (b : Bool),
        evalTL2State (Fin.lastCases b s') =
          (tl2Step (evalTL2State s').1 b, (evalTL2State s').2 + tl2Loops (evalTL2State s').1 b) := by
      intro s' b
      simp [evalTL2State]
    have h1_step : (tl2Sum (L + 1) sgn).1 =
        (tl2Sum L sgn').1 * T (if false = bL then -1 else 1) := by
      dsimp only [tl2Sum]
      rw [hsplit]
      have htrue0 : (∑ s' : Fin L → Bool,
          if (evalTL2State (Fin.lastCases true s')).1 = .id then
            T (∑ k : Fin (L + 1), if Fin.lastCases true s' k = sgn k then -1 else 1) *
              delta ^ (evalTL2State (Fin.lastCases true s')).2 else 0) = 0 := by
        refine Finset.sum_eq_zero (fun s' _ => ?_)
        rw [heval_eq]; simp [tl2Step]
      rw [htrue0, add_zero, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [heval_eq, hsum_exp]
      simp only [tl2Step, Bool.false_eq_true, ↓reduceIte, tl2Loops_false, add_zero]
      by_cases hm : (evalTL2State s').1 = .id
      · simp only [hm, ↓reduceIte, T_add]; ring
      · simp only [hm, ↓reduceIte, zero_mul]
    have h2_step : (tl2Sum (L + 1) sgn).2 =
        (tl2Sum L sgn').2 * T (if false = bL then -1 else 1) +
        ((tl2Sum L sgn').1 + delta * (tl2Sum L sgn').2) * T (if true = bL then -1 else 1) := by
      have hfalse : (∑ s' : Fin L → Bool,
          if (evalTL2State (Fin.lastCases false s')).1 = .e1 then
            T (∑ k : Fin (L + 1), if Fin.lastCases false s' k = sgn k then -1 else 1) *
              delta ^ (evalTL2State (Fin.lastCases false s')).2 else 0) =
          (tl2Sum L sgn').2 * T (if false = bL then -1 else 1) := by
        dsimp only [tl2Sum]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun s' _ => ?_)
        rw [heval_eq, hsum_exp]
        simp only [tl2Step, Bool.false_eq_true, ↓reduceIte, tl2Loops_false, add_zero]
        by_cases hm : (evalTL2State s').1 = .e1
        · simp only [hm, ↓reduceIte, T_add]; ring
        · simp only [hm, ↓reduceIte, zero_mul]
      have htrue : (∑ s' : Fin L → Bool,
          if (evalTL2State (Fin.lastCases true s')).1 = .e1 then
            T (∑ k : Fin (L + 1), if Fin.lastCases true s' k = sgn k then -1 else 1) *
              delta ^ (evalTL2State (Fin.lastCases true s')).2 else 0) =
          ((tl2Sum L sgn').1 + delta * (tl2Sum L sgn').2) * T (if true = bL then -1 else 1) := by
        dsimp only [tl2Sum]
        rw [add_mul, Finset.sum_mul, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun s' _ => ?_)
        rw [heval_eq, hsum_exp]
        cases hm : (evalTL2State s').1
        · simp [tl2Step, tl2Loops]
        · simp [tl2Step, tl2Loops, pow_succ]
          rw [T_add]; ring
      conv_lhs => unfold tl2Sum
      dsimp only
      rw [hsplit, hfalse, htrue]
    have hwr : writheFn sgn = writheFn sgn' + (if bL then 1 else -1) := by
      unfold writheFn
      rw [Fin.sum_univ_castSucc]
    constructor
    · rw [h1_step, ih1, hwr, T_mul_T]
      cases bL <;> simp
    · rw [h1_step, h2_step]
      have hcomb : (tl2Sum L sgn').1 * T (if false = bL then -1 else 1) +
          delta * ((tl2Sum L sgn').2 * T (if false = bL then -1 else 1) +
            ((tl2Sum L sgn').1 + delta * (tl2Sum L sgn').2) * T (if true = bL then -1 else 1)) =
          ((tl2Sum L sgn').1 + delta * (tl2Sum L sgn').2) *
            (T (if false = bL then -1 else 1) + delta * T (if true = bL then -1 else 1)) := by ring
      rw [hcomb, ih2, hwr]
      have hfac : T (if false = bL then -1 else 1) + delta * T (if true = bL then -1 else 1) =
          (-1 : LP) * T (if bL then -3 else 3) := by
        cases bL <;> simp only [delta, Bool.false_eq_true, ↓reduceIte]
        · calc T (-1 : ℤ) + (-T 2 - T (-2)) * T 1
              = T (-1) - (T 2 * T 1) - (T (-2) * T 1) := by ring
            _ = T (-1) - T 3 - T (-1) := by rw [T_mul_T, T_mul_T]; norm_num
            _ = (-1 : LP) * T 3 := by ring
        · calc T (1 : ℤ) + (-T 2 - T (-2)) * T (-1)
              = T 1 - (T 2 * T (-1)) - (T (-2) * T (-1)) := by ring
            _ = T 1 - T 1 - T (-3) := by rw [T_mul_T, T_mul_T]; norm_num
            _ = (-1 : LP) * T (-3) := by ring
      rw [hfac]
      have hev_flip : ∀ z : ℤ, Even (z + (if bL then (1 : ℤ) else -1)) ↔ ¬ Even z := by
        intro z
        cases bL <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · rw [Int.even_iff, Int.even_iff]; omega
        · rw [Int.even_iff, Int.even_iff]; omega
      simp only [hev_flip]
      by_cases hev : Even (writheFn sgn')
      · simp only [hev, not_true_eq_false, ↓reduceIte, C_one', C_neg_one, one_mul]
        cases bL <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · calc T (-3 * writheFn sgn') * ((-1 : LP) * T 3)
              = -(T (-3 * writheFn sgn') * T 3) := by ring
            _ = -T (-3 * (writheFn sgn' + -1)) := by rw [T_mul_T]; congr 2; ring
            _ = -1 * T (-3 * (writheFn sgn' + -1)) := by ring
        · calc T (-3 * writheFn sgn') * ((-1 : LP) * T (-3))
              = -(T (-3 * writheFn sgn') * T (-3)) := by ring
            _ = -T (-3 * (writheFn sgn' + 1)) := by rw [T_mul_T]; congr 2; ring
            _ = -1 * T (-3 * (writheFn sgn' + 1)) := by ring
      · simp only [hev, not_false_eq_true, ↓reduceIte, C_one', C_neg_one, one_mul]
        cases bL <;> simp only [Bool.false_eq_true, ↓reduceIte]
        · calc (-1 : LP) * T (-3 * writheFn sgn') * ((-1 : LP) * T 3)
              = T (-3 * writheFn sgn') * T 3 := by ring
            _ = T (-3 * (writheFn sgn' + -1)) := by rw [T_mul_T]; congr 1; ring
        · calc (-1 : LP) * T (-3 * writheFn sgn') * ((-1 : LP) * T (-3))
              = T (-3 * writheFn sgn') * T (-3) := by ring
            _ = T (-3 * (writheFn sgn' + 1)) := by rw [T_mul_T]; congr 1; ring

lemma bracket_one_eq (w : Word 1) :
    bracket w = delta * (tl2Sum w.length (fun k => (w.get k).2)).1 +
      (tl2Sum w.length (fun k => (w.get k).2)).2 := by
  unfold bracket tl2Sum
  dsimp only
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rw [card_stateGraph_one w s]
  cases hm : (evalTL2State s).1
  · simp [tl2Close]
    rw [pow_succ]; unfold delta; ring
  · simp [tl2Close]
    left; unfold delta; rfl

lemma jones_one_ne_one (w : Word 1)
    (hodd : Odd w.length)
    (habs : 3 ≤ (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1).natAbs) :
    jones w ≠ 1 := by
  intro hj
  let k : ℤ := ∑ i : Fin w.length, if (w.get i).2 then (1 : ℤ) else -1
  have hk_eq : writheFn (fun i => (w.get i).2) = k := rfl
  have hk_odd : ¬ Even k := by
    have hmod : ∀ u : Word 1,
        (∑ i : Fin u.length, if (u.get i).2 then (1 : ℤ) else -1) % 2 = (u.length : ℤ) % 2 := by
      intro u
      induction u with
      | nil => simp
      | cons c rest ih =>
        rcases c with ⟨c1, c2⟩
        change (∑ i : Fin (rest.length + 1), if (((c1, c2) :: rest).get i).2 then (1 : ℤ) else -1) % 2 = _
        rw [Fin.sum_univ_succ]
        simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
          Fin.val_succ, List.getElem_cons_succ, List.length_cons]
        have ih' : (∑ i : Fin rest.length, if rest[i.val].2 then (1 : ℤ) else -1) % 2 =
            (rest.length : ℤ) % 2 := by simpa [List.get_eq_getElem] using ih
        cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> omega
    have h1 : k % 2 = (w.length : ℤ) % 2 := hmod w
    rcases hodd with ⟨r, hr⟩
    rw [hr] at h1
    rw [Int.even_iff]
    change k % 2 ≠ 0
    push_cast at h1
    omega
  obtain ⟨h1, h2⟩ := tl2Sum_rec w.length (fun i => (w.get i).2)
  rw [hk_eq] at h1 h2
  have hbr := bracket_one_eq w
  have hdel_br : delta * bracket w = (delta ^ 2 - 1) * T k + C (-1) * T (-3 * k) := by
    rw [hbr]
    have halg : delta * (delta * (tl2Sum w.length (fun k => (w.get k).2)).1 +
        (tl2Sum w.length (fun k => (w.get k).2)).2) =
        (delta ^ 2 - 1) * (tl2Sum w.length (fun k => (w.get k).2)).1 +
        ((tl2Sum w.length (fun k => (w.get k).2)).1 +
          delta * (tl2Sum w.length (fun k => (w.get k).2)).2) := by ring
    rw [halg, h2, h1]
    simp only [hk_odd, ↓reduceIte]
  have hdel_j : delta * jones w = delta := by rw [hj, mul_one]
  have hj_def : jones w = (-1 : LP) * T (-3 * k) * bracket w := by
    unfold jones
    change C (if Even k then 1 else -1) * T (-3 * k) * bracket w = _
    simp only [hk_odd, ↓reduceIte, C_neg_one]
  rw [hj_def] at hdel_j
  have hstep : (-1 : LP) * T (-3 * k) * (delta * bracket w) = delta := by
    calc (-1 : LP) * T (-3 * k) * (delta * bracket w)
        = delta * ((-1 : LP) * T (-3 * k) * bracket w) := by ring
      _ = delta := hdel_j
  rw [hdel_br, C_neg_one] at hstep
  have hdel2 : delta ^ 2 - 1 = T 4 + T 0 + T (-4) := by
    unfold delta
    calc (-T 2 - T (-2)) ^ 2 - (1 : LP)
        = T 2 * T 2 + 2 * (T 2 * T (-2)) + T (-2) * T (-2) - 1 := by ring
      _ = T 4 + 2 * T 0 + T (-4) - T 0 := by rw [T_mul_T, T_mul_T, T_mul_T]; norm_num
      _ = T 4 + T 0 + T (-4) := by ring
  rw [hdel2] at hstep
  have hpoly : (T (-2 * k + 4) : LP) + T (-2 * k) + T (-2 * k - 4) - T (-6 * k) = T 2 + T (-2) := by
    have hneg : -( (-1 : LP) * T (-3 * k) * ((T 4 + T 0 + T (-4)) * T k + (-1 : LP) * T (-3 * k)) ) =
        -delta := congrArg Neg.neg hstep
    have hlhs : -( (-1 : LP) * T (-3 * k) * ((T 4 + T 0 + T (-4)) * T k + (-1 : LP) * T (-3 * k)) ) =
        T (-2 * k + 4) + T (-2 * k) + T (-2 * k - 4) - T (-6 * k) := by
      calc -( (-1 : LP) * T (-3 * k) * ((T 4 + T 0 + T (-4)) * T k + (-1 : LP) * T (-3 * k)) )
          = (T (-3 * k) * T k) * T 4 + (T (-3 * k) * T k) * T 0 + (T (-3 * k) * T k) * T (-4) -
              (T (-3 * k) * T (-3 * k)) := by ring
        _ = T (-2 * k + 4) + T (-2 * k) + T (-2 * k - 4) - T (-6 * k) := by
          simp only [T_mul_T]
          congr 1; congr 1; congr 1
          · congr 1; ring
          · congr 1; ring
          · congr 1; ring
          · congr 1; ring
    have hrhs : -delta = T 2 + T (-2) := by unfold delta; ring
    rw [hlhs, hrhs] at hneg
    exact hneg
  have hcoeff := congrArg (fun p : LP => p.coeff (-6 * k)) hpoly
  simp only [coeff_add', coeff_sub', coeff_T_eq] at hcoeff
  have hk3 : k ≥ 3 ∨ k ≤ -3 := by omega
  rcases hk3 with hpos | hneg <;> split_ifs at hcoeff <;> omega

-- ============================================================================
-- SECTION 4: 3-strand case (n = 2) via TL3 & 2x2 Reduced Burau Representation
-- ============================================================================

inductive TL3 : Type
  | id
  | e1
  | e2
  | e12
  | e21
  deriving DecidableEq

-- Fin 6: 0,1,2 = left (L0,L1,L2); 3,4,5 = right (R0,R1,R2)
def tl3Rel : TL3 → Fin 6 → Fin 6 → Bool
  | .id, p, q => idRel 2 p q
  | .e1, p, q => decide (
      (p.val ∈ ({0, 1} : List ℕ) ∧ q.val ∈ ({0, 1} : List ℕ)) ∨
      (p.val ∈ ({3, 4} : List ℕ) ∧ q.val ∈ ({3, 4} : List ℕ)) ∨
      (p.val ∈ ({2, 5} : List ℕ) ∧ q.val ∈ ({2, 5} : List ℕ)))
  | .e2, p, q => decide (
      (p.val ∈ ({1, 2} : List ℕ) ∧ q.val ∈ ({1, 2} : List ℕ)) ∨
      (p.val ∈ ({4, 5} : List ℕ) ∧ q.val ∈ ({4, 5} : List ℕ)) ∨
      (p.val ∈ ({0, 3} : List ℕ) ∧ q.val ∈ ({0, 3} : List ℕ)))
  | .e12, p, q => decide (
      (p.val ∈ ({0, 1} : List ℕ) ∧ q.val ∈ ({0, 1} : List ℕ)) ∨
      (p.val ∈ ({4, 5} : List ℕ) ∧ q.val ∈ ({4, 5} : List ℕ)) ∨
      (p.val ∈ ({2, 3} : List ℕ) ∧ q.val ∈ ({2, 3} : List ℕ)))
  | .e21, p, q => decide (
      (p.val ∈ ({1, 2} : List ℕ) ∧ q.val ∈ ({1, 2} : List ℕ)) ∨
      (p.val ∈ ({3, 4} : List ℕ) ∧ q.val ∈ ({3, 4} : List ℕ)) ∨
      (p.val ∈ ({0, 5} : List ℕ) ∧ q.val ∈ ({0, 5} : List ℕ)))

def tl3Step (m : TL3) (i : Fin 2) (b : Bool) : TL3 :=
  if !b then m
  else if i = 0 then
    match m with
    | .id => .e1
    | .e1 => .e1
    | .e2 => .e21
    | .e12 => .e1
    | .e21 => .e21
  else
    match m with
    | .id => .e2
    | .e1 => .e12
    | .e2 => .e2
    | .e12 => .e12
    | .e21 => .e2

def tl3Loops (m : TL3) (i : Fin 2) (b : Bool) : ℕ :=
  if !b then 0
  else if i = 0 then
    match m with
    | .e1 | .e21 => 1
    | _ => 0
  else
    match m with
    | .e2 | .e12 => 1
    | _ => 0

def tl3Close : TL3 → ℕ
  | .id => 3
  | .e1 => 2
  | .e2 => 2
  | .e12 => 1
  | .e21 => 1

def tl3CloseEqv (m : TL3) : Fin 6 → Fin 6 → Bool :=
  eqvClose (fun p q => tl3Rel m p q || closeEdge 2 p q)

def tl3GlueEqv (m : TL3) (i : Fin 2) (b : Bool) : Fin 9 → Fin 9 → Bool :=
  eqvClose (glueStepRel 2 (tl3Rel m) i b)

lemma tl3_close_facts (m : TL3) :
    relSubBool (fun p q => tl3Rel m p q || closeEdge 2 p q) (tl3CloseEqv m) = true ∧
    isEqvBool (tl3CloseEqv m) = true ∧
    relSubBool (tl3CloseEqv m) (eqvClose (fun p q => tl3Rel m p q || closeEdge 2 p q)) = true ∧
    countClasses (tl3CloseEqv m) = tl3Close m := by
  cases m <;> decide

lemma tl3_glue_facts (m : TL3) (i : Fin 2) (b : Bool) :
    relSubBool (glueStepRel 2 (tl3Rel m) i b) (tl3GlueEqv m i b) = true ∧
    isEqvBool (tl3GlueEqv m i b) = true ∧
    relSubBool (tl3GlueEqv m i b) (eqvClose (glueStepRel 2 (tl3Rel m) i b)) = true ∧
    (∀ p q : Fin 6, tl3GlueEqv m i b (bdTo3 2 p) (bdTo3 2 q) = tl3Rel (tl3Step m i b) p q) ∧
    countIntClasses3 2 (tl3GlueEqv m i b) = tl3Loops m i b := by
  cases m <;> fin_cases i <;> cases b <;> decide

def evalTL3State : ∀ {L : ℕ}, (Fin L → Fin 2) → (Fin L → Bool) → TL3 × ℕ
  | 0, _, _ => (.id, 0)
  | L + 1, gen, s =>
    let prev := evalTL3State (fun k : Fin L => gen k.castSucc) (fun k : Fin L => s k.castSucc)
    (tl3Step prev.1 (gen (Fin.last L)) (s (Fin.last L)),
     prev.2 + tl3Loops prev.1 (gen (Fin.last L)) (s (Fin.last L)))

lemma openGraphGen_two_eval : ∀ (L : ℕ) (gen : Fin L → Fin 2) (s : Fin L → Bool),
    (∀ p q, (openGraphGen 2 L gen s).Reachable (embedBd 2 L p) (embedBd 2 L q) ↔
      tl3Rel (evalTL3State gen s).1 p q = true) ∧
    Nat.card (intComps 2 L gen s) = (evalTL3State gen s).2
  | 0, gen, s => openGraphGen_zero 2 gen s
  | L + 1, gen, s => by
    have ih := openGraphGen_two_eval L (fun k => gen k.castSucc) (fun k => s k.castSucc)
    set m := (evalTL3State (fun k : Fin L => gen k.castSucc) (fun k : Fin L => s k.castSucc)).1
    set i := gen (Fin.last L)
    set b := s (Fin.last L)
    obtain ⟨h1, h2, h3, h4, h5⟩ := tl3_glue_facts m i b
    have hE := eqvGen_iff_bool h1 h2 h3
    have hsnoc := openGraphGen_snoc gen s (tl3Rel m) (tl3Rel (tl3Step m i b)) (tl3GlueEqv m i b)
      ih.1 hE h2 h4
    rw [ih.2, h5] at hsnoc
    exact hsnoc

lemma card_stateGraph_two (w : Word 2) (s : Fin w.length → Bool) :
    Nat.card (stateGraph w s).ConnectedComponent =
      (evalTL3State (fun k => (w.get k).1) s).2 +
        tl3Close (evalTL3State (fun k => (w.get k).1) s).1 := by
  have heval := openGraphGen_two_eval w.length (fun k => (w.get k).1) s
  set m := (evalTL3State (fun k => (w.get k).1) s).1
  obtain ⟨h1, h2, h3, h4⟩ := tl3_close_facts m
  have hE := eqvGen_iff_bool h1 h2 h3
  have hE' : ∀ p q, Relation.EqvGen (fun x y => tl3Rel m x y = true ∨ closeEdge 2 x y = true) p q ↔
      tl3CloseEqv m p q = true := by
    intro p q
    have hrel : (fun x y => tl3Rel m x y = true ∨ closeEdge 2 x y = true) =
        (fun x y => (tl3Rel m x y || closeEdge 2 x y) = true) := by
      ext x y; simp
    rw [hrel]; exact hE p q
  rw [card_stateGraph_eq w s (tl3Rel m) heval.1 (tl3CloseEqv m) hE' h2, heval.2, h4]

-- 5-component TL3 sum for a word of length L
noncomputable def tl3Coeff (L : ℕ) (gen : Fin L → Fin 2) (sgn : Fin L → Bool) (m : TL3) : LP :=
  ∑ s : Fin L → Bool, if (evalTL3State gen s).1 = m then
    T (∑ k : Fin L, if s k = sgn k then -1 else 1) * delta ^ (evalTL3State gen s).2 else 0

-- 2x2 reduced Burau representation in q = A^4
noncomputable def burauGen : Fin 2 × Bool → Matrix (Fin 2) (Fin 2) LP
  | (0, true)  => ![![-T (-1), 1], ![0, 1]]
  | (0, false) => ![![-T 1, T 1], ![0, 1]]
  | (1, true)  => ![![1, 0], ![T (-1), -T (-1)]]
  | (1, false) => ![![1, 0], ![1, -T 1]]

noncomputable def burauWord : Word 2 → Matrix (Fin 2) (Fin 2) LP
  | [] => 1
  | c :: rest => burauGen c * burauWord rest

lemma burauWord_append (u v : Word 2) : burauWord (u ++ v) = burauWord u * burauWord v := by
  induction u with
  | nil => simp [burauWord]
  | cons c rest ih => simp [burauWord, ih, Matrix.mul_assoc]

noncomputable def burauFn : ∀ {L : ℕ}, (Fin L → Fin 2) → (Fin L → Bool) → Matrix (Fin 2) (Fin 2) LP
  | 0, _, _ => 1
  | L + 1, gen, sgn =>
    burauFn (fun k : Fin L => gen k.castSucc) (fun k : Fin L => sgn k.castSucc) *
      burauGen (gen (Fin.last L), sgn (Fin.last L))

lemma burauFn_eq_burauWord (w : Word 2) :
    burauFn (fun k => (w.get k).1) (fun k => (w.get k).2) = burauWord w := by
  have haux : ∀ (u : Word 2),
      burauFn (fun k : Fin u.length => (u.get k).1) (fun k : Fin u.length => (u.get k).2) =
        burauWord u := by
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u c ih =>
      have hlen : (u ++ [c]).length = u.length + 1 := by simp
      have hfn : ∀ (L : ℕ) (h : L = u.length + 1) (g : Fin L → Fin 2) (sg : Fin L → Bool),
          (∀ k : Fin u.length, g ⟨k.val, by omega⟩ = (u.get k).1 ∧ sg ⟨k.val, by omega⟩ = (u.get k).2) →
          g ⟨u.length, by omega⟩ = c.1 → sg ⟨u.length, by omega⟩ = c.2 →
          burauFn g sg = burauWord u * burauGen c := by
        rintro _ rfl g sg hpre hlast1 hlast2
        dsimp only [burauFn]
        have hg' : (fun k : Fin u.length => g k.castSucc) = (fun k => (u.get k).1) :=
          funext (fun k => (hpre k).1)
        have hsg' : (fun k : Fin u.length => sg k.castSucc) = (fun k => (u.get k).2) :=
          funext (fun k => (hpre k).2)
        have hcl : (g (Fin.last u.length), sg (Fin.last u.length)) = c :=
          Prod.ext hlast1 hlast2
        rw [hg', hsg', hcl, ih]
      rw [burauWord_append]
      have hsing : burauWord [c] = burauGen c := by simp [burauWord]
      rw [hsing]
      refine hfn (u ++ [c]).length hlen _ _ (fun k => ?_) ?_ ?_
      · simp [List.get_eq_getElem, List.getElem_append_left k.isLt]
      · simp [List.get_eq_getElem]
      · simp [List.get_eq_getElem]
  exact haux w

-- Diagonal-conjugated psi map from TL3 coefficients directly to lift4(burauFn) * T(writhe)
-- Explicitly: D * psi(x) * D^{-1} with D = diag(T 2, 1) maps:
--   1   |-> [[1, 0], [0, 1]]
--   e1  |-> [[delta, T 2], [0, 0]]
--   e2  |-> [[0, 0], [T (-2), delta]]
--   e12 |-> [[1, T 2 * delta], [0, 0]]
--   e21 |-> [[0, 0], [T (-2) * delta, 1]]
noncomputable def psiMat (c0 c1 c2 c12 c21 : LP) : Matrix (Fin 2) (Fin 2) LP :=
  ![![c0 + c1 * delta + c12,              c1 * T 2 + c12 * (T 2 * delta)],
    ![c2 * T (-2) + c21 * (T (-2) * delta), c0 + c2 * delta + c21]]

noncomputable def lift4Mat (M : Matrix (Fin 2) (Fin 2) LP) : Matrix (Fin 2) (Fin 2) LP :=
  Matrix.of (fun r c => lift4 (M r c))

lemma lift4Mat_mul (M N : Matrix (Fin 2) (Fin 2) LP) :
    lift4Mat (M * N) = lift4Mat M * lift4Mat N := by
  ext r c
  simp only [lift4Mat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]

lemma lift4Mat_one : lift4Mat 1 = 1 := by
  ext r c
  fin_cases r <;> fin_cases c <;> simp [lift4Mat]

lemma psiMat_step_0_true (c0 c1 c2 c12 c21 : LP) :
    psiMat (c0 * T 1) (c1 * T 1 + (c0 + c1 * delta + c12) * T (-1)) (c2 * T 1) (c12 * T 1)
      (c21 * T 1 + (c2 + c21 * delta) * T (-1)) =
    (T 1 : LP) • (psiMat c0 c1 c2 c12 c21 * lift4Mat (burauGen (0, true))) := by
  have h1 : (T 1 : LP) + delta * T (-1) = -T (-3) := by
    unfold delta
    calc (T 1 : LP) + (-T 2 - T (-2)) * T (-1)
        = T 1 - T 2 * T (-1) - T (-2) * T (-1) := by ring
      _ = T 1 - T 1 - T (-3) := by rw [T_mul_T, T_mul_T]; norm_num
      _ = -T (-3) := by ring
  have h2 : (T 1 : LP) * (-T (-4)) = -T (-3) := by rw [mul_neg, T_mul_T]; norm_num
  have h3 : (T (-1) : LP) * T 2 = T 1 := by rw [T_mul_T]; norm_num
  have h4 : (T (-1) : LP) * T (-2) = T (-3) := by rw [T_mul_T]; norm_num
  have h5 : (T 1 : LP) * (T (-2) * (-T (-4))) = -T (-5) := by
    calc (T 1 : LP) * (T (-2) * (-T (-4))) = -(T 1 * (T (-2) * T (-4))) := by ring
      _ = -T (-5) := by rw [T_mul_T, T_mul_T]; norm_num
  have h6 : (T (-1) : LP) * (T (-2) * delta) + T 1 * T (-2) = -T (-5) := by
    calc (T (-1) : LP) * (T (-2) * delta) + T 1 * T (-2)
        = T (-2) * (T 1 + delta * T (-1)) := by ring
      _ = -(T (-2) * T (-3)) := by rw [h1]; ring
      _ = -T (-5) := by rw [T_mul_T]; norm_num
  apply Matrix.ext; intro r c
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, add_zero]
    calc c0 * T 1 + (c1 * T 1 + (c0 + c1 * delta + c12) * T (-1)) * delta + c12 * T 1
        = (c0 + c1 * delta + c12) * (T 1 + delta * T (-1)) := by ring
      _ = (c0 + c1 * delta + c12) * (-T (-3)) := by rw [h1]
      _ = T 1 * ((c0 + c1 * delta + c12) * (-T (4 * (-1)))) := by
          have : 4 * (-1 : ℤ) = -4 := by norm_num
          rw [this, ← h2]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one]
    calc (c1 * T 1 + (c0 + c1 * delta + c12) * T (-1)) * T 2 + c12 * T 1 * (T 2 * delta)
        = (c0 + c1 * delta + c12) * (T (-1) * T 2) + T 1 * (c1 * T 2 + c12 * (T 2 * delta)) := by ring
      _ = T 1 * (c0 + c1 * delta + c12 + (c1 * T 2 + c12 * (T 2 * delta))) := by rw [h3]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, add_zero]
    have h4' : (4 * (-1 : ℤ)) = -4 := by norm_num
    rw [h4']
    calc c2 * T 1 * T (-2) + (c21 * T 1 + (c2 + c21 * delta) * T (-1)) * (T (-2) * delta)
        = (c2 + c21 * delta) * (T (-1) * (T (-2) * delta) + T 1 * T (-2)) := by ring
      _ = (c2 + c21 * delta) * (-T (-5)) := by rw [h6]
      _ = (c2 + c21 * delta) * (T 1 * (T (-2) * (-T (-4)))) := by rw [h5]
      _ = T 1 * ((c2 * T (-2) + c21 * (T (-2) * delta)) * (-T (-4))) := by ring
  · simp only [Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one]
    calc c0 * T 1 + c2 * T 1 * delta + (c21 * T 1 + (c2 + c21 * delta) * T (-1))
        = T 1 * (c0 + c2 * delta + c21) + (c2 + c21 * delta) * T (-1) := by ring
      _ = T 1 * (c0 + c2 * delta + c21) + (c2 + c21 * delta) * (T 1 * T (-2)) := by
          have : (T 1 : LP) * T (-2) = T (-1) := by rw [T_mul_T]; norm_num
          rw [this]
      _ = T 1 * (c2 * T (-2) + c21 * (T (-2) * delta) + (c0 + c2 * delta + c21)) := by ring

lemma psiMat_step_0_false (c0 c1 c2 c12 c21 : LP) :
    psiMat (c0 * T (-1)) (c1 * T (-1) + (c0 + c1 * delta + c12) * T 1) (c2 * T (-1)) (c12 * T (-1))
      (c21 * T (-1) + (c2 + c21 * delta) * T 1) =
    (T (-1) : LP) • (psiMat c0 c1 c2 c12 c21 * lift4Mat (burauGen (0, false))) := by
  have h1 : (T (-1) : LP) + delta * T 1 = -T 3 := by
    unfold delta
    calc (T (-1) : LP) + (-T 2 - T (-2)) * T 1
        = T (-1) - T 2 * T 1 - T (-2) * T 1 := by ring
      _ = T (-1) - T 3 - T (-1) := by rw [T_mul_T, T_mul_T]; norm_num
      _ = -T 3 := by ring
  have h2 : (T (-1) : LP) * (-T 4) = -T 3 := by rw [mul_neg, T_mul_T]; norm_num
  have h3 : (T 1 : LP) * T 2 = T 3 := by rw [T_mul_T]; norm_num
  have h3' : (T (-1) : LP) * T 4 = T 3 := by rw [T_mul_T]; norm_num
  have h4 : (T (-1) : LP) * (T (-2) * (-T 4)) = -T 1 := by
    calc (T (-1) : LP) * (T (-2) * (-T 4)) = -(T (-1) * (T (-2) * T 4)) := by ring
      _ = -T 1 := by rw [T_mul_T, T_mul_T]; norm_num
  have h5 : (T 1 : LP) * (T (-2) * delta) + T (-1) * T (-2) = -T 1 := by
    calc (T 1 : LP) * (T (-2) * delta) + T (-1) * T (-2)
        = T (-2) * (T (-1) + delta * T 1) := by ring
      _ = -(T (-2) * T 3) := by rw [h1]; ring
      _ = -T 1 := by rw [T_mul_T]; norm_num
  have h6 : (T (-1) : LP) * (T (-2) * T 4) = T 1 := by rw [T_mul_T, T_mul_T]; norm_num
  apply Matrix.ext; intro r c
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, add_zero]
    have h4' : (4 * (1 : ℤ)) = 4 := by norm_num
    rw [h4']
    calc c0 * T (-1) + (c1 * T (-1) + (c0 + c1 * delta + c12) * T 1) * delta + c12 * T (-1)
        = (c0 + c1 * delta + c12) * (T (-1) + delta * T 1) := by ring
      _ = (c0 + c1 * delta + c12) * (-T 3) := by rw [h1]
      _ = T (-1) * ((c0 + c1 * delta + c12) * (-T 4)) := by rw [← h2]; ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, lift4_T, map_one, mul_one]
    calc (c1 * T (-1) + (c0 + c1 * delta + c12) * T 1) * T 2 + c12 * T (-1) * (T 2 * delta)
        = (c0 + c1 * delta + c12) * (T 1 * T 2) + T (-1) * (c1 * T 2 + c12 * (T 2 * delta)) := by ring
      _ = (c0 + c1 * delta + c12) * (T (-1) * T 4) + T (-1) * (c1 * T 2 + c12 * (T 2 * delta)) := by
          rw [h3, ← h3']
      _ = T (-1) * ((c0 + c1 * delta + c12) * T 4 + (c1 * T 2 + c12 * (T 2 * delta))) := by ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, add_zero]
    have h4' : (4 * (1 : ℤ)) = 4 := by norm_num
    rw [h4']
    calc c2 * T (-1) * T (-2) + (c21 * T (-1) + (c2 + c21 * delta) * T 1) * (T (-2) * delta)
        = (c2 + c21 * delta) * (T 1 * (T (-2) * delta) + T (-1) * T (-2)) := by ring
      _ = (c2 + c21 * delta) * (-T 1) := by rw [h5]
      _ = (c2 + c21 * delta) * (T (-1) * (T (-2) * (-T 4))) := by rw [h4]
      _ = T (-1) * ((c2 * T (-2) + c21 * (T (-2) * delta)) * (-T 4)) := by ring
  · simp only [Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, lift4_T, map_one, mul_one]
    calc c0 * T (-1) + c2 * T (-1) * delta + (c21 * T (-1) + (c2 + c21 * delta) * T 1)
        = T (-1) * (c0 + c2 * delta + c21) + (c2 + c21 * delta) * (T (-1) * (T (-2) * T 4)) := by
          rw [h6]; ring
      _ = T (-1) * ((c2 * T (-2) + c21 * (T (-2) * delta)) * T 4 + (c0 + c2 * delta + c21)) := by ring

lemma psiMat_step_1_true (c0 c1 c2 c12 c21 : LP) :
    psiMat (c0 * T 1) (c1 * T 1) (c2 * T 1 + (c0 + c2 * delta + c21) * T (-1))
      (c12 * T 1 + (c1 + c12 * delta) * T (-1)) (c21 * T 1) =
    (T 1 : LP) • (psiMat c0 c1 c2 c12 c21 * lift4Mat (burauGen (1, true))) := by
  have h1 : (T 1 : LP) + delta * T (-1) = -T (-3) := by
    unfold delta
    calc (T 1 : LP) + (-T 2 - T (-2)) * T (-1)
        = T 1 - T 2 * T (-1) - T (-2) * T (-1) := by ring
      _ = T 1 - T 1 - T (-3) := by rw [T_mul_T, T_mul_T]; norm_num
      _ = -T (-3) := by ring
  have h2 : (T 1 : LP) * (-T (-4)) = -T (-3) := by rw [mul_neg, T_mul_T]; norm_num
  have h3 : (T 1 : LP) * (T 2 * T (-4)) = T (-1) := by rw [T_mul_T, T_mul_T]; norm_num
  have h4 : (T (-1) : LP) * (T 2 * delta) + T 1 * T 2 = -T (-1) := by
    calc (T (-1) : LP) * (T 2 * delta) + T 1 * T 2
        = T 2 * (T 1 + delta * T (-1)) := by ring
      _ = -(T 2 * T (-3)) := by rw [h1]; ring
      _ = -T (-1) := by rw [T_mul_T]; norm_num
  have h5 : (T 1 : LP) * (T 2 * (-T (-4))) = -T (-1) := by
    calc (T 1 : LP) * (T 2 * (-T (-4))) = -(T 1 * (T 2 * T (-4))) := by ring
      _ = -T (-1) := by rw [h3]
  have h6 : (T (-1) : LP) * T (-2) = T (-3) := by rw [T_mul_T]; norm_num
  have h6' : (T 1 : LP) * T (-4) = T (-3) := by rw [T_mul_T]; norm_num
  apply Matrix.ext; intro r c
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, lift4_T, map_one, mul_one]
    have h4' : (4 * (-1 : ℤ)) = -4 := by norm_num
    rw [h4']
    calc c0 * T 1 + c1 * T 1 * delta + (c12 * T 1 + (c1 + c12 * delta) * T (-1))
        = T 1 * (c0 + c1 * delta + c12) + (c1 + c12 * delta) * (T 1 * (T 2 * T (-4))) := by
          rw [h3]; ring
      _ = T 1 * (c0 + c1 * delta + c12 + (c1 * T 2 + c12 * (T 2 * delta)) * T (-4)) := by ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, zero_add]
    have h4' : (4 * (-1 : ℤ)) = -4 := by norm_num
    rw [h4']
    calc c1 * T 1 * T 2 + (c12 * T 1 + (c1 + c12 * delta) * T (-1)) * (T 2 * delta)
        = (c1 + c12 * delta) * (T (-1) * (T 2 * delta) + T 1 * T 2) := by ring
      _ = (c1 + c12 * delta) * (-T (-1)) := by rw [h4]
      _ = (c1 + c12 * delta) * (T 1 * (T 2 * (-T (-4)))) := by rw [h5]
      _ = T 1 * ((c1 * T 2 + c12 * (T 2 * delta)) * (-T (-4))) := by ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, lift4_T, map_one, mul_one]
    have h4' : (4 * (-1 : ℤ)) = -4 := by norm_num
    rw [h4']
    calc (c2 * T 1 + (c0 + c2 * delta + c21) * T (-1)) * T (-2) + c21 * T 1 * (T (-2) * delta)
        = T 1 * (c2 * T (-2) + c21 * (T (-2) * delta)) + (c0 + c2 * delta + c21) * (T (-1) * T (-2)) := by ring
      _ = T 1 * (c2 * T (-2) + c21 * (T (-2) * delta)) + (c0 + c2 * delta + c21) * (T 1 * T (-4)) := by
          rw [h6, ← h6']
      _ = T 1 * (c2 * T (-2) + c21 * (T (-2) * delta) + (c0 + c2 * delta + c21) * T (-4)) := by ring
  · simp only [Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, zero_add]
    have h4' : (4 * (-1 : ℤ)) = -4 := by norm_num
    rw [h4']
    calc c0 * T 1 + (c2 * T 1 + (c0 + c2 * delta + c21) * T (-1)) * delta + c21 * T 1
        = (c0 + c2 * delta + c21) * (T 1 + delta * T (-1)) := by ring
      _ = (c0 + c2 * delta + c21) * (-T (-3)) := by rw [h1]
      _ = T 1 * ((c0 + c2 * delta + c21) * (-T (-4))) := by rw [← h2]; ring

lemma psiMat_step_1_false (c0 c1 c2 c12 c21 : LP) :
    psiMat (c0 * T (-1)) (c1 * T (-1)) (c2 * T (-1) + (c0 + c2 * delta + c21) * T 1)
      (c12 * T (-1) + (c1 + c12 * delta) * T 1) (c21 * T (-1)) =
    (T (-1) : LP) • (psiMat c0 c1 c2 c12 c21 * lift4Mat (burauGen (1, false))) := by
  have h1 : (T (-1) : LP) + delta * T 1 = -T 3 := by
    unfold delta
    calc (T (-1) : LP) + (-T 2 - T (-2)) * T 1
        = T (-1) - T 2 * T 1 - T (-2) * T 1 := by ring
      _ = T (-1) - T 3 - T (-1) := by rw [T_mul_T, T_mul_T]; norm_num
      _ = -T 3 := by ring
  have h2 : (T (-1) : LP) * (-T 4) = -T 3 := by rw [mul_neg, T_mul_T]; norm_num
  have h3 : (T (-1) : LP) * T 2 = T 1 := by rw [T_mul_T]; norm_num
  have h4 : (T 1 : LP) * (T 2 * delta) + T (-1) * T 2 = -T 5 := by
    calc (T 1 : LP) * (T 2 * delta) + T (-1) * T 2
        = T 2 * (T (-1) + delta * T 1) := by ring
      _ = -(T 2 * T 3) := by rw [h1]; ring
      _ = -T 5 := by rw [T_mul_T]; norm_num
  have h5 : (T (-1) : LP) * (T 2 * (-T 4)) = -T 5 := by
    calc (T (-1) : LP) * (T 2 * (-T 4)) = -(T (-1) * (T 2 * T 4)) := by ring
      _ = -T 5 := by rw [T_mul_T, T_mul_T]; norm_num
  have h6 : (T 1 : LP) * T (-2) = T (-1) := by rw [T_mul_T]; norm_num
  apply Matrix.ext; intro r c
  rw [Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c
  · simp only [Fin.zero_eta, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one]
    calc c0 * T (-1) + c1 * T (-1) * delta + (c12 * T (-1) + (c1 + c12 * delta) * T 1)
        = T (-1) * (c0 + c1 * delta + c12) + (c1 + c12 * delta) * (T (-1) * T 2) := by
          rw [h3]; ring
      _ = T (-1) * (c0 + c1 * delta + c12 + (c1 * T 2 + c12 * (T 2 * delta))) := by ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, zero_add]
    have h4' : (4 * (1 : ℤ)) = 4 := by norm_num
    rw [h4']
    calc c1 * T (-1) * T 2 + (c12 * T (-1) + (c1 + c12 * delta) * T 1) * (T 2 * delta)
        = (c1 + c12 * delta) * (T 1 * (T 2 * delta) + T (-1) * T 2) := by ring
      _ = (c1 + c12 * delta) * (-T 5) := by rw [h4]
      _ = (c1 + c12 * delta) * (T (-1) * (T 2 * (-T 4))) := by rw [h5]
      _ = T (-1) * ((c1 * T 2 + c12 * (T 2 * delta)) * (-T 4)) := by ring
  · simp only [Fin.zero_eta, Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_one, mul_one]
    calc (c2 * T (-1) + (c0 + c2 * delta + c21) * T 1) * T (-2) + c21 * T (-1) * (T (-2) * delta)
        = T (-1) * (c2 * T (-2) + c21 * (T (-2) * delta)) + (c0 + c2 * delta + c21) * (T 1 * T (-2)) := by ring
      _ = T (-1) * (c2 * T (-2) + c21 * (T (-2) * delta) + (c0 + c2 * delta + c21)) := by
          rw [h6]; ring
  · simp only [Fin.mk_one, psiMat, lift4Mat, burauGen, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_neg, lift4_T, map_zero, mul_zero, zero_add]
    have h4' : (4 * (1 : ℤ)) = 4 := by norm_num
    rw [h4']
    calc c0 * T (-1) + (c2 * T (-1) + (c0 + c2 * delta + c21) * T 1) * delta + c21 * T (-1)
        = (c0 + c2 * delta + c21) * (T (-1) + delta * T 1) := by ring
      _ = (c0 + c2 * delta + c21) * (-T 3) := by rw [h1]
      _ = T (-1) * ((c0 + c2 * delta + c21) * (-T 4)) := by rw [← h2]; ring

lemma psiMat_step (c0 c1 c2 c12 c21 : LP) (g : Fin 2) (sg : Bool) :
    let a : LP := T (if sg then 1 else -1)
    let b : LP := T (if sg then -1 else 1)
    let d0 := c0 * a
    let d1 := if g = 0 then c1 * a + (c0 + c1 * delta + c12) * b else c1 * a
    let d2 := if g = 1 then c2 * a + (c0 + c2 * delta + c21) * b else c2 * a
    let d12 := if g = 1 then c12 * a + (c1 + c12 * delta) * b else c12 * a
    let d21 := if g = 0 then c21 * a + (c2 + c21 * delta) * b else c21 * a
    psiMat d0 d1 d2 d12 d21 = a • (psiMat c0 c1 c2 c12 c21 * lift4Mat (burauGen (g, sg))) := by
  fin_cases g <;> cases sg
  · simpa using psiMat_step_0_false c0 c1 c2 c12 c21
  · simpa using psiMat_step_0_true c0 c1 c2 c12 c21
  · simpa using psiMat_step_1_false c0 c1 c2 c12 c21
  · simpa using psiMat_step_1_true c0 c1 c2 c12 c21

lemma tl3Coeff_rec : ∀ (L : ℕ) (gen : Fin L → Fin 2) (sgn : Fin L → Bool),
    tl3Coeff L gen sgn .id = T (writheFn sgn) ∧
    psiMat (tl3Coeff L gen sgn .id) (tl3Coeff L gen sgn .e1) (tl3Coeff L gen sgn .e2)
      (tl3Coeff L gen sgn .e12) (tl3Coeff L gen sgn .e21) =
      (T (writheFn sgn) : LP) • lift4Mat (burauFn gen sgn)
  | 0, gen, sgn => by
    constructor
    · simp [tl3Coeff, evalTL3State, writheFn]
    · have h0 : ∀ m : TL3, tl3Coeff 0 gen sgn m = if m = .id then 1 else 0 := by
        intro m; cases m <;> simp [tl3Coeff, evalTL3State]
      simp only [h0, ↓reduceIte, writheFn, burauFn, lift4Mat_one]
      ext r c; fin_cases r <;> fin_cases c <;> simp [psiMat]
  | L + 1, gen, sgn => by
    let gen' : Fin L → Fin 2 := fun k => gen k.castSucc
    let sgn' : Fin L → Bool := fun k => sgn k.castSucc
    set gL := gen (Fin.last L)
    let sgL := sgn (Fin.last L)
    obtain ⟨ih0, ihM⟩ := tl3Coeff_rec L gen' sgn'
    let e : (Fin (L + 1) → Bool) ≃ (Fin L → Bool) × Bool :=
      { toFun := fun s => (fun k => s k.castSucc, s (Fin.last L))
        invFun := fun p => Fin.lastCases p.2 p.1
        left_inv := fun s => by ext k; refine Fin.lastCases ?_ ?_ k <;> simp
        right_inv := fun ⟨s', b⟩ => by ext k <;> simp }
    have hsplit : ∀ (f : (Fin (L + 1) → Bool) → LP),
        (∑ s : Fin (L + 1) → Bool, f s) =
          (∑ s' : Fin L → Bool, f (Fin.lastCases false s')) +
          (∑ s' : Fin L → Bool, f (Fin.lastCases true s')) := by
      intro f
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type, Finset.sum_comm]
      simp [e, add_comm]
    have hsum_exp : ∀ (s' : Fin L → Bool) (b : Bool),
        (∑ k : Fin (L + 1), if Fin.lastCases b s' k = sgn k then (-1 : ℤ) else 1) =
          (∑ k : Fin L, if s' k = sgn' k then (-1 : ℤ) else 1) + (if b = sgL then -1 else 1) := by
      intro s' b
      rw [Fin.sum_univ_castSucc]; simp [sgn', sgL]
    have heval_eq : ∀ (s' : Fin L → Bool) (b : Bool),
        evalTL3State gen (Fin.lastCases b s') =
          (tl3Step (evalTL3State gen' s').1 gL b,
           (evalTL3State gen' s').2 + tl3Loops (evalTL3State gen' s').1 gL b) := by
      intro s' b; simp [evalTL3State, gen', gL]
    have ha_eq : (if false = sgL then (-1 : ℤ) else 1) = (if sgL then 1 else -1) := by
      cases sgL <;> rfl
    have hb_eq : (if true = sgL then (-1 : ℤ) else 1) = (if sgL then -1 else 1) := by
      cases sgL <;> rfl
    let a : LP := T (if sgL then 1 else -1)
    let b : LP := T (if sgL then -1 else 1)
    let c0 := tl3Coeff L gen' sgn' .id
    let c1 := tl3Coeff L gen' sgn' .e1
    let c2 := tl3Coeff L gen' sgn' .e2
    let c12 := tl3Coeff L gen' sgn' .e12
    let c21 := tl3Coeff L gen' sgn' .e21
    have hfalse_part : ∀ target : TL3,
        (∑ s' : Fin L → Bool,
          if (evalTL3State gen (Fin.lastCases false s')).1 = target then
            T (∑ k : Fin (L + 1), if Fin.lastCases false s' k = sgn k then -1 else 1) *
              delta ^ (evalTL3State gen (Fin.lastCases false s')).2 else 0) =
          tl3Coeff L gen' sgn' target * a := by
      intro target
      dsimp only [tl3Coeff, a]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [heval_eq, hsum_exp, ha_eq]
      simp only [tl3Step, Bool.not_false, ↓reduceIte, tl3Loops, add_zero]
      by_cases hm : (evalTL3State gen' s').1 = target
      · simp only [hm, ↓reduceIte, T_add]; ring
      · simp only [hm, ↓reduceIte, zero_mul]
    have htrue_lin : ∀ (target : TL3) (w0 w1 w2 w12 w21 : LP),
        (∀ m : TL3,
          (if tl3Step m gL true = target then delta ^ (tl3Loops m gL true) else (0 : LP)) =
            match m with | .id => w0 | .e1 => w1 | .e2 => w2 | .e12 => w12 | .e21 => w21) →
        (∑ s' : Fin L → Bool,
          if (evalTL3State gen (Fin.lastCases true s')).1 = target then
            T (∑ k : Fin (L + 1), if Fin.lastCases true s' k = sgn k then -1 else 1) *
              delta ^ (evalTL3State gen (Fin.lastCases true s')).2 else 0) =
          (c0 * w0 + c1 * w1 + c2 * w2 + c12 * w12 + c21 * w21) * b := by
      intro target w0 w1 w2 w12 w21 hcond
      dsimp only [c0, c1, c2, c12, c21, tl3Coeff, b]
      simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun s' _ => ?_)
      rw [heval_eq, hsum_exp, hb_eq]
      have hm := hcond (evalTL3State gen' s').1
      by_cases ht : tl3Step (evalTL3State gen' s').1 gL true = target
      · cases hst : (evalTL3State gen' s').1 <;> rw [hst] at hm ht <;>
          simp only [reduceCtorEq, ht, ↓reduceIte, zero_mul, add_zero, zero_add] at hm ⊢ <;>
          (rw [← hm, pow_add, T_add]; ring)
      · cases hst : (evalTL3State gen' s').1 <;> rw [hst] at hm ht <;>
          simp only [reduceCtorEq, ht, ↓reduceIte, zero_mul, add_zero, zero_add] at hm ⊢ <;>
          (rw [← hm]; ring)
    have hd0 : tl3Coeff (L + 1) gen sgn .id = c0 * a := by
      dsimp only [tl3Coeff]
      rw [hsplit, hfalse_part .id]
      have ht := htrue_lin .id 0 0 0 0 0 (fun m => by
        cases m <;> (generalize hg : gL = g; fin_cases g <;> simp [tl3Step]))
      rw [ht]; ring
    have hd1 : tl3Coeff (L + 1) gen sgn .e1 =
        if gL = 0 then c1 * a + (c0 + c1 * delta + c12) * b else c1 * a := by
      dsimp only [tl3Coeff]
      rw [hsplit, hfalse_part .e1]
      by_cases hg0 : gL = 0
      · simp only [hg0, ↓reduceIte]
        have ht := htrue_lin .e1 1 delta 0 1 0 (fun m => by
          cases m <;> simp [hg0, tl3Step, tl3Loops])
        rw [ht]; ring
      · have hg1 : gL = 1 := by omega
        simp only [hg0, ↓reduceIte]
        have ht := htrue_lin .e1 0 0 0 0 0 (fun m => by
          cases m <;> simp [hg1, tl3Step])
        rw [ht]; ring
    have hd2 : tl3Coeff (L + 1) gen sgn .e2 =
        if gL = 1 then c2 * a + (c0 + c2 * delta + c21) * b else c2 * a := by
      dsimp only [tl3Coeff]
      rw [hsplit, hfalse_part .e2]
      by_cases hg1 : gL = 1
      · simp only [hg1, ↓reduceIte]
        have ht := htrue_lin .e2 1 0 delta 0 1 (fun m => by
          cases m <;> simp [hg1, tl3Step, tl3Loops])
        rw [ht]; ring
      · have hg0 : gL = 0 := by omega
        simp only [hg1, ↓reduceIte]
        have ht := htrue_lin .e2 0 0 0 0 0 (fun m => by
          cases m <;> simp [hg0, tl3Step])
        rw [ht]; ring
    have hd12 : tl3Coeff (L + 1) gen sgn .e12 =
        if gL = 1 then c12 * a + (c1 + c12 * delta) * b else c12 * a := by
      dsimp only [tl3Coeff]
      rw [hsplit, hfalse_part .e12]
      by_cases hg1 : gL = 1
      · simp only [hg1, ↓reduceIte]
        have ht := htrue_lin .e12 0 1 0 delta 0 (fun m => by
          cases m <;> simp [hg1, tl3Step, tl3Loops])
        rw [ht]; ring
      · have hg0 : gL = 0 := by omega
        simp only [hg1, ↓reduceIte]
        have ht := htrue_lin .e12 0 0 0 0 0 (fun m => by
          cases m <;> simp [hg0, tl3Step])
        rw [ht]; ring
    have hd21 : tl3Coeff (L + 1) gen sgn .e21 =
        if gL = 0 then c21 * a + (c2 + c21 * delta) * b else c21 * a := by
      dsimp only [tl3Coeff]
      rw [hsplit, hfalse_part .e21]
      by_cases hg0 : gL = 0
      · simp only [hg0, ↓reduceIte]
        have ht := htrue_lin .e21 0 0 1 0 delta (fun m => by
          cases m <;> simp [hg0, tl3Step, tl3Loops])
        rw [ht]; ring
      · have hg1 : gL = 1 := by omega
        simp only [hg0, ↓reduceIte]
        have ht := htrue_lin .e21 0 0 0 0 0 (fun m => by
          cases m <;> simp [hg1, tl3Step])
        rw [ht]; ring
    have hwr : writheFn sgn = writheFn sgn' + (if sgL then 1 else -1) := by
      unfold writheFn
      rw [Fin.sum_univ_castSucc]
    constructor
    · rw [hd0]; dsimp only [c0, a]; rw [ih0, hwr, T_mul_T]
    · rw [hd0, hd1, hd2, hd12, hd21]
      have hstep := psiMat_step c0 c1 c2 c12 c21 gL sgL
      dsimp only at hstep
      rw [hstep, ihM]
      dsimp only [burauFn]
      rw [lift4Mat_mul, Matrix.smul_mul, smul_smul, hwr]
      have hcomm : (T (if sgL then 1 else -1) : LP) * T (writheFn sgn') =
          T (writheFn sgn' + if sgL then 1 else -1) := by
        rw [mul_comm, T_mul_T]
      rw [hcomm]

lemma trace_psiMat (c0 c1 c2 c12 c21 : LP) :
    Matrix.trace (psiMat c0 c1 c2 c12 c21) =
      2 * c0 + (c1 + c2) * delta + (c12 + c21) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, psiMat,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

lemma trace_lift4Mat (M : Matrix (Fin 2) (Fin 2) LP) :
    Matrix.trace (lift4Mat M) = lift4 (Matrix.trace M) := by
  simp only [Matrix.trace, Matrix.diag, lift4Mat, Matrix.of_apply, Fin.sum_univ_two, map_add]

lemma bracket_two_eq (w : Word 2) :
    bracket w = T (writheFn (fun k => (w.get k).2)) *
      (lift4 (T 1 + T (-1)) + lift4 (Matrix.trace (burauWord w))) := by
  let gen : Fin w.length → Fin 2 := fun k => (w.get k).1
  let sgn : Fin w.length → Bool := fun k => (w.get k).2
  let c0 := tl3Coeff w.length gen sgn .id
  let c1 := tl3Coeff w.length gen sgn .e1
  let c2 := tl3Coeff w.length gen sgn .e2
  let c12 := tl3Coeff w.length gen sgn .e12
  let c21 := tl3Coeff w.length gen sgn .e21
  have hbr : bracket w = c0 * delta ^ 2 + (c1 + c2) * delta + (c12 + c21) := by
    unfold bracket
    dsimp only [c0, c1, c2, c12, c21, tl3Coeff]
    simp only [add_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    rw [card_stateGraph_two w s]
    cases hm : (evalTL3State gen s).1 <;>
      simp only [tl3Close, reduceCtorEq, ↓reduceIte, zero_mul, add_zero, zero_add]
    · have hexp : (evalTL3State gen s).2 + 3 - 1 = (evalTL3State gen s).2 + 2 := by omega
      change T _ * delta ^ ((evalTL3State gen s).2 + 3 - 1) = _
      rw [hexp, pow_add]; ring
    · have hexp : (evalTL3State gen s).2 + 2 - 1 = (evalTL3State gen s).2 + 1 := by omega
      change T _ * delta ^ ((evalTL3State gen s).2 + 2 - 1) = _
      rw [hexp, pow_succ]; ring
    · have hexp : (evalTL3State gen s).2 + 2 - 1 = (evalTL3State gen s).2 + 1 := by omega
      change T _ * delta ^ ((evalTL3State gen s).2 + 2 - 1) = _
      rw [hexp, pow_succ]; ring
    · have hexp : (evalTL3State gen s).2 + 1 - 1 = (evalTL3State gen s).2 := by omega
      change T _ * delta ^ ((evalTL3State gen s).2 + 1 - 1) = _
      rw [hexp]
    · have hexp : (evalTL3State gen s).2 + 1 - 1 = (evalTL3State gen s).2 := by omega
      change T _ * delta ^ ((evalTL3State gen s).2 + 1 - 1) = _
      rw [hexp]
  have hdel2 : delta ^ 2 - 2 = lift4 (T 1 + T (-1)) := by
    unfold delta
    rw [map_add, lift4_T, lift4_T]
    calc (-T 2 - T (-2)) ^ 2 - (2 : LP)
        = T 2 * T 2 + 2 * (T 2 * T (-2)) + T (-2) * T (-2) - 2 := by ring
      _ = T 4 + 2 * T 0 + T (-4) - 2 := by rw [T_mul_T, T_mul_T, T_mul_T]; norm_num
      _ = T (4 * 1) + T (4 * (-1)) := by rw [T_zero]; norm_num; ring
  obtain ⟨h0, hM⟩ := tl3Coeff_rec w.length gen sgn
  have htr : Matrix.trace (psiMat c0 c1 c2 c12 c21) =
      T (writheFn sgn) * lift4 (Matrix.trace (burauWord w)) := by
    rw [hM, Matrix.trace_smul, smul_eq_mul, trace_lift4Mat, burauFn_eq_burauWord w]
  calc bracket w
      = c0 * (delta ^ 2 - 2) + Matrix.trace (psiMat c0 c1 c2 c12 c21) := by
          rw [hbr, trace_psiMat]; ring
    _ = T (writheFn sgn) * lift4 (T 1 + T (-1)) +
          T (writheFn sgn) * lift4 (Matrix.trace (burauWord w)) := by
          rw [htr, hdel2]; dsimp only [c0]; rw [h0]
    _ = T (writheFn sgn) * (lift4 (T 1 + T (-1)) + lift4 (Matrix.trace (burauWord w))) := by ring

def writheWord {n : ℕ} (w : Word n) : ℤ :=
  ∑ k : Fin w.length, if (w.get k).2 then 1 else -1

def wordPerm (w : Word 2) : Equiv.Perm (Fin 3) :=
  (w.map (fun c => Equiv.swap c.1.castSucc c.1.succ)).prod

lemma perm_zpow_fix {α : Type*} (σ : Equiv.Perm α) (x : α) (hx : σ x = x) :
    ∀ k : ℤ, (σ ^ k) x = x := by
  have hxinv : σ⁻¹ x = x := by
    have := congrArg (fun y => σ⁻¹ y) hx
    simpa using this.symm
  intro k
  induction k using Int.induction_on with
  | zero => simp
  | succ i ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hx, ih]
  | pred i ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hxinv, ih]

lemma sign_eq_one_of_no_fix (σ : Equiv.Perm (Fin 3))
    (h0 : σ 0 ≠ 0) (h1 : σ 1 ≠ 1) (h2 : σ 2 ≠ 2) :
    Equiv.Perm.sign σ = 1 := by
  have h0_cases : σ 0 = 1 ∨ σ 0 = 2 := by
    generalize hv : σ 0 = v
    fin_cases v
    · exact absurd hv h0
    · left; rfl
    · right; rfl
  rcases h0_cases with h01 | h02
  · have h12 : σ 1 = 2 := by
      generalize hv1 : σ 1 = v1
      fin_cases v1
      · exfalso
        have h2v : σ 2 = 2 := by
          generalize hv2 : σ 2 = v2
          fin_cases v2
          · exact absurd (σ.injective (hv2.trans hv1.symm)) (by decide)
          · exact absurd (σ.injective (hv2.trans h01.symm)) (by decide)
          · rfl
        exact h2 h2v
      · exact absurd hv1 h1
      · rfl
    have h20 : σ 2 = 0 := by
      generalize hv2 : σ 2 = v2
      fin_cases v2
      · rfl
      · exact absurd (σ.injective (hv2.trans h01.symm)) (by decide)
      · exact absurd (σ.injective (hv2.trans h12.symm)) (by decide)
    have hσ : σ = Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 := by
      apply Equiv.ext; intro x
      fin_cases x
      · exact h01.trans (by decide)
      · exact h12.trans (by decide)
      · exact h20.trans (by decide)
    rw [hσ, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide
  · have h10 : σ 1 = 0 := by
      generalize hv1 : σ 1 = v1
      fin_cases v1
      · rfl
      · exact absurd hv1 h1
      · exact absurd (σ.injective (hv1.trans h02.symm)) (by decide)
    have h21 : σ 2 = 1 := by
      generalize hv2 : σ 2 = v2
      fin_cases v2
      · exact absurd (σ.injective (hv2.trans h10.symm)) (by decide)
      · rfl
      · exact absurd (σ.injective (hv2.trans h02.symm)) (by decide)
    have hσ : σ = Equiv.swap (0 : Fin 3) 2 * Equiv.swap 1 2 := by
      apply Equiv.ext; intro x
      fin_cases x
      · exact h02.trans (by decide)
      · exact h10.trans (by decide)
      · exact h21.trans (by decide)
    rw [hσ, map_mul, Equiv.Perm.sign_swap (by decide), Equiv.Perm.sign_swap (by decide)]
    decide

lemma sign_wordPerm (w : Word 2) : Equiv.Perm.sign (wordPerm w) = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => simp [wordPerm]
  | cons c rest ih =>
    simp only [wordPerm, List.map_cons, List.prod_cons, List.length_cons, map_mul]
    have hne : c.1.castSucc ≠ c.1.succ := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    rw [Equiv.Perm.sign_swap hne]
    change (-1 : ℤˣ) * Equiv.Perm.sign (wordPerm rest) = (-1 : ℤˣ) ^ (rest.length + 1)
    rw [ih, pow_succ']

lemma even_length_of_closesToKnot_two {w : Word 2} (hknot : closesToKnot w) : Even w.length := by
  have hnofix : ∀ x : Fin 3, wordPerm w x ≠ x := by
    intro x hx
    let y : Fin 3 := if x = 0 then 1 else 0
    have hxy : x ≠ y := by
      dsimp [y]
      split_ifs with h
      · rw [h]; decide
      · exact h
    obtain ⟨k, hk⟩ := hknot x y
    change ((wordPerm w) ^ k) x = y at hk
    rw [perm_zpow_fix (wordPerm w) x hx k] at hk
    exact hxy hk
  have hsign : Equiv.Perm.sign (wordPerm w) = 1 :=
    sign_eq_one_of_no_fix (wordPerm w) (hnofix 0) (hnofix 1) (hnofix 2)
  rw [sign_wordPerm w] at hsign
  by_contra hodd
  have ho : Odd w.length := Nat.not_even_iff_odd.mp hodd
  rcases ho with ⟨m, hm⟩
  rw [hm, pow_add, pow_mul] at hsign
  have hsq : (-1 : ℤˣ) ^ 2 = 1 := by decide
  rw [hsq, one_pow, one_mul, pow_one] at hsign
  exact absurd hsign (by decide)

lemma writheWord_mod_two {n : ℕ} (w : Word n) :
    writheWord w % 2 = (w.length : ℤ) % 2 := by
  induction w with
  | nil => simp [writheWord]
  | cons c rest ih =>
    rcases c with ⟨c1, c2⟩
    unfold writheWord at ih ⊢
    change (∑ k : Fin (rest.length + 1), if (((c1, c2) :: rest).get k).2 then (1 : ℤ) else -1) % 2 = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, List.length_cons]
    have ih' : (∑ i : Fin rest.length, if rest[i.val].2 then (1 : ℤ) else -1) % 2 =
        (rest.length : ℤ) % 2 := by simpa [List.get_eq_getElem] using ih
    cases c2 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> push_cast <;> omega

lemma even_writheWord_of_closesToKnot_two {w : Word 2} (hknot : closesToKnot w) :
    Even (writheWord w) := by
  rcases even_length_of_closesToKnot_two hknot with ⟨m, hm⟩
  have hmod := writheWord_mod_two w
  rw [hm] at hmod
  rw [Int.even_iff]
  push_cast at hmod
  omega

lemma jones_two_eq_one_imp (w : Word 2) (hknot : closesToKnot w) (hj : jones w = 1) :
    T (-(writheWord w / 2)) * (T 1 + T (-1) + Matrix.trace (burauWord w)) = 1 := by
  have hev := even_writheWord_of_closesToKnot_two hknot
  let m : ℤ := writheWord w / 2
  have hwm : writheWord w = 2 * m := by
    rw [Int.even_iff] at hev
    dsimp [m]; omega
  have hj_exp : jones w = lift4 (T (-m) * (T 1 + T (-1) + Matrix.trace (burauWord w))) := by
    unfold jones
    have hwr_eq : (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) = writheWord w := rfl
    have hfn_eq : writheFn (fun k => (w.get k).2) = writheWord w := rfl
    rw [hwr_eq, bracket_two_eq w, hfn_eq]
    simp only [hev, ↓reduceIte, C_one', one_mul]
    rw [map_mul, lift4_T, hwm]
    have hadd : lift4 (T 1 + T (-1)) + lift4 (Matrix.trace (burauWord w)) =
        lift4 (T 1 + T (-1) + Matrix.trace (burauWord w)) := (map_add lift4 _ _).symm
    rw [hadd]
    have hT1 : T (-3 * (2 * m)) * (T (2 * m) *
        lift4 (T 1 + T (-1) + Matrix.trace (burauWord w))) =
        (T (-3 * (2 * m)) * T (2 * m)) *
          lift4 (T 1 + T (-1) + Matrix.trace (burauWord w)) := by ring
    rw [hT1, T_mul_T]
    have hexp : -3 * (2 * m) + 2 * m = 4 * (-m) := by ring
    rw [hexp]
  apply lift4_injective
  rw [← hj_exp, hj, map_one]

-- ============================================================================
-- SECTION 5: Murasugi 3-braid conjugacy reduction & 4-case analysis
-- ============================================================================

abbrev s1  : Fin 2 × Bool := (0, true)
abbrev s1i : Fin 2 × Bool := (0, false)
abbrev s2  : Fin 2 × Bool := (1, true)
abbrev s2i : Fin 2 × Bool := (1, false)

inductive WordStep : Word 2 → Word 2 → Prop
  | cancel (p q : Word 2) (i : Fin 2) (s : Bool) :
      WordStep (p ++ [(i, s), (i, !s)] ++ q) (p ++ q)
  | braid (p q : Word 2) :
      WordStep (p ++ [s1, s2, s1] ++ q) (p ++ [s2, s1, s2] ++ q)

abbrev WordEq := Relation.EqvGen WordStep

inductive BraidStep : Word 2 → Word 2 → Prop
  | word (u v : Word 2) (h : WordStep u v) : BraidStep u v
  | rotate (u : Word 2) (c : Fin 2 × Bool) : BraidStep (c :: u) (u ++ [c])

abbrev BraidEq := Relation.EqvGen BraidStep

lemma wordEq_to_braidEq {u v : Word 2} (h : WordEq u v) : BraidEq u v := by
  induction h with
  | rel x y hxy => exact Relation.EqvGen.rel _ _ (BraidStep.word x y hxy)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma braidEq_to_markov {u v : Word 2} (h : BraidEq u v) :
    Relation.EqvGen MarkovMove ⟨2, u⟩ ⟨2, v⟩ := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | word _ _ hw =>
      cases hw with
      | cancel p q i s => exact Relation.EqvGen.rel _ _ (MarkovMove.cancel 2 p q i s)
      | braid p q => exact Relation.EqvGen.rel _ _ (MarkovMove.braidRelation 2 p q 0 1 rfl)
    | rotate u c => exact Relation.EqvGen.rel _ _ (MarkovMove.rotate 2 u c)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma wordEq_append_left (p : Word 2) {u v : Word 2} (h : WordEq u v) :
    WordEq (p ++ u) (p ++ v) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | cancel a b i s =>
      have h1 : p ++ (a ++ [(i, s), (i, !s)] ++ b) = (p ++ a) ++ [(i, s), (i, !s)] ++ b := by
        simp [List.append_assoc]
      have h2 : p ++ (a ++ b) = (p ++ a) ++ b := by simp [List.append_assoc]
      rw [h1, h2]
      exact Relation.EqvGen.rel _ _ (WordStep.cancel (p ++ a) b i s)
    | braid a b =>
      have h1 : p ++ (a ++ [s1, s2, s1] ++ b) = (p ++ a) ++ [s1, s2, s1] ++ b := by
        simp [List.append_assoc]
      have h2 : p ++ (a ++ [s2, s1, s2] ++ b) = (p ++ a) ++ [s2, s1, s2] ++ b := by
        simp [List.append_assoc]
      rw [h1, h2]
      exact Relation.EqvGen.rel _ _ (WordStep.braid (p ++ a) b)
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma wordEq_append_right (q : Word 2) {u v : Word 2} (h : WordEq u v) :
    WordEq (u ++ q) (v ++ q) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | cancel a b i s =>
      have h1 : (a ++ [(i, s), (i, !s)] ++ b) ++ q = a ++ [(i, s), (i, !s)] ++ (b ++ q) := by
        simp [List.append_assoc]
      have h2 : (a ++ b) ++ q = a ++ (b ++ q) := by simp [List.append_assoc]
      rw [h1, h2]
      exact Relation.EqvGen.rel _ _ (WordStep.cancel a (b ++ q) i s)
    | braid a b =>
      have h1 : (a ++ [s1, s2, s1] ++ b) ++ q = a ++ [s1, s2, s1] ++ (b ++ q) := by
        simp [List.append_assoc]
      have h2 : (a ++ [s2, s1, s2] ++ b) ++ q = a ++ [s2, s1, s2] ++ (b ++ q) := by
        simp [List.append_assoc]
      rw [h1, h2]
      exact Relation.EqvGen.rel _ _ (WordStep.braid a (b ++ q))
  | refl x => exact Relation.EqvGen.refl _
  | symm x y _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans x y z _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

lemma wordEq_append {u1 v1 u2 v2 : Word 2} (h1 : WordEq u1 v1) (h2 : WordEq u2 v2) :
    WordEq (u1 ++ u2) (v1 ++ v2) :=
  Relation.EqvGen.trans _ _ _ (wordEq_append_right u2 h1) (wordEq_append_left v1 h2)

lemma braidEq_append_comm : ∀ u v : Word 2, BraidEq (u ++ v) (v ++ u)
  | [], v => by simp; exact Relation.EqvGen.refl _
  | c :: u, v => by
    simp only [List.cons_append]
    have h1 : BraidEq (c :: (u ++ v)) ((u ++ v) ++ [c]) :=
      Relation.EqvGen.rel _ _ (BraidStep.rotate (u ++ v) c)
    rw [List.append_assoc] at h1
    have h2 : BraidEq (u ++ (v ++ [c])) ((v ++ [c]) ++ u) := braidEq_append_comm u (v ++ [c])
    rw [List.append_assoc] at h2
    exact Relation.EqvGen.trans _ _ _ h1 h2

def invChar (c : Fin 2 × Bool) : Fin 2 × Bool := (c.1, !c.2)

def invWord : Word 2 → Word 2
  | [] => []
  | c :: rest => invWord rest ++ [invChar c]

lemma wordEq_inv_right : ∀ u : Word 2, WordEq (u ++ invWord u) []
  | [] => Relation.EqvGen.refl _
  | c :: rest => by
    simp only [invWord, List.cons_append]
    have h1 : WordEq (c :: (rest ++ (invWord rest ++ [invChar c])))
        (c :: ((rest ++ invWord rest) ++ [invChar c])) := by
      rw [List.append_assoc]; exact Relation.EqvGen.refl _
    have h2 : WordEq (c :: ((rest ++ invWord rest) ++ [invChar c]))
        (c :: ([] ++ [invChar c])) :=
      wordEq_append_left [c] (wordEq_append_right [invChar c] (wordEq_inv_right rest))
    have h3 : WordEq [c, invChar c] [] := by
      have hc := WordStep.cancel [] [] c.1 c.2
      simpa [invChar] using Relation.EqvGen.rel _ _ hc
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)

lemma wordEq_inv_left : ∀ u : Word 2, WordEq (invWord u ++ u) []
  | [] => Relation.EqvGen.refl _
  | c :: rest => by
    simp only [invWord, List.append_assoc, List.singleton_append]
    have h1 : WordEq ([invChar c, c]) [] := by
      have hc := WordStep.cancel [] [] c.1 (!c.2)
      simpa [invChar, Bool.not_not] using Relation.EqvGen.rel _ _ hc
    have h2 : WordEq (invWord rest ++ ([invChar c, c] ++ rest)) (invWord rest ++ ([] ++ rest)) :=
      wordEq_append_left (invWord rest) (wordEq_append_right rest h1)
    have h3 : WordEq (invWord rest ++ (invChar c :: c :: rest)) (invWord rest ++ rest) := by
      simpa using h2
    exact Relation.EqvGen.trans _ _ _ h3 (wordEq_inv_left rest)

lemma braidEq_conj (g u : Word 2) : BraidEq (g ++ u ++ invWord g) u := by
  have h1 : BraidEq ((g ++ u) ++ invWord g) (invWord g ++ (g ++ u)) :=
    braidEq_append_comm (g ++ u) (invWord g)
  have h2 : WordEq (invWord g ++ (g ++ u)) ((invWord g ++ g) ++ u) := by
    rw [List.append_assoc]; exact Relation.EqvGen.refl _
  have h3 : WordEq ((invWord g ++ g) ++ u) ([] ++ u) :=
    wordEq_append_right u (wordEq_inv_left g)
  exact Relation.EqvGen.trans _ _ _ h1
    (wordEq_to_braidEq (Relation.EqvGen.trans _ _ _ h2 (by simpa using h3)))

-- Invariance of writheWord, burauWord trace, and closesToKnot under BraidEq
def writheList : Word 2 → ℤ
  | [] => 0
  | c :: rest => (if c.2 then 1 else -1) + writheList rest

lemma writheList_append (u v : Word 2) : writheList (u ++ v) = writheList u + writheList v := by
  induction u with
  | nil => simp [writheList]
  | cons c rest ih => simp [writheList, ih]; ring

lemma writheWord_eq_writheList (w : Word 2) : writheWord w = writheList w := by
  induction w with
  | nil => simp [writheWord, writheList]
  | cons c rest ih =>
    unfold writheWord at ih ⊢
    change (∑ k : Fin (rest.length + 1), if ((c :: rest).get k).2 then (1 : ℤ) else -1) = _
    rw [Fin.sum_univ_succ]
    simp only [List.get_eq_getElem, Fin.val_zero, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, writheList]
    have ih' : (∑ i : Fin rest.length, if rest[i.val].2 then (1 : ℤ) else -1) = writheList rest := by
      simpa [List.get_eq_getElem] using ih
    rw [ih']; rfl

lemma braidEq_writhe {u v : Word 2} (h : BraidEq u v) : writheWord u = writheWord v := by
  rw [writheWord_eq_writheList, writheWord_eq_writheList]
  induction h with
  | rel x y hxy =>
    cases hxy with
    | word _ _ hw =>
      cases hw with
      | cancel p q i s =>
        simp only [writheList_append, writheList]
        cases s <;> simp
      | braid p q =>
        simp only [writheList_append, writheList]
    | rotate u c =>
      simp only [writheList_append, writheList]; ring
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma burauGen_cancel (i : Fin 2) (s : Bool) :
    burauGen (i, s) * burauGen (i, !s) = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
  fin_cases i <;> cases s <;> fin_cases r <;> fin_cases c <;>
    (simp only [burauGen, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, Bool.not_true, Bool.not_false,
      h01, h10, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_neg, neg_zero];
     (try simp only [T_mul_T]);
     (try norm_num))

lemma burauGen_braid :
    burauGen s1 * burauGen s2 * burauGen s1 = burauGen s2 * burauGen s1 * burauGen s2 := by
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;>
    (simp only [burauGen, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one,
      mul_zero, add_zero, zero_add, mul_one, one_mul, mul_neg];
     (try simp only [T_mul_T]);
     (try norm_num))

lemma wordEq_burau {u v : Word 2} (h : WordEq u v) : burauWord u = burauWord v := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | cancel p q i s =>
      simp only [burauWord_append, burauWord, Matrix.mul_one, ← Matrix.mul_assoc]
      rw [Matrix.mul_assoc (burauWord p) (burauGen (i, s)) (burauGen (i, !s)),
          burauGen_cancel i s, Matrix.mul_one]
    | braid p q =>
      simp only [burauWord_append, burauWord, Matrix.mul_one, ← Matrix.mul_assoc]
      have hbr : burauWord p * burauGen s1 * burauGen s2 * burauGen s1 =
          burauWord p * (burauGen s1 * burauGen s2 * burauGen s1) := by
        simp only [Matrix.mul_assoc]
      have hbr' : burauWord p * burauGen s2 * burauGen s1 * burauGen s2 =
          burauWord p * (burauGen s2 * burauGen s1 * burauGen s2) := by
        simp only [Matrix.mul_assoc]
      rw [hbr, burauGen_braid, ← hbr']
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma braidEq_burau_trace {u v : Word 2} (h : BraidEq u v) :
    Matrix.trace (burauWord u) = Matrix.trace (burauWord v) := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | word _ _ hw => rw [wordEq_burau (Relation.EqvGen.rel _ _ hw)]
    | rotate u c =>
      rw [burauWord_append]
      simp only [burauWord, Matrix.mul_one]
      exact Matrix.trace_mul_comm (burauGen c) (burauWord u)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma wordPerm_append (u v : Word 2) : wordPerm (u ++ v) = wordPerm u * wordPerm v := by
  simp [wordPerm, List.map_append, List.prod_append]

lemma wordEq_perm {u v : Word 2} (h : WordEq u v) : wordPerm u = wordPerm v := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | cancel p q i s =>
      rw [wordPerm_append, wordPerm_append, wordPerm_append]
      have hc : wordPerm [(i, s), (i, !s)] = 1 := by
        simp [wordPerm, Equiv.swap_mul_self]
      rw [hc, mul_one]
    | braid p q =>
      simp only [wordPerm_append]
      have hb : wordPerm [s1, s2, s1] = wordPerm [s2, s1, s2] := by
        ext x; fin_cases x <;> decide
      rw [hb]
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

lemma braidEq_closesToKnot {u v : Word 2} (h : BraidEq u v) :
    closesToKnot u ↔ closesToKnot v := by
  induction h with
  | rel x y hxy =>
    cases hxy with
    | word _ _ hw =>
      have hp := wordEq_perm (Relation.EqvGen.rel _ _ hw)
      simp only [closesToKnot]
      change (∀ i j, ∃ k : ℤ, (wordPerm x ^ k) i = j) ↔ (∀ i j, ∃ k : ℤ, (wordPerm y ^ k) i = j)
      rw [hp]
    | rotate u c =>
      let g : Equiv.Perm (Fin 3) := Equiv.swap c.1.castSucc c.1.succ
      have h1 : wordPerm (c :: u) = g * wordPerm u := by simp [wordPerm, g]
      have h2 : wordPerm (u ++ [c]) = wordPerm u * g := by simp [wordPerm, g]
      have hconj : wordPerm (u ++ [c]) = g⁻¹ * wordPerm (c :: u) * g := by
        rw [h1, h2]; group
      have hcz : ∀ (a b : Equiv.Perm (Fin 3)) (k : ℤ), (a⁻¹ * b * a) ^ k = a⁻¹ * b ^ k * a :=
        fun a b k => by
          have hc : (a⁻¹ * b * (a⁻¹)⁻¹) ^ k = a⁻¹ * b ^ k * (a⁻¹)⁻¹ := conj_zpow
          simpa using hc
      simp only [closesToKnot]
      change (∀ i j, ∃ k : ℤ, (wordPerm (c :: u) ^ k) i = j) ↔
        (∀ i j, ∃ k : ℤ, (wordPerm (u ++ [c]) ^ k) i = j)
      rw [hconj]
      constructor
      · intro hu i j
        obtain ⟨k, hk⟩ := hu (g i) (g j)
        refine ⟨k, ?_⟩
        rw [hcz, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hk]
        simp
      · intro hv i j
        obtain ⟨k, hk⟩ := hv (g⁻¹ i) (g⁻¹ j)
        refine ⟨k, ?_⟩
        rw [hcz, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hk
        have happly := congrArg g hk
        simpa using happly
  | refl _ => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

-- Fundamental Garside element Delta, flipChar, deltaPow
def Delta : Word 2 := [s1, s2, s1]
def DeltaInv : Word 2 := [s1i, s2i, s1i]

def flipChar (c : Fin 2 × Bool) : Fin 2 × Bool :=
  (⟨1 - c.1.val, by omega⟩, c.2)

lemma flipChar_flipChar (c : Fin 2 × Bool) : flipChar (flipChar c) = c := by
  rcases c with ⟨i, s⟩
  fin_cases i <;> cases s <;> rfl

def flipPow (d : ℤ) (c : Fin 2 × Bool) : Fin 2 × Bool :=
  if d % 2 = 0 then c else flipChar c

lemma flipPow_zero (c : Fin 2 × Bool) : flipPow 0 c = c := rfl

lemma flipPow_add_one (d : ℤ) (c : Fin 2 × Bool) :
    flipPow (d + 1) c = flipPow d (flipChar c) := by
  unfold flipPow
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hd with hd | hd
  · have h1 : (d + 1) % 2 = 1 := by omega
    simp [hd, h1]
  · have h1 : (d + 1) % 2 = 0 := by omega
    simp [hd, h1, flipChar_flipChar]

lemma flipPow_sub_one (d : ℤ) (c : Fin 2 × Bool) :
    flipPow (d - 1) c = flipPow d (flipChar c) := by
  unfold flipPow
  have hd : d % 2 = 0 ∨ d % 2 = 1 := by omega
  rcases hd with hd | hd
  · have h1 : (d - 1) % 2 = 1 := by omega
    simp [hd, h1]
  · have h1 : (d - 1) % 2 = 0 := by omega
    simp [hd, h1, flipChar_flipChar]

lemma flipPow_two_mul (k : ℤ) : flipPow (2 * k) = id := by
  funext c
  have h : (2 * k) % 2 = 0 := by omega
  simp [flipPow, h]

def deltaPow (d : ℤ) : Word 2 :=
  if 0 ≤ d then (List.replicate d.toNat Delta).flatten
  else (List.replicate (-d).toNat DeltaInv).flatten

lemma wordEq_Delta_DeltaInv : WordEq (Delta ++ DeltaInv) [] := wordEq_inv_right Delta
lemma wordEq_DeltaInv_Delta : WordEq (DeltaInv ++ Delta) [] := wordEq_inv_left Delta

lemma wordEq_Delta_alt : WordEq Delta [s2, s1, s2] :=
  Relation.EqvGen.rel _ _ (WordStep.braid [] [])

lemma wordEq_DeltaInv_alt : WordEq DeltaInv [s2i, s1i, s2i] := by
  have hinv_alt : invWord [s2, s1, s2] = [s2i, s1i, s2i] := rfl
  have h1 : WordEq DeltaInv (DeltaInv ++ ([s2, s1, s2] ++ [s2i, s1i, s2i])) := by
    have hr := Relation.EqvGen.symm _ _ (wordEq_inv_right [s2, s1, s2])
    simpa [hinv_alt] using wordEq_append_left DeltaInv hr
  have h2 : WordEq (DeltaInv ++ ([s2, s1, s2] ++ [s2i, s1i, s2i]))
      (DeltaInv ++ (Delta ++ [s2i, s1i, s2i])) :=
    wordEq_append_left DeltaInv (wordEq_append_right [s2i, s1i, s2i]
      (Relation.EqvGen.symm _ _ wordEq_Delta_alt))
  have h3 : WordEq (DeltaInv ++ (Delta ++ [s2i, s1i, s2i])) [s2i, s1i, s2i] := by
    rw [← List.append_assoc]
    simpa using wordEq_append_right [s2i, s1i, s2i] wordEq_DeltaInv_Delta
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)

lemma wordEq_Delta_comm (c : Fin 2 × Bool) : WordEq (Delta ++ [c]) (flipChar c :: Delta) := by
  rcases c with ⟨i, s⟩
  fin_cases i <;> cases s
  · -- s1i: [s1, s2, s1, s1i] ~ [s1, s2] ~ [s2i, s2, s1, s2] ~ [s2i, s1, s2, s1]
    have h1 : WordEq (Delta ++ [s1i]) [s1, s2] :=
      Relation.EqvGen.rel _ _ (WordStep.cancel [s1, s2] [] 0 true)
    have h2 : WordEq [s1, s2] ([s2i, s2] ++ [s1, s2]) :=
      Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.cancel [] [s1, s2] 1 false))
    have h3 : WordEq ([s2i, s2] ++ [s1, s2]) (s2i :: Delta) :=
      Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.braid [s2i] []))
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
  · -- s1: [s1, s2, s1, s1] ~ [s2, s1, s2, s1]
    exact Relation.EqvGen.rel _ _ (WordStep.braid [] [s1])
  · -- s2i: [s1, s2, s1, s2i] ~ [s2, s1, s2, s2i] ~ [s2, s1] ~ [s1i, s1, s2, s1]
    have h1 : WordEq (Delta ++ [s2i]) [s2, s1, s2, s2i] :=
      Relation.EqvGen.rel _ _ (WordStep.braid [] [s2i])
    have h2 : WordEq [s2, s1, s2, s2i] [s2, s1] :=
      Relation.EqvGen.rel _ _ (WordStep.cancel [s2, s1] [] 1 true)
    have h3 : WordEq [s2, s1] (s1i :: Delta) :=
      Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.cancel [] [s2, s1] 0 false))
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)
  · -- s2: [s1, s2, s1, s2] ~ [s1, s1, s2, s1]
    exact Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.braid [s1] []))

lemma wordEq_DeltaInv_comm (c : Fin 2 × Bool) :
    WordEq (DeltaInv ++ [c]) (flipChar c :: DeltaInv) := by
  have h0 := wordEq_Delta_comm (flipChar c)
  rw [flipChar_flipChar] at h0
  have h1 : WordEq (DeltaInv ++ [c]) (DeltaInv ++ ([c] ++ (Delta ++ DeltaInv))) := by
    have hr := Relation.EqvGen.symm _ _ wordEq_Delta_DeltaInv
    simpa using wordEq_append_left (DeltaInv ++ [c]) hr
  have h2 : WordEq (DeltaInv ++ ([c] ++ (Delta ++ DeltaInv)))
      (DeltaInv ++ ((Delta ++ [flipChar c]) ++ DeltaInv)) := by
    have hassoc : [c] ++ (Delta ++ DeltaInv) = (c :: Delta) ++ DeltaInv := rfl
    rw [hassoc]
    exact wordEq_append_left DeltaInv (wordEq_append_right DeltaInv (Relation.EqvGen.symm _ _ h0))
  have h3 : WordEq (DeltaInv ++ ((Delta ++ [flipChar c]) ++ DeltaInv))
      (flipChar c :: DeltaInv) := by
    have hassoc : DeltaInv ++ ((Delta ++ [flipChar c]) ++ DeltaInv) =
        (DeltaInv ++ Delta) ++ (flipChar c :: DeltaInv) := by simp [List.append_assoc]
    rw [hassoc]
    simpa using wordEq_append_right (flipChar c :: DeltaInv) wordEq_DeltaInv_Delta
  exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)

lemma wordEq_exch_s1_s2 : WordEq [s1, s2] (Delta ++ [s1i]) :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.cancel [s1, s2] [] 0 true))

lemma wordEq_exch_s2_s1 : WordEq [s2, s1] (Delta ++ [s2i]) := by
  have h1 : WordEq [s2, s1] [s2, s1, s2, s2i] :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.cancel [s2, s1] [] 1 true))
  have h2 : WordEq [s2, s1, s2, s2i] (Delta ++ [s2i]) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.braid [] [s2i]))
  exact Relation.EqvGen.trans _ _ _ h1 h2

lemma wordEq_exch_s1i_s2i : WordEq [s1i, s2i] (DeltaInv ++ [s1]) :=
  Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.cancel [s1i, s2i] [] 0 false))

lemma wordEq_exch_s2i_s1i : WordEq [s2i, s1i] (DeltaInv ++ [s2]) := by
  have h1 : WordEq [s2i, s1i] [s2i, s1i, s2i, s2] :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (WordStep.cancel [s2i, s1i] [] 1 false))
  have h2 : WordEq [s2i, s1i, s2i, s2] (DeltaInv ++ [s2]) :=
    wordEq_append_right [s2] (Relation.EqvGen.symm _ _ wordEq_DeltaInv_alt)
  exact Relation.EqvGen.trans _ _ _ h1 h2

lemma replicate_flatten_succ_right {α : Type*} (k : ℕ) (x : List α) :
    (List.replicate (k + 1) x).flatten = (List.replicate k x).flatten ++ x := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc (List.replicate (k + 1 + 1) x).flatten
        = x ++ (List.replicate (k + 1) x).flatten := by rw [List.replicate_succ, List.flatten_cons]
      _ = x ++ ((List.replicate k x).flatten ++ x) := by rw [ih]
      _ = (x ++ (List.replicate k x).flatten) ++ x := by rw [List.append_assoc]
      _ = (List.replicate (k + 1) x).flatten ++ x := by rw [List.replicate_succ, List.flatten_cons]

lemma wordEq_deltaPow_add_one (d : ℤ) : WordEq (deltaPow d ++ Delta) (deltaPow (d + 1)) := by
  by_cases hd : 0 ≤ d
  · have hd1 : 0 ≤ d + 1 := by omega
    have hnat : (d + 1).toNat = d.toNat + 1 := by omega
    simp only [deltaPow, hd, hd1, ↓reduceIte, hnat, replicate_flatten_succ_right]
    exact Relation.EqvGen.refl _
  · let k : ℕ := (-d - 1).toNat
    have hnat : (-d).toNat = k + 1 := by dsimp [k]; omega
    have hdp : deltaPow d = (List.replicate k DeltaInv).flatten ++ DeltaInv := by
      simp only [deltaPow, hd, ↓reduceIte, hnat, replicate_flatten_succ_right]
    rw [hdp, List.append_assoc]
    have hstep : WordEq ((List.replicate k DeltaInv).flatten ++ (DeltaInv ++ Delta))
        ((List.replicate k DeltaInv).flatten ++ []) :=
      wordEq_append_left _ wordEq_DeltaInv_Delta
    rw [List.append_nil] at hstep
    have htarget : (List.replicate k DeltaInv).flatten = deltaPow (d + 1) := by
      by_cases h1 : 0 ≤ d + 1
      · have hk0 : k = 0 := by dsimp [k]; omega
        have hd1 : d + 1 = 0 := by omega
        simp [deltaPow, hk0, hd1]
      · have hk' : (-(d + 1)).toNat = k := by dsimp [k]; omega
        rw [deltaPow, if_neg h1, hk']
    rw [← htarget]
    exact hstep

lemma wordEq_deltaPow_sub_one (d : ℤ) : WordEq (deltaPow d ++ DeltaInv) (deltaPow (d - 1)) := by
  have h1 := wordEq_deltaPow_add_one (d - 1)
  have hdm : d - 1 + 1 = d := by ring
  rw [hdm] at h1
  have h2 := wordEq_append_right DeltaInv (Relation.EqvGen.symm _ _ h1)
  rw [List.append_assoc] at h2
  have h3 : WordEq (deltaPow (d - 1) ++ (Delta ++ DeltaInv)) (deltaPow (d - 1) ++ []) :=
    wordEq_append_left _ wordEq_Delta_DeltaInv
  rw [List.append_nil] at h3
  exact Relation.EqvGen.trans _ _ _ h2 h3

lemma wordEq_deltaPow_add (a b : ℤ) : WordEq (deltaPow a ++ deltaPow b) (deltaPow (a + b)) := by
  induction b using Int.induction_on with
  | zero =>
    simp [deltaPow]; exact Relation.EqvGen.refl _
  | succ i ih =>
    have h1 : WordEq (deltaPow (i + 1)) (deltaPow i ++ Delta) :=
      Relation.EqvGen.symm _ _ (wordEq_deltaPow_add_one i)
    have h2 : WordEq (deltaPow a ++ deltaPow (i + 1)) ((deltaPow a ++ deltaPow i) ++ Delta) := by
      rw [List.append_assoc]; exact wordEq_append_left (deltaPow a) h1
    have h3 : WordEq ((deltaPow a ++ deltaPow i) ++ Delta) (deltaPow (a + i) ++ Delta) :=
      wordEq_append_right Delta ih
    have h4 : WordEq (deltaPow (a + i) ++ Delta) (deltaPow (a + (i + 1))) := by
      have ha : a + i + 1 = a + (i + 1) := by ring
      rw [← ha]; exact wordEq_deltaPow_add_one (a + i)
    exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4)
  | pred i ih =>
    have h1 : WordEq (deltaPow (-i - 1)) (deltaPow (-i) ++ DeltaInv) :=
      Relation.EqvGen.symm _ _ (wordEq_deltaPow_sub_one (-i))
    have h2 : WordEq (deltaPow a ++ deltaPow (-i - 1)) ((deltaPow a ++ deltaPow (-i)) ++ DeltaInv) := by
      rw [List.append_assoc]; exact wordEq_append_left (deltaPow a) h1
    have h3 : WordEq ((deltaPow a ++ deltaPow (-i)) ++ DeltaInv) (deltaPow (a + -i) ++ DeltaInv) :=
      wordEq_append_right DeltaInv ih
    have h4 : WordEq (deltaPow (a + -i) ++ DeltaInv) (deltaPow (a + (-i - 1))) := by
      have ha : a + -i - 1 = a + (-i - 1) := by ring
      rw [← ha]; exact wordEq_deltaPow_sub_one (a + -i)
    exact Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4)

lemma wordEq_deltaPow_comm_char (d : ℤ) (c : Fin 2 × Bool) :
    WordEq (deltaPow d ++ [c]) (flipPow d c :: deltaPow d) := by
  induction d using Int.induction_on generalizing c with
  | zero => simp [deltaPow, flipPow]; exact Relation.EqvGen.refl _
  | succ i ih =>
    have h1 : WordEq (deltaPow (i + 1) ++ [c]) (deltaPow i ++ (Delta ++ [c])) := by
      rw [← List.append_assoc]
      exact wordEq_append_right [c] (Relation.EqvGen.symm _ _ (wordEq_deltaPow_add_one i))
    have h2 : WordEq (deltaPow i ++ (Delta ++ [c])) ((deltaPow i ++ [flipChar c]) ++ Delta) := by
      rw [List.append_assoc]
      exact wordEq_append_left (deltaPow i) (wordEq_Delta_comm c)
    have h3 : WordEq ((deltaPow i ++ [flipChar c]) ++ Delta)
        ((flipPow i (flipChar c) :: deltaPow i) ++ Delta) :=
      wordEq_append_right Delta (ih (flipChar c))
    have h4 : WordEq ((flipPow i (flipChar c) :: deltaPow i) ++ Delta)
        (flipPow (i + 1) c :: deltaPow (i + 1)) := by
      rw [flipPow_add_one]
      exact wordEq_append_left [flipPow i (flipChar c)] (wordEq_deltaPow_add_one i)
    exact Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4))
  | pred i ih =>
    have h1 : WordEq (deltaPow (-i - 1) ++ [c]) (deltaPow (-i) ++ (DeltaInv ++ [c])) := by
      rw [← List.append_assoc]
      exact wordEq_append_right [c] (Relation.EqvGen.symm _ _ (wordEq_deltaPow_sub_one (-i)))
    have h2 : WordEq (deltaPow (-i) ++ (DeltaInv ++ [c]))
        ((deltaPow (-i) ++ [flipChar c]) ++ DeltaInv) := by
      rw [List.append_assoc]
      exact wordEq_append_left (deltaPow (-i)) (wordEq_DeltaInv_comm c)
    have h3 : WordEq ((deltaPow (-i) ++ [flipChar c]) ++ DeltaInv)
        ((flipPow (-i) (flipChar c) :: deltaPow (-i)) ++ DeltaInv) :=
      wordEq_append_right DeltaInv (ih (flipChar c))
    have h4 : WordEq ((flipPow (-i) (flipChar c) :: deltaPow (-i)) ++ DeltaInv)
        (flipPow (-i - 1) c :: deltaPow (-i - 1)) := by
      rw [flipPow_sub_one]
      exact wordEq_append_left [flipPow (-i) (flipChar c)] (wordEq_deltaPow_sub_one (-i))
    exact Relation.EqvGen.trans _ _ _ h1
      (Relation.EqvGen.trans _ _ _ h2 (Relation.EqvGen.trans _ _ _ h3 h4))

lemma wordEq_deltaPow_comm (d : ℤ) : ∀ u : Word 2,
    WordEq (deltaPow d ++ u) (u.map (flipPow d) ++ deltaPow d)
  | [] => by simp; exact Relation.EqvGen.refl _
  | c :: rest => by
    have h1 : WordEq (deltaPow d ++ (c :: rest)) ((deltaPow d ++ [c]) ++ rest) := by
      simp [List.append_assoc]; exact Relation.EqvGen.refl _
    have h2 : WordEq ((deltaPow d ++ [c]) ++ rest)
        ((flipPow d c :: deltaPow d) ++ rest) :=
      wordEq_append_right rest (wordEq_deltaPow_comm_char d c)
    have h3 : WordEq ((flipPow d c :: deltaPow d) ++ rest)
        (flipPow d c :: (rest.map (flipPow d) ++ deltaPow d)) := by
      simp only [List.cons_append]
      exact wordEq_append_left [flipPow d c] (wordEq_deltaPow_comm d rest)
    exact Relation.EqvGen.trans _ _ _ h1 (Relation.EqvGen.trans _ _ _ h2 h3)

-- Values of writheWord, wordPerm, burauWord on deltaPow
lemma writheList_deltaPow (d : ℤ) : writheList (deltaPow d) = 3 * d := by
  have hrep : ∀ (k : ℕ) (x : Word 2), writheList (List.replicate k x).flatten = k * writheList x := by
    intro k x
    induction k with
    | zero => simp [writheList]
    | succ k ih =>
      simp only [List.replicate_succ, List.flatten_cons, writheList_append, ih]
      push_cast; ring
  have hD : writheList Delta = 3 := by rfl
  have hDi : writheList DeltaInv = -3 := by rfl
  by_cases hd : 0 ≤ d
  · simp only [deltaPow, hd, ↓reduceIte, hrep, hD]
    have hcast : ((d.toNat : ℤ)) = d := Int.toNat_of_nonneg hd
    rw [hcast]; ring
  · simp only [deltaPow, hd, ↓reduceIte, hrep, hDi]
    have hcast : (((-d).toNat : ℤ)) = -d := Int.toNat_of_nonneg (by omega)
    rw [hcast]; ring

lemma wordPerm_Delta : wordPerm Delta = Equiv.swap (0 : Fin 3) 2 := by
  ext x; fin_cases x <;> decide

lemma wordPerm_DeltaInv : wordPerm DeltaInv = Equiv.swap (0 : Fin 3) 2 := by
  ext x; fin_cases x <;> decide

lemma wordPerm_deltaPow_even (k : ℤ) : wordPerm (deltaPow (2 * k)) = 1 := by
  have hrep2 : ∀ (m : ℕ) (x : Word 2), wordPerm x = Equiv.swap (0 : Fin 3) 2 →
      wordPerm (List.replicate (2 * m) x).flatten = 1 := by
    intro m x hx
    induction m with
    | zero => simp [wordPerm]
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
          wordPerm_append, wordPerm_append, hx, ih, mul_one, Equiv.swap_mul_self]
  by_cases hk : 0 ≤ k
  · have h2k : 0 ≤ 2 * k := by omega
    have hnat : (2 * k).toNat = 2 * k.toNat := by omega
    simp only [deltaPow, h2k, ↓reduceIte, hnat]
    exact hrep2 k.toNat Delta wordPerm_Delta
  · have h2k : ¬ (0 ≤ 2 * k) := by omega
    have hnat : (-(2 * k)).toNat = 2 * (-k).toNat := by omega
    simp only [deltaPow, h2k, ↓reduceIte, hnat]
    exact hrep2 (-k).toNat DeltaInv wordPerm_DeltaInv

lemma wordPerm_deltaPow_fix_one (d : ℤ) : wordPerm (deltaPow d) (1 : Fin 3) = 1 := by
  have hrep : ∀ (m : ℕ) (x : Word 2), wordPerm x (1 : Fin 3) = 1 →
      wordPerm (List.replicate m x).flatten (1 : Fin 3) = 1 := by
    intro m x hx
    induction m with
    | zero => simp [wordPerm]
    | succ m ih =>
      simp only [List.replicate_succ, List.flatten_cons, wordPerm_append, Equiv.Perm.mul_apply, ih, hx]
  by_cases hd : 0 ≤ d
  · simp only [deltaPow, hd, ↓reduceIte]
    exact hrep d.toNat Delta (by rw [wordPerm_Delta]; decide)
  · simp only [deltaPow, hd, ↓reduceIte]
    exact hrep (-d).toNat DeltaInv (by rw [wordPerm_DeltaInv]; decide)

lemma burauWord_Delta :
    burauWord Delta = ![![0, -T (-1)], ![-T (-2), 0]] := by
  change burauGen s1 * (burauGen s2 * (burauGen s1 * 1)) = _
  rw [Matrix.mul_one]
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;>
    (simp only [burauGen, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero];
     (try simp only [T_mul_T]);
     (try norm_num))

lemma burauWord_Delta_sq :
    burauWord Delta * burauWord Delta = (T (-3) : LP) • (1 : Matrix (Fin 2) (Fin 2) LP) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
      burauWord_Delta]
  fin_cases r <;> fin_cases c <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, h01, h10, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_neg, neg_zero];
     (try simp only [T_mul_T]);
     (try norm_num))

lemma burauWord_DeltaInv :
    burauWord DeltaInv = ![![0, -T 2], ![-T 1, 0]] := by
  change burauGen s1i * (burauGen s2i * (burauGen s1i * 1)) = _
  rw [Matrix.mul_one]
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases r <;> fin_cases c <;>
    (simp only [burauGen, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul, neg_mul, mul_neg, neg_neg, neg_zero];
     (try simp only [T_mul_T]);
     (try norm_num))

lemma burauWord_DeltaInv_sq :
    burauWord DeltaInv * burauWord DeltaInv = (T 3 : LP) • (1 : Matrix (Fin 2) (Fin 2) LP) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  apply Matrix.ext; intro r c
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two,
      burauWord_DeltaInv]
  fin_cases r <;> fin_cases c <;>
    (simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, Fin.zero_eta, Fin.mk_one, h01, h10, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add, mul_one, neg_mul, mul_neg, neg_neg, neg_zero];
     (try simp only [T_mul_T]);
     (try norm_num))

lemma burauWord_deltaPow_even (k : ℤ) :
    burauWord (deltaPow (2 * k)) = (T (-3 * k) : LP) • (1 : Matrix (Fin 2) (Fin 2) LP) := by
  have hrep2 : ∀ (m : ℕ) (x : Word 2) (e : ℤ),
      burauWord x * burauWord x = (T e : LP) • (1 : Matrix (Fin 2) (Fin 2) LP) →
      burauWord (List.replicate (2 * m) x).flatten = (T (e * m) : LP) • (1 : Matrix (Fin 2) (Fin 2) LP) := by
    intro m x e hx
    induction m with
    | zero => simp [burauWord]
    | succ m ih =>
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, List.replicate_succ, List.replicate_succ, List.flatten_cons, List.flatten_cons,
          burauWord_append, burauWord_append, ← Matrix.mul_assoc, hx, ih,
          Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, T_mul_T]
      congr 2; push_cast; ring
  by_cases hk : 0 ≤ k
  · have h2k : 0 ≤ 2 * k := by omega
    have hnat : (2 * k).toNat = 2 * k.toNat := by omega
    simp only [deltaPow, h2k, ↓reduceIte, hnat]
    rw [hrep2 k.toNat Delta (-3) burauWord_Delta_sq]
    have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk
    rw [hcast]
  · have h2k : ¬ (0 ≤ 2 * k) := by omega
    have hnat : (-(2 * k)).toNat = 2 * (-k).toNat := by omega
    simp only [deltaPow, h2k, ↓reduceIte, hnat]
    rw [hrep2 (-k).toNat DeltaInv 3 burauWord_DeltaInv_sq]
    have hcast : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
    rw [hcast]; congr 2; ring

lemma burauWord_deltaPow_odd (k : ℤ) :
    burauWord (deltaPow (2 * k + 1)) = (T (-3 * k) : LP) • burauWord Delta := by
  have h1 := wordEq_burau (wordEq_deltaPow_add_one (2 * k))
  rw [burauWord_append, burauWord_deltaPow_even k, Matrix.smul_mul, Matrix.one_mul] at h1
  exact h1.symm

-- pairClass classification of forbidden adjacent pairs
def pairClass (c : Fin 2 × Bool) : Bool := (c.1 == 0) == c.2

lemma pairClass_flipChar (c : Fin 2 × Bool) : pairClass (flipChar c) = !pairClass c := by
  rcases c with ⟨i, s⟩
  fin_cases i <;> cases s <;> decide

lemma pairClass_eq_iff (a b : Fin 2 × Bool) :
    pairClass a = pairClass b ↔ (a = b ∨ (a.1 ≠ b.1 ∧ a.2 ≠ b.2)) := by
  rcases a with ⟨i, s⟩; rcases b with ⟨j, t⟩
  fin_cases i <;> cases s <;> fin_cases j <;> cases t <;> decide

lemma pairClass_true_iff (c : Fin 2 × Bool) :
    pairClass c = true ↔ c = s1 ∨ c = s2i := by
  rcases c with ⟨i, s⟩
  fin_cases i <;> cases s <;> decide

lemma reduce_forbidden_pair (d : ℤ) (p q : Word 2) (a b : Fin 2 × Bool)
    (hforb : pairClass a ≠ pairClass b) :
    ∃ (d' : ℤ) (u' : Word 2), u'.length < (p ++ [a, b] ++ q).length ∧
      WordEq (deltaPow d ++ (p ++ [a, b] ++ q)) (deltaPow d' ++ u') := by
  have hcases : (a.1 = b.1 ∧ b.2 = !a.2) ∨
      ([a, b] = [s1, s2] ∨ [a, b] = [s2, s1] ∨ [a, b] = [s1i, s2i] ∨ [a, b] = [s2i, s1i]) := by
    rcases a with ⟨i, s⟩; rcases b with ⟨j, t⟩
    revert hforb
    fin_cases i <;> cases s <;> fin_cases j <;> cases t <;> decide
  rcases hcases with ⟨h1, h2⟩ | hpair
  · refine ⟨d, p ++ q, by simp, ?_⟩
    have hb : b = (a.1, !a.2) := Prod.ext h1.symm h2
    rw [hb]
    exact wordEq_append_left (deltaPow d)
      (Relation.EqvGen.rel _ _ (WordStep.cancel p q a.1 a.2))
  · have hexch : ∃ (ε : ℤ) (c : Fin 2 × Bool), WordEq [a, b] (deltaPow ε ++ [c]) := by
      rcases hpair with h | h | h | h
      · rw [h]; exact ⟨1, s1i, by simpa [deltaPow] using wordEq_exch_s1_s2⟩
      · rw [h]; exact ⟨1, s2i, by simpa [deltaPow] using wordEq_exch_s2_s1⟩
      · rw [h]; exact ⟨-1, s1, by simpa [deltaPow] using wordEq_exch_s1i_s2i⟩
      · rw [h]; exact ⟨-1, s2, by simpa [deltaPow] using wordEq_exch_s2i_s1i⟩
    obtain ⟨ε, c, hc⟩ := hexch
    let p' := p.map (flipPow (-ε))
    have hcomm : WordEq (p ++ deltaPow ε) (deltaPow ε ++ p') := by
      have hback := wordEq_deltaPow_comm ε p'
      have hmap : p'.map (flipPow ε) = p := by
        dsimp [p']
        rw [List.map_map]
        have hid : flipPow ε ∘ flipPow (-ε) = id := by
          funext x
          unfold flipPow
          have hmod : ε % 2 = 0 ↔ (-ε) % 2 = 0 := by omega
          by_cases h : ε % 2 = 0
          · have h' := hmod.mp h; simp [h, h']
          · simp [h, flipChar_flipChar]
        rw [hid, List.map_id]
      rw [hmap] at hback
      exact Relation.EqvGen.symm _ _ hback
    refine ⟨d + ε, p' ++ [c] ++ q, by simp [p'], ?_⟩
    have s1' : WordEq (deltaPow d ++ (p ++ [a, b] ++ q))
        (deltaPow d ++ (p ++ (deltaPow ε ++ [c]) ++ q)) :=
      wordEq_append_left _ (wordEq_append_right q (wordEq_append_left p hc))
    have s2' : WordEq (deltaPow d ++ (p ++ (deltaPow ε ++ [c]) ++ q))
        ((deltaPow d ++ (p ++ deltaPow ε)) ++ ([c] ++ q)) := by
      simp only [List.append_assoc]; exact Relation.EqvGen.refl _
    have s3' : WordEq ((deltaPow d ++ (p ++ deltaPow ε)) ++ ([c] ++ q))
        (((deltaPow d ++ deltaPow ε) ++ p') ++ ([c] ++ q)) := by
      have hmid := wordEq_append_left (deltaPow d) hcomm
      have hmid' : WordEq (deltaPow d ++ (p ++ deltaPow ε)) ((deltaPow d ++ deltaPow ε) ++ p') := by
        simpa only [List.append_assoc] using hmid
      exact wordEq_append_right ([c] ++ q) hmid'
    have s4' : WordEq (((deltaPow d ++ deltaPow ε) ++ p') ++ ([c] ++ q))
        (deltaPow (d + ε) ++ (p' ++ [c] ++ q)) := by
      have hadd := wordEq_append_right (p' ++ ([c] ++ q)) (wordEq_deltaPow_add d ε)
      simpa only [List.append_assoc] using hadd
    exact Relation.EqvGen.trans _ _ _ s1'
      (Relation.EqvGen.trans _ _ _ s2' (Relation.EqvGen.trans _ _ _ s3' s4'))

lemma all_same_pairClass_of_no_adj : ∀ (u : Word 2),
    (∀ p q a b, u = p ++ [a, b] ++ q → pairClass a = pairClass b) →
    ∀ a ∈ u, ∀ b ∈ u, pairClass a = pairClass b
  | [], _, _, ha, _, _ => absurd ha (by simp)
  | [x], _, a, ha, b, hb => by
    simp only [List.mem_singleton] at ha hb
    rw [ha, hb]
  | x :: y :: rest, hno, a, ha, b, hb => by
    have hxy : pairClass x = pairClass y := hno [] rest x y rfl
    have hno' : ∀ p q c d, y :: rest = p ++ [c, d] ++ q → pairClass c = pairClass d :=
      fun p q c d heq => hno (x :: p) q c d (by simp [heq])
    have ih := all_same_pairClass_of_no_adj (y :: rest) hno'
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact hxy.trans (ih y List.mem_cons_self b hb')
    · exact (ih a ha' y List.mem_cons_self).trans hxy.symm
    · exact ih a ha' b hb'

lemma exists_transition_s2i_s1 : ∀ (u : Word 2),
    (∀ c ∈ u, c = s1 ∨ c = s2i) → s1 ∈ u → s2i ∈ u →
    (∃ mid : Word 2, u = s1 :: mid ++ [s2i]) ∨ (∃ x y : Word 2, u = x ++ [s2i, s1] ++ y)
  | [], _, hs1, _ => absurd hs1 (by simp)
  | [c], _, hs1, hs2i => by
    simp only [List.mem_singleton] at hs1 hs2i
    exact absurd (hs1.trans hs2i.symm) (by decide)
  | a :: b :: rest, hall, hs1, hs2i => by
    have ha := hall a List.mem_cons_self
    have hb := hall b (List.mem_cons_of_mem _ List.mem_cons_self)
    have hall' : ∀ c ∈ b :: rest, c = s1 ∨ c = s2i :=
      fun c hc => hall c (List.mem_cons_of_mem _ hc)
    rcases ha with rfl | rfl
    · by_cases hs1' : s1 ∈ b :: rest
      · have hs2i' : s2i ∈ b :: rest := by
          rcases List.mem_cons.mp hs2i with h | h
          · exact absurd h (by decide)
          · exact h
        rcases exists_transition_s2i_s1 (b :: rest) hall' hs1' hs2i' with ⟨mid, hmid⟩ | ⟨x, y, hxy⟩
        · left; exact ⟨s1 :: mid, by simp [hmid]⟩
        · right; exact ⟨s1 :: x, y, by simp [hxy]⟩
      · left
        have hall_s2i : ∀ c ∈ b :: rest, c = s2i := fun c hc => by
          rcases hall' c hc with rfl | h
          · exact absurd hc hs1'
          · exact h
        have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
        have hlast_mem : (b :: rest).getLast hne ∈ b :: rest := List.getLast_mem hne
        have hlast_eq : (b :: rest).getLast hne = s2i := hall_s2i _ hlast_mem
        refine ⟨(b :: rest).dropLast, ?_⟩
        rw [← hlast_eq]
        exact congrArg (List.cons s1) (List.dropLast_append_getLast hne).symm
    · rcases hb with rfl | rfl
      · right; exact ⟨[], rest, rfl⟩
      · have hs1' : s1 ∈ s2i :: rest := by
          rcases List.mem_cons.mp hs1 with h | h
          · exact absurd h (by decide)
          · exact h
        have hs2i' : s2i ∈ s2i :: rest := List.mem_cons_self
        rcases exists_transition_s2i_s1 (s2i :: rest) hall' hs1' hs2i' with ⟨mid, hmid⟩ | ⟨x, y, hxy⟩
        · have := congrArg List.head? hmid
          simp at this
        · right; exact ⟨s2i :: x, y, by simp [hxy]⟩

-- Matrix evaluation at q = -1 for the mid != [] case
noncomputable def evalNeg1Mat (M : Matrix (Fin 2) (Fin 2) LP) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun r c => evalNeg1 (M r c))

lemma evalNeg1Mat_mul (M N : Matrix (Fin 2) (Fin 2) LP) :
    evalNeg1Mat (M * N) = evalNeg1Mat M * evalNeg1Mat N := by
  apply Matrix.ext; intro r c
  simp only [evalNeg1Mat, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, map_add, map_mul]

lemma evalNeg1Mat_one : evalNeg1Mat 1 = 1 := by
  apply Matrix.ext; intro r c
  fin_cases r <;> fin_cases c <;> simp [evalNeg1Mat]

lemma evalNeg1Mat_smul (a : LP) (M : Matrix (Fin 2) (Fin 2) LP) :
    evalNeg1Mat (a • M) = evalNeg1 a • evalNeg1Mat M := by
  apply Matrix.ext; intro r c
  simp [evalNeg1Mat, map_mul]

lemma evalNeg1_trace (M : Matrix (Fin 2) (Fin 2) LP) :
    evalNeg1 (Matrix.trace M) = Matrix.trace (evalNeg1Mat M) := by
  simp only [Matrix.trace, Matrix.diag, evalNeg1Mat, Matrix.of_apply, Fin.sum_univ_two, map_add]

lemma evalNeg1Mat_s1 : evalNeg1Mat (burauGen s1) = ![![1, 1], ![0, 1]] := by
  apply Matrix.ext; intro r c
  fin_cases r <;> fin_cases c <;>
    simp [evalNeg1Mat, burauGen, sgnZ]

lemma evalNeg1Mat_s2i : evalNeg1Mat (burauGen s2i) = ![![1, 0], ![1, 1]] := by
  apply Matrix.ext; intro r c
  fin_cases r <;> fin_cases c <;>
    simp [evalNeg1Mat, burauGen, sgnZ]

lemma evalNeg1Mat_pos_nonempty : ∀ (mid : Word 2), mid ≠ [] → (∀ c ∈ mid, c = s1 ∨ c = s2i) →
    let M := evalNeg1Mat (burauWord mid)
    1 ≤ M 0 0 ∧ 0 ≤ M 0 1 ∧ 0 ≤ M 1 0 ∧ 1 ≤ M 1 1 ∧ 1 ≤ M 0 1 + M 1 0
  | [], hne, _ => absurd rfl hne
  | [c], _, hall => by
    rcases hall c List.mem_cons_self with rfl | rfl
    · simp [burauWord, evalNeg1Mat_s1]
    · simp [burauWord, evalNeg1Mat_s2i]
  | c :: d :: rest, _, hall => by
    have ih := evalNeg1Mat_pos_nonempty (d :: rest) (List.cons_ne_nil _ _)
      (fun x hx => hall x (List.mem_cons_of_mem _ hx))
    dsimp only at ih ⊢
    obtain ⟨h00, h01, h10, h11, hsum⟩ := ih
    have hmul : evalNeg1Mat (burauWord (c :: d :: rest)) =
        evalNeg1Mat (burauGen c) * evalNeg1Mat (burauWord (d :: rest)) := by
      simp [burauWord, evalNeg1Mat_mul]
    rw [hmul]
    set M := evalNeg1Mat (burauWord (d :: rest))
    rcases hall c List.mem_cons_self with rfl | rfl
    · have hm00 : (evalNeg1Mat (burauGen s1) * M) 0 0 = M 0 0 + M 1 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s1]; simp
      have hm01 : (evalNeg1Mat (burauGen s1) * M) 0 1 = M 0 1 + M 1 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s1]; simp
      have hm10 : (evalNeg1Mat (burauGen s1) * M) 1 0 = M 1 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s1]; simp
      have hm11 : (evalNeg1Mat (burauGen s1) * M) 1 1 = M 1 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s1]; simp
      rw [hm00, hm01, hm10, hm11]; omega
    · have hm00 : (evalNeg1Mat (burauGen s2i) * M) 0 0 = M 0 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s2i]; simp
      have hm01 : (evalNeg1Mat (burauGen s2i) * M) 0 1 = M 0 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s2i]; simp
      have hm10 : (evalNeg1Mat (burauGen s2i) * M) 1 0 = M 0 0 + M 1 0 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s2i]; simp
      have hm11 : (evalNeg1Mat (burauGen s2i) * M) 1 1 = M 0 1 + M 1 1 := by
        rw [Matrix.mul_apply, Fin.sum_univ_two, evalNeg1Mat_s2i]; simp
      rw [hm00, hm01, hm10, hm11]; omega

lemma unknot_len2_01 (a b : Bool) : Relation.EqvGen MarkovMove ⟨2, [(0, a), (1, b)]⟩ ⟨0, []⟩ := by
  have h1 : Relation.EqvGen MarkovMove ⟨2, [(0, a), (1, b)]⟩ ⟨1, [(0, a)]⟩ :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (MarkovMove.stabilize 1 [(0, a)] b))
  have h2 : Relation.EqvGen MarkovMove ⟨1, [(0, a)]⟩ ⟨0, []⟩ :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ (MarkovMove.stabilize 0 [] a))
  exact Relation.EqvGen.trans _ _ _ h1 h2

lemma case_len1_odd (w : Word 2) (k : ℤ) (s : Bool)
    (hbe0 : BraidEq w (deltaPow (2 * k + 1) ++ [(0, s)]))
    (hbur : T (-(writheWord (deltaPow (2 * k + 1) ++ [(0, s)]) / 2)) *
      (T 1 + T (-1) + Matrix.trace (burauWord (deltaPow (2 * k + 1) ++ [(0, s)]))) = 1) :
    Relation.EqvGen MarkovMove ⟨2, w⟩ ⟨0, []⟩ := by
  cases s
  · -- s = false (s1i): k = 0 -> Delta ++ [s1i] ~ [s1, s2]
    have hwr : writheWord (deltaPow (2 * k + 1) ++ [s1i]) = 6 * k + 2 := by
      rw [writheWord_eq_writheList, writheList_append, writheList_deltaPow]
      simp only [writheList, Bool.false_eq_true, ↓reduceIte]; ring
    have htr : Matrix.trace (burauWord (deltaPow (2 * k + 1) ++ [s1i])) = -T (-3 * k - 1) := by
      rw [burauWord_append, burauWord_deltaPow_odd k]
      have htr0 : Matrix.trace (burauWord Delta * burauWord [s1i]) = -T (-1) := by
        have hs1i : burauWord [s1i] = burauGen s1i := by simp [burauWord]
        rw [hs1i]
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
        rw [burauWord_Delta]
        simp only [burauGen, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          mul_zero, zero_mul, add_zero, zero_add, neg_mul]
        rw [T_mul_T]; norm_num
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr0]
      calc (T (-3 * k) : LP) * -T (-1) = -(T (-3 * k) * T (-1)) := by ring
        _ = -T (-3 * k - 1) := by rw [T_mul_T]; congr 2
    rw [hwr, htr] at hbur
    have hdiv : (6 * k + 2) / 2 = 3 * k + 1 := by omega
    rw [hdiv] at hbur
    have hpoly : (T (-3 * k) : LP) + T (-3 * k - 2) - T (-6 * k - 2) = T 0 := by
      rw [T_zero]
      calc (T (-3 * k) : LP) + T (-3 * k - 2) - T (-6 * k - 2)
          = T (-(3 * k + 1)) * T 1 + T (-(3 * k + 1)) * T (-1) -
              T (-(3 * k + 1)) * T (-3 * k - 1) := by
                simp only [T_mul_T]
                congr 1; congr 1
                · congr 1; ring
                · congr 1; ring
                · congr 1; ring
        _ = T (-(3 * k + 1)) * (T 1 + T (-1) + -T (-3 * k - 1)) := by ring
        _ = 1 := hbur
    by_cases hk0 : k = 0
    · subst hk0
      have h1 : WordEq (deltaPow 1 ++ [s1i]) [s1, s2] := by
        simpa [deltaPow] using Relation.EqvGen.symm _ _ wordEq_exch_s1_s2
      have hbe2 : BraidEq w [s1, s2] :=
        Relation.EqvGen.trans _ _ _ (by simpa using hbe0) (wordEq_to_braidEq h1)
      exact Relation.EqvGen.trans _ _ _ (braidEq_to_markov hbe2) (unknot_len2_01 true true)
    · exfalso
      have hc := congrArg (fun p : LP => p.coeff (-6 * k - 2)) hpoly
      simp only [coeff_add', coeff_sub', coeff_T_eq] at hc
      split_ifs at hc <;> omega
  · -- s = true (s1): k = -1 -> DeltaInv ++ [s1] ~ [s1i, s2i]
    have hwr : writheWord (deltaPow (2 * k + 1) ++ [s1]) = 6 * k + 4 := by
      rw [writheWord_eq_writheList, writheList_append, writheList_deltaPow]
      simp only [writheList, ↓reduceIte]; ring
    have htr : Matrix.trace (burauWord (deltaPow (2 * k + 1) ++ [s1])) = -T (-3 * k - 2) := by
      rw [burauWord_append, burauWord_deltaPow_odd k]
      have htr0 : Matrix.trace (burauWord Delta * burauWord [s1]) = -T (-2) := by
        have hs1 : burauWord [s1] = burauGen s1 := by simp [burauWord]
        rw [hs1]
        simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
        rw [burauWord_Delta]
        simp only [burauGen, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
          mul_zero, zero_mul, add_zero, zero_add, mul_one]
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htr0]
      calc (T (-3 * k) : LP) * -T (-2) = -(T (-3 * k) * T (-2)) := by ring
        _ = -T (-3 * k - 2) := by rw [T_mul_T]; congr 2
    rw [hwr, htr] at hbur
    have hdiv : (6 * k + 4) / 2 = 3 * k + 2 := by omega
    rw [hdiv] at hbur
    have hpoly : (T (-3 * k - 1) : LP) + T (-3 * k - 3) - T (-6 * k - 4) = T 0 := by
      rw [T_zero]
      calc (T (-3 * k - 1) : LP) + T (-3 * k - 3) - T (-6 * k - 4)
          = T (-(3 * k + 2)) * T 1 + T (-(3 * k + 2)) * T (-1) -
              T (-(3 * k + 2)) * T (-3 * k - 2) := by
                simp only [T_mul_T]
                congr 1; congr 1
                · congr 1; ring
                · congr 1; ring
                · congr 1; ring
        _ = T (-(3 * k + 2)) * (T 1 + T (-1) + -T (-3 * k - 2)) := by ring
        _ = 1 := hbur
    by_cases hk1 : k = -1
    · subst hk1
      have h1 : WordEq (deltaPow (-1) ++ [s1]) [s1i, s2i] := by
        simpa [deltaPow] using Relation.EqvGen.symm _ _ wordEq_exch_s1i_s2i
      have hbe2 : BraidEq w [s1i, s2i] :=
        Relation.EqvGen.trans _ _ _ (by simpa using hbe0) (wordEq_to_braidEq h1)
      exact Relation.EqvGen.trans _ _ _ (braidEq_to_markov hbe2) (unknot_len2_01 false false)
    · exfalso
      have hc := congrArg (fun p : LP => p.coeff (-6 * k - 4)) hpoly
      simp only [coeff_add', coeff_sub', coeff_T_eq] at hc
      split_ifs at hc <;> omega

lemma case_even_s1_s2i_nil (w : Word 2) (k : ℤ)
    (hbe_mid : BraidEq w (deltaPow (2 * k) ++ [s1, s2i]))
    (hbur : T (-(writheWord (deltaPow (2 * k) ++ [s1, s2i]) / 2)) *
      (T 1 + T (-1) + Matrix.trace (burauWord (deltaPow (2 * k) ++ [s1, s2i]))) = 1) :
    Relation.EqvGen MarkovMove ⟨2, w⟩ ⟨0, []⟩ := by
  have hwr : writheWord (deltaPow (2 * k) ++ [s1, s2i]) = 6 * k := by
    rw [writheWord_eq_writheList, writheList_append, writheList_deltaPow]
    simp only [writheList, ↓reduceIte, Bool.false_eq_true]; ring
  have htr : Matrix.trace (burauWord (deltaPow (2 * k) ++ [s1, s2i])) =
      T (-3 * k) - T (-3 * k - 1) - T (-3 * k + 1) := by
    rw [burauWord_append, burauWord_deltaPow_even k, Matrix.smul_mul, Matrix.one_mul,
        Matrix.trace_smul, smul_eq_mul]
    have htr0 : Matrix.trace (burauWord [s1, s2i]) = (1 : LP) - T (-1) - T 1 := by
      have hbw : burauWord [s1, s2i] = burauGen s1 * burauGen s2i := by simp [burauWord]
      rw [hbw]
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
      simp only [burauGen, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, zero_mul, zero_add, mul_one, one_mul, mul_neg]
      ring
    rw [htr0]
    calc (T (-3 * k) : LP) * ((1 : LP) - T (-1) - T 1)
        = T (-3 * k) - (T (-3 * k) * T (-1)) - (T (-3 * k) * T 1) := by ring
      _ = T (-3 * k) - T (-3 * k - 1) - T (-3 * k + 1) := by
          simp only [T_mul_T, sub_eq_add_neg]
  rw [hwr, htr] at hbur
  have hdiv : (6 * k) / 2 = 3 * k := by omega
  have hneg : -(3 * k) = -3 * k := by ring
  rw [hdiv, hneg] at hbur
  have hpoly : (T (-3 * k + 1) : LP) + T (-3 * k - 1) + T (-6 * k) -
      T (-6 * k - 1) - T (-6 * k + 1) = T 0 := by
    rw [T_zero]
    calc (T (-3 * k + 1) : LP) + T (-3 * k - 1) + T (-6 * k) -
          T (-6 * k - 1) - T (-6 * k + 1)
        = T (-3 * k) * T 1 + T (-3 * k) * T (-1) + T (-3 * k) * T (-3 * k) -
            T (-3 * k) * T (-3 * k - 1) - T (-3 * k) * T (-3 * k + 1) := by
              simp only [T_mul_T]
              congr 1; congr 1; congr 1; congr 1
              · congr 1; ring
              · congr 1; ring
              · congr 1; ring
      _ = T (-3 * k) * (T 1 + T (-1) + (T (-3 * k) - T (-3 * k - 1) - T (-3 * k + 1))) := by
            ring
      _ = 1 := hbur
  by_cases hk0 : k = 0
  · subst hk0
    have hbe2 : BraidEq w [s1, s2i] := by simpa [deltaPow] using hbe_mid
    exact Relation.EqvGen.trans _ _ _ (braidEq_to_markov hbe2) (unknot_len2_01 true false)
  · exfalso
    by_cases hkpos : 0 < k
    · have hc := congrArg (fun p : LP => p.coeff (-6 * k - 1)) hpoly
      simp only [coeff_add', coeff_sub', coeff_T_eq] at hc
      split_ifs at hc <;> omega
    · have hc := congrArg (fun p : LP => p.coeff (-6 * k + 1)) hpoly
      simp only [coeff_add', coeff_sub', coeff_T_eq] at hc
      split_ifs at hc <;> omega

lemma case_even_s1_s2i_cons (k : ℤ) (m0 : Fin 2 × Bool) (mrest : Word 2)
    (hmid_all : ∀ c ∈ m0 :: mrest, c = s1 ∨ c = s2i)
    (hbur : T (-(writheWord (deltaPow (2 * k) ++ (s1 :: (m0 :: mrest) ++ [s2i])) / 2)) *
      (T 1 + T (-1) + Matrix.trace (burauWord (deltaPow (2 * k) ++ (s1 :: (m0 :: mrest) ++ [s2i])))) = 1) :
    False := by
  have hev1 := congrArg evalNeg1 hbur
  simp only [map_mul, map_add, map_one, evalNeg1_T, evalNeg1_trace] at hev1
  rw [burauWord_append, burauWord_deltaPow_even k, Matrix.smul_mul, Matrix.one_mul,
      evalNeg1Mat_smul, evalNeg1_T, Matrix.trace_smul, smul_eq_mul] at hev1
  have htr_ge : 4 ≤ Matrix.trace (evalNeg1Mat (burauWord (s1 :: (m0 :: mrest) ++ [s2i]))) := by
    have hpos := evalNeg1Mat_pos_nonempty (m0 :: mrest) (List.cons_ne_nil _ _) hmid_all
    dsimp only at hpos
    obtain ⟨h00, h01, h10, h11, hsum⟩ := hpos
    have hbw : burauWord (s1 :: (m0 :: mrest) ++ [s2i]) =
        burauGen s1 * burauWord (m0 :: mrest) * burauGen s2i := by
      simp [burauWord, burauWord_append, Matrix.mul_assoc]
    rw [hbw, evalNeg1Mat_mul, evalNeg1Mat_mul]
    set M := evalNeg1Mat (burauWord (m0 :: mrest))
    have htr_val : Matrix.trace (evalNeg1Mat (burauGen s1) * M * evalNeg1Mat (burauGen s2i)) =
        M 0 0 + M 0 1 + M 1 0 + 2 * M 1 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, Matrix.mul_apply]
      rw [evalNeg1Mat_s1, evalNeg1Mat_s2i]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, mul_one, zero_mul,
        mul_zero, zero_add]
      ring
    rw [htr_val]; omega
  set tr : ℤ := Matrix.trace (evalNeg1Mat (burauWord (s1 :: (m0 :: mrest) ++ [s2i])))
  rw [sgnZ_one, sgnZ_neg_one] at hev1
  unfold sgnZ at hev1
  split_ifs at hev1 <;> omega

lemma unknot_two_of_jones_eq_one (w : Word 2) (hknot : closesToKnot w) (hj : jones w = 1) :
    Relation.EqvGen MarkovMove ⟨2, w⟩ ⟨0, []⟩ := by
  have hbur0 := jones_two_eq_one_imp w hknot hj
  -- Choose (d, u) with BraidEq w (deltaPow d ++ u) minimizing u.length
  let P : ℕ → Prop := fun L => ∃ (d : ℤ) (u : Word 2), u.length = L ∧ BraidEq w (deltaPow d ++ u)
  have hex : ∃ L : ℕ, P L := ⟨w.length, 0, w, rfl, by simp [deltaPow]; exact Relation.EqvGen.refl _⟩
  let L0 := Nat.find hex
  obtain ⟨d, u, hu_len, hbe⟩ := Nat.find_spec hex
  have hmin : ∀ (d' : ℤ) (u' : Word 2), BraidEq w (deltaPow d' ++ u') → u.length ≤ u'.length := by
    intro d' u' h'
    rw [hu_len]
    exact Nat.find_min' hex ⟨d', u', rfl, h'⟩
  -- Transfer invariants to any v with BraidEq w v
  have hinv : ∀ v : Word 2, BraidEq w v →
      closesToKnot v ∧ T (-(writheWord v / 2)) * (T 1 + T (-1) + Matrix.trace (burauWord v)) = 1 := by
    intro v hv
    refine ⟨(braidEq_closesToKnot hv).mp hknot, ?_⟩
    rw [← braidEq_writhe hv, ← braidEq_burau_trace hv]
    exact hbur0
  -- No adjacent forbidden pair in u
  have hno_adj : ∀ p q a b, u = p ++ [a, b] ++ q → pairClass a = pairClass b := by
    intro p q a b hu_eq
    by_contra hne
    obtain ⟨d', u', hlt, hweq⟩ := reduce_forbidden_pair d p q a b hne
    rw [← hu_eq] at hlt hweq
    have hle := hmin d' u' (Relation.EqvGen.trans _ _ _ hbe (wordEq_to_braidEq hweq))
    omega
  -- Case split on u
  cases hu : u with
  | nil =>
    rw [hu, List.append_nil] at hbe
    have hk := (hinv (deltaPow d) hbe).1
    obtain ⟨m, hm⟩ := hk 1 0
    change ((wordPerm (deltaPow d)) ^ m) (1 : Fin 3) = 0 at hm
    rw [perm_zpow_fix (wordPerm (deltaPow d)) 1 (wordPerm_deltaPow_fix_one d) m] at hm
    exact absurd hm (by decide)
  | cons a rest =>
    cases hrest : rest with
    | nil =>
      -- Case 2: u = [a]
      rw [hu, hrest] at hbe
      by_cases hdev : d % 2 = 0
      · -- Even d: permutation is a single swap, has a fixed point
        let k : ℤ := d / 2
        have hd2k : d = 2 * k := by dsimp [k]; omega
        rw [hd2k] at hbe
        have hk := (hinv (deltaPow (2 * k) ++ [a]) hbe).1
        have hp : wordPerm (deltaPow (2 * k) ++ [a]) = Equiv.swap a.1.castSucc a.1.succ := by
          rw [wordPerm_append, wordPerm_deltaPow_even k, one_mul]
          simp [wordPerm]
        let x : Fin 3 := if a.1 = 0 then 2 else 0
        have hfix : wordPerm (deltaPow (2 * k) ++ [a]) x = x := by
          rw [hp]
          dsimp only [x]
          rcases a with ⟨i, _⟩
          dsimp only
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          fin_cases i
          · simp only [Fin.zero_eta, ↓reduceIte]; decide
          · simp only [Fin.mk_one, h10, ↓reduceIte]; decide
        obtain ⟨m, hm⟩ := hk x 1
        change ((wordPerm (deltaPow (2 * k) ++ [a])) ^ m) x = 1 at hm
        rw [perm_zpow_fix _ x hfix m] at hm
        dsimp [x] at hm
        split_ifs at hm <;> exact absurd hm (by decide)
      · -- Odd d: write d = 2 * k + 1, conjugate by Delta if a.1 = 1
        let k : ℤ := (d - 1) / 2
        have hd_odd : d = 2 * k + 1 := by dsimp [k]; omega
        rw [hd_odd] at hbe
        have hconj_a : ∃ s : Bool, BraidEq w (deltaPow (2 * k + 1) ++ [(0, s)]) := by
          rcases a with ⟨i, s⟩
          fin_cases i
          · exact ⟨s, hbe⟩
          · refine ⟨s, ?_⟩
            -- Conjugate deltaPow (2*k+1) ++ [(1,s)] by Delta:
            -- Delta ++ deltaPow(2*k+1) ++ [(1,s)] ++ DeltaInv ~Word deltaPow(2*k+1) ++ [(0,s)]
            have h1 : BraidEq (deltaPow (2 * k + 1) ++ [(1, s)])
                (Delta ++ (deltaPow (2 * k + 1) ++ [(1, s)]) ++ DeltaInv) :=
              Relation.EqvGen.symm _ _ (braidEq_conj Delta (deltaPow (2 * k + 1) ++ [(1, s)]))
            have h2 : WordEq (Delta ++ deltaPow (2 * k + 1)) (deltaPow (2 * k + 2)) := by
              have h1' : Delta = deltaPow 1 := by simp [deltaPow]
              rw [h1']
              have hadd := wordEq_deltaPow_add 1 (2 * k + 1)
              have heq : 1 + (2 * k + 1) = 2 * k + 2 := by ring
              rwa [heq] at hadd
            have h3 : WordEq ([(1, s)] ++ DeltaInv) (DeltaInv ++ [(0, s)]) := by
              have hc := wordEq_DeltaInv_comm (0, s)
              have hf : flipChar (0, s) = (1, s) := rfl
              rw [hf] at hc
              exact Relation.EqvGen.symm _ _ hc
            have h4 : WordEq (Delta ++ (deltaPow (2 * k + 1) ++ [(1, s)]) ++ DeltaInv)
                ((Delta ++ deltaPow (2 * k + 1)) ++ ([(1, s)] ++ DeltaInv)) := by
              simp only [List.append_assoc]; exact Relation.EqvGen.refl _
            have h5 : WordEq ((Delta ++ deltaPow (2 * k + 1)) ++ ([(1, s)] ++ DeltaInv))
                (deltaPow (2 * k + 2) ++ (DeltaInv ++ [(0, s)])) :=
              wordEq_append h2 h3
            have h6 : WordEq (deltaPow (2 * k + 2) ++ (DeltaInv ++ [(0, s)]))
                (deltaPow (2 * k + 1) ++ [(0, s)]) := by
              rw [← List.append_assoc]
              have hsub := wordEq_deltaPow_sub_one (2 * k + 2)
              have heq : 2 * k + 2 - 1 = 2 * k + 1 := by ring
              rw [heq] at hsub
              exact wordEq_append_right [(0, s)] hsub
            exact Relation.EqvGen.trans _ _ _ hbe
              (Relation.EqvGen.trans _ _ _ h1
                (wordEq_to_braidEq (Relation.EqvGen.trans _ _ _ h4
                  (Relation.EqvGen.trans _ _ _ h5 h6))))
        obtain ⟨s, hbe0⟩ := hconj_a
        exact case_len1_odd w k s hbe0 (hinv _ hbe0).2
    | cons b tail =>
      -- Case 3: 2 <= u.length
      have hall_same : ∀ x ∈ u, ∀ y ∈ u, pairClass x = pairClass y :=
        all_same_pairClass_of_no_adj u hno_adj
      -- Write u = a :: pre ++ [last]
      have hne_bt : b :: tail ≠ [] := List.cons_ne_nil _ _
      let pre : Word 2 := (b :: tail).dropLast
      let last : Fin 2 × Bool := (b :: tail).getLast hne_bt
      have hu_decomp : u = a :: (pre ++ [last]) := by
        rw [hu, hrest]; congr 1; exact (List.dropLast_append_getLast hne_bt).symm
      -- Rotate a past deltaPow d to the end of u:
      have hrot_be : BraidEq w (deltaPow d ++ (pre ++ [last, flipPow d a])) := by
        have h1 : WordEq (deltaPow d ++ u) (flipPow d a :: (deltaPow d ++ (pre ++ [last]))) := by
          rw [hu_decomp]
          have hs : deltaPow d ++ (a :: (pre ++ [last])) = (deltaPow d ++ [a]) ++ (pre ++ [last]) := by
            simp [List.append_assoc]
          rw [hs]
          simpa [List.cons_append] using wordEq_append_right (pre ++ [last]) (wordEq_deltaPow_comm_char d a)
        have h2 : BraidEq (flipPow d a :: (deltaPow d ++ (pre ++ [last])))
            ((deltaPow d ++ (pre ++ [last])) ++ [flipPow d a]) :=
          Relation.EqvGen.rel _ _ (BraidStep.rotate _ _)
        have h3 : ((deltaPow d ++ (pre ++ [last])) ++ [flipPow d a]) =
            deltaPow d ++ (pre ++ [last, flipPow d a]) := by simp [List.append_assoc]
        rw [h3] at h2
        exact Relation.EqvGen.trans _ _ _ hbe (Relation.EqvGen.trans _ _ _ (wordEq_to_braidEq h1) h2)
      -- Wrap-around pair [last, flipPow d a] must also not be forbidden!
      have hwrap : pairClass last = pairClass (flipPow d a) := by
        by_contra hne
        obtain ⟨d', u', hlt, hweq⟩ := reduce_forbidden_pair d pre [] last (flipPow d a) hne
        simp only [List.append_nil] at hlt hweq
        have hlen_eq : (pre ++ [last, flipPow d a]).length = u.length := by
          rw [hu_decomp]; simp
        rw [hlen_eq] at hlt
        have hle := hmin d' u' (Relation.EqvGen.trans _ _ _ hrot_be (wordEq_to_braidEq hweq))
        omega
      have hlast_a : pairClass last = pairClass a := by
        apply hall_same
        · rw [hu_decomp]; simp
        · rw [hu_decomp]; simp
      have hflip_eq : pairClass (flipPow d a) = pairClass a := hwrap.symm.trans hlast_a
      -- Forces d % 2 = 0!
      have hdev : d % 2 = 0 := by
        by_contra hodd
        simp only [flipPow, hodd, ↓reduceIte, pairClass_flipChar] at hflip_eq
        cases hpa : pairClass a <;> simp [hpa] at hflip_eq
      let k : ℤ := d / 2
      have hd2k : d = 2 * k := by dsimp [k]; omega
      rw [hd2k] at hbe
      -- Conjugate by Delta if pairClass a = false so all letters have pairClass = true
      have hex_true : ∃ u1 : Word 2, (∀ c ∈ u1, c = s1 ∨ c = s2i) ∧
          BraidEq w (deltaPow (2 * k) ++ u1) := by
        by_cases hpa : pairClass a = true
        · refine ⟨u, fun c hc => ?_, hbe⟩
          rw [← pairClass_true_iff]
          exact (hall_same c hc a (by rw [hu]; simp)).trans hpa
        · refine ⟨u.map flipChar, fun c hc => ?_, ?_⟩
          · rcases List.mem_map.mp hc with ⟨x, hx, rfl⟩
            rw [← pairClass_true_iff, pairClass_flipChar]
            have hxf : pairClass x = false := by
              have hxa := hall_same x hx a (by rw [hu]; simp)
              rw [hxa]
              exact Bool.eq_false_iff.mpr hpa
            simp [hxf]
          · have h1 : BraidEq (deltaPow (2 * k) ++ u)
                (Delta ++ (deltaPow (2 * k) ++ u) ++ DeltaInv) :=
              Relation.EqvGen.symm _ _ (braidEq_conj Delta (deltaPow (2 * k) ++ u))
            have h2 : WordEq (Delta ++ deltaPow (2 * k)) (deltaPow (2 * k) ++ Delta) := by
              have h1' : Delta = deltaPow 1 := by simp [deltaPow]
              rw [h1']
              have ha1 := wordEq_deltaPow_add 1 (2 * k)
              have ha2 := wordEq_deltaPow_add (2 * k) 1
              have heq : 1 + 2 * k = 2 * k + 1 := by ring
              rw [heq] at ha1
              exact Relation.EqvGen.trans _ _ _ ha1 (Relation.EqvGen.symm _ _ ha2)
            have h3 : WordEq (Delta ++ u) (u.map flipChar ++ Delta) := by
              have hc := wordEq_deltaPow_comm 1 u
              have hfp : flipPow 1 = flipChar := by funext x; simp [flipPow]
              simpa [deltaPow, hfp] using hc
            have h4 : WordEq (Delta ++ (deltaPow (2 * k) ++ u) ++ DeltaInv)
                ((Delta ++ deltaPow (2 * k)) ++ (u ++ DeltaInv)) := by
              simp only [List.append_assoc]; exact Relation.EqvGen.refl _
            have h5 : WordEq ((Delta ++ deltaPow (2 * k)) ++ (u ++ DeltaInv))
                (deltaPow (2 * k) ++ ((Delta ++ u) ++ DeltaInv)) := by
              have hm := wordEq_append_right (u ++ DeltaInv) h2
              simpa only [List.append_assoc] using hm
            have h6 : WordEq (deltaPow (2 * k) ++ ((Delta ++ u) ++ DeltaInv))
                (deltaPow (2 * k) ++ (u.map flipChar ++ (Delta ++ DeltaInv))) := by
              have hm := wordEq_append_left (deltaPow (2 * k)) (wordEq_append_right DeltaInv h3)
              simpa only [List.append_assoc] using hm
            have h7 : WordEq (deltaPow (2 * k) ++ (u.map flipChar ++ (Delta ++ DeltaInv)))
                (deltaPow (2 * k) ++ u.map flipChar) := by
              simpa only [List.append_nil] using
                wordEq_append_left (deltaPow (2 * k))
                  (wordEq_append_left (u.map flipChar) wordEq_Delta_DeltaInv)
            exact Relation.EqvGen.trans _ _ _ hbe
              (Relation.EqvGen.trans _ _ _ h1
                (wordEq_to_braidEq (Relation.EqvGen.trans _ _ _ h4
                  (Relation.EqvGen.trans _ _ _ h5
                    (Relation.EqvGen.trans _ _ _ h6 h7)))))
      obtain ⟨u1, hall1, hbe1⟩ := hex_true
      -- u1 must contain both s1 and s2i (otherwise permutation fixes 0 or 2!)
      have hs1_mem : s1 ∈ u1 := by
        by_contra hno
        have hall_s2i : ∀ c ∈ u1, c = s2i := fun c hc => (hall1 c hc).resolve_left (fun h => hno (h ▸ hc))
        have hfix0 : wordPerm (deltaPow (2 * k) ++ u1) (0 : Fin 3) = 0 := by
          rw [wordPerm_append, wordPerm_deltaPow_even k, one_mul]
          clear hbe1 hno hall1
          induction u1 with
          | nil => simp [wordPerm]
          | cons c rest ih =>
            have hc : c = s2i := hall_s2i c List.mem_cons_self
            have ih' := ih (fun x hx => hall_s2i x (List.mem_cons_of_mem _ hx))
            simp only [wordPerm, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hc]
            change Equiv.swap (1 : Fin 3) 2 (wordPerm rest 0) = 0
            rw [ih']; decide
        obtain ⟨m, hm⟩ := (hinv _ hbe1).1 0 1
        change ((wordPerm (deltaPow (2 * k) ++ u1)) ^ m) (0 : Fin 3) = 1 at hm
        rw [perm_zpow_fix _ 0 hfix0 m] at hm
        exact absurd hm (by decide)
      have hs2i_mem : s2i ∈ u1 := by
        by_contra hno
        have hall_s1 : ∀ c ∈ u1, c = s1 := fun c hc => (hall1 c hc).resolve_right (fun h => hno (h ▸ hc))
        have hfix2 : wordPerm (deltaPow (2 * k) ++ u1) (2 : Fin 3) = 2 := by
          rw [wordPerm_append, wordPerm_deltaPow_even k, one_mul]
          clear hbe1 hno hall1 hs1_mem
          induction u1 with
          | nil => simp [wordPerm]
          | cons c rest ih =>
            have hc : c = s1 := hall_s1 c List.mem_cons_self
            have ih' := ih (fun x hx => hall_s1 x (List.mem_cons_of_mem _ hx))
            simp only [wordPerm, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, hc]
            change Equiv.swap (0 : Fin 3) 1 (wordPerm rest 2) = 2
            rw [ih']; decide
        obtain ⟨m, hm⟩ := (hinv _ hbe1).1 2 0
        change ((wordPerm (deltaPow (2 * k) ++ u1)) ^ m) (2 : Fin 3) = 0 at hm
        rw [perm_zpow_fix _ 2 hfix2 m] at hm
        exact absurd hm (by decide)
      -- Rotate u1 so it starts with s1 and ends with s2i (valid since deltaPow (2*k) is central)
      have hex_rot : ∃ mid : Word 2, (∀ c ∈ mid, c = s1 ∨ c = s2i) ∧
          BraidEq w (deltaPow (2 * k) ++ (s1 :: mid ++ [s2i])) := by
        rcases exists_transition_s2i_s1 u1 hall1 hs1_mem hs2i_mem with ⟨mid, hmid⟩ | ⟨x, y, hxy⟩
        · refine ⟨mid, fun c hc => hall1 c (by rw [hmid]; simp [hc]), ?_⟩
          rwa [hmid] at hbe1
        · refine ⟨y ++ x, fun c hc => ?_, ?_⟩
          · rw [List.mem_append] at hc
            rcases hc with hy | hx
            · exact hall1 c (by rw [hxy]; simp [hy])
            · exact hall1 c (by rw [hxy]; simp [hx])
          · let p := x ++ [s2i]
            let q := s1 :: y
            have hu1_eq : u1 = p ++ q := by simp [p, q, hxy]
            have hqp_eq : q ++ p = s1 :: (y ++ x) ++ [s2i] := by simp [p, q]
            have hcomm_p : WordEq (deltaPow (2 * k) ++ p) (p ++ deltaPow (2 * k)) := by
              have hc := wordEq_deltaPow_comm (2 * k) p
              simpa [flipPow_two_mul] using hc
            have h1 : WordEq (deltaPow (2 * k) ++ u1) (p ++ (deltaPow (2 * k) ++ q)) := by
              rw [hu1_eq, ← List.append_assoc]
              have hm := wordEq_append_right q hcomm_p
              simpa only [List.append_assoc] using hm
            have h2 : BraidEq (p ++ (deltaPow (2 * k) ++ q)) (deltaPow (2 * k) ++ (q ++ p)) := by
              have hc := braidEq_append_comm p (deltaPow (2 * k) ++ q)
              conv at hc => rhs; rw [List.append_assoc]
              exact hc
            rw [hqp_eq] at h2
            exact Relation.EqvGen.trans _ _ _ hbe1
              (Relation.EqvGen.trans _ _ _ (wordEq_to_braidEq h1) h2)
      obtain ⟨mid, hmid_all, hbe_mid⟩ := hex_rot
      have hbur := (hinv _ hbe_mid).2
      cases mid with
      | nil => exact case_even_s1_s2i_nil w k hbe_mid hbur
      | cons m0 mrest => exact absurd (case_even_s1_s2i_cons k m0 mrest hmid_all hbur) id

end JonesUnknotH1

-- ============================================================================
-- SECTION 6: Main Theorem
-- ============================================================================

theorem OMA.solution : OMA.R_wpc_jones_unknot_R1.H1 := by
  intro n hn1 hn2 w _ _ hn1_cond hknot hjones
  have hn_cases : n = 1 ∨ n = 2 := by omega
  rcases hn_cases with rfl | rfl
  · obtain ⟨hodd, habs⟩ := hn1_cond rfl
    exact absurd hjones (JonesUnknotH1.jones_one_ne_one w hodd habs)
  · exact JonesUnknotH1.unknot_two_of_jones_eq_one w hknot hjones
