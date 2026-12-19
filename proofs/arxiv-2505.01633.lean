import OMAStatements.S_arxiv_2505_01633

namespace X1Maps

universe u v w
noncomputable section
open Finset

structure Pairs (I : Type u) where
  mate : I → I
  cancel : Function.Involutive mate
  diff : ∀ i, mate i ≠ i

instance {I : Type u} : CoeFun (Pairs I) fun _ => I → I := ⟨Pairs.mate⟩

theorem pairs_ext {I : Type u} {p q : Pairs I} (h : ∀ i, p i = q i) : p = q := by
  cases p
  cases q
  congr
  funext i
  apply h

def Pairs.perm {I : Type u} (p : Pairs I) : Equiv.Perm I :=
  ⟨p, p, p.cancel, p.cancel⟩

def pairPerm {I : Type u} :
    Pairs I ≃ {e : Equiv.Perm I // Function.Involutive e ∧ ∀ i, e i ≠ i} where
  toFun p := ⟨p.perm,p.cancel,p.diff⟩
  invFun e := ⟨e.val,e.property.1,e.property.2⟩
  left_inv _ := rfl
  right_inv _ := by apply Subtype.ext; ext; rfl

instance {I : Type u} [Finite I] : Finite (Pairs I) :=
  Finite.of_injective Pairs.mate (fun a b h => pairs_ext (congrFun h))

def pairReindex {I : Type u} {J : Type v} (e : I ≃ J) : Pairs I ≃ Pairs J where
  toFun p := {
    mate := fun j => e (p (e.symm j))
    cancel := by intro j; simp only [Equiv.symm_apply_apply]; exact (congrArg e (p.cancel _)).trans (e.apply_symm_apply j)
    diff := by
      intro j h
      exact p.diff (e.symm j) (by simpa using congrArg e.symm h) }
  invFun p := {
    mate := fun i => e.symm (p (e i))
    cancel := by intro i; simp only [Equiv.apply_symm_apply]; exact (congrArg e.symm (p.cancel _)).trans (e.symm_apply_apply i)
    diff := by
      intro i h
      exact p.diff (e i) (by simpa using congrArg e h) }
  left_inv p := by apply pairs_ext; intro i; change e.symm (e (p (e.symm (e i)))) = p i; simp
  right_inv p := by apply pairs_ext; intro j; change e (e.symm (p (e (e.symm j)))) = p j; simp

def away {I : Type u} (a b : I) := {i : I // i ≠ a ∧ i ≠ b}

instance {I : Type u} [Finite I] (a b : I) : Finite (away a b) :=
  Subtype.finite

def Pairs.remove {I : Type u} (p : Pairs I) (a : I) : Pairs (away a (p a)) where
  mate i := ⟨p i.val, by
    constructor
    · intro h
      have := congrArg p h
      exact i.property.2 ((p.cancel i.val).symm.trans this)
    · intro h
      exact i.property.1 (p.cancel.injective h)⟩
  cancel := fun i => Subtype.ext (p.cancel i.val)
  diff := fun i h => p.diff i.val (congrArg Subtype.val h)

def Pairs.insert {I : Type u} (a b : I) (hab : b ≠ a) (p : Pairs (away a b)) : Pairs I := by
  classical
  let f : I → I := fun x => if ha : x = a then b else if hb : x = b then a else
    (p ⟨x,ha,hb⟩).val
  have fa : f a = b := by simp [f]
  have fb : f b = a := by simp [f, hab]
  have fc (i : away a b) : f i.val = (p i).val := by cases i with | mk i hi => simp [f,hi.1,hi.2]
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases ha : i = a
    · simpa [ha, fa, fb]
    by_cases hb : i = b
    · simpa [hb, fa, fb]
    let x : away a b := ⟨i,ha,hb⟩
    exact (congrArg f (fc x)).trans ((fc (p x)).trans (congrArg Subtype.val (p.cancel x)))
  · intro i h
    by_cases ha : i = a
    · exact hab (by simpa [ha,fa] using h)
    by_cases hb : i = b
    · exact hab (by simpa [hb,fb] using h.symm)
    let x : away a b := ⟨i,ha,hb⟩
    exact p.diff x (Subtype.ext ((fc x).symm.trans h))

@[simp] theorem insert_left {I : Type u} (a b : I) (h : b ≠ a) (p : Pairs (away a b)) :
    p.insert a b h a = b := by classical simp [Pairs.insert]
@[simp] theorem insert_right {I : Type u} (a b : I) (h : b ≠ a) (p : Pairs (away a b)) :
    p.insert a b h b = a := by classical simp [Pairs.insert,h]
@[simp] theorem insert_rest {I : Type u} {a b : I} (h : b ≠ a) (p : Pairs (away a b))
    (i : away a b) : p.insert a b h i.val = (p i).val := by
  classical
  cases i with | mk i hi => simp [Pairs.insert,hi.1,hi.2]

abbrev Good {I : Type u} {V : Type v} (rev : V → V) (l : I → V) :=
  {p : Pairs I // ∀ i, l (p i) = rev (l i)}

def goodReindex {I : Type u} {J : Type w} {V : Type v} (rev : V → V)
    {l : I → V} {l' : J → V} (e : I ≃ J) (h : ∀ i, l' (e i) = l i) :
    Good rev l ≃ Good rev l' where
  toFun p := ⟨pairReindex e p.val, fun j => by
    change l' (e (p.val (e.symm j))) = rev (l' j)
    rw [h, p.property]
    simp only [← h (e.symm j), Equiv.apply_symm_apply]⟩
  invFun p := ⟨(pairReindex e).symm p.val, fun i => by
    change l (e.symm (p.val (e i))) = rev (l i)
    rw [← h, Equiv.apply_symm_apply, p.property, h]⟩
  left_inv p := Subtype.ext ((pairReindex e).symm_apply_apply p.val)
  right_inv p := Subtype.ext ((pairReindex e).apply_symm_apply p.val)

private theorem goodAwayHeq {I : Type u} {V : Type v} {rev : V → V} {l : I → V}
    {a b c : I} (h : b=c) {p : Good rev (fun i : away a b => l i.val)}
    {q : Good rev (fun i : away a c => l i.val)}
    (hf : ∀ (x : away a b) (y : away a c), x.val=y.val → (p.val x).val=(q.val y).val) :
    HEq p q := by
  subst c
  apply heq_of_eq
  apply Subtype.ext
  apply pairs_ext
  intro x
  exact Subtype.ext (hf x x rfl)

def goodSplit {I : Type u} {V : Type v} (rev : V → V) (hr : Function.Involutive rev)
    (l : I → V) (a : I) :
    Good rev l ≃ Σ b : {b : I // b ≠ a ∧ l b = rev (l a)},
      Good rev (fun i : away a b.val => l i.val) where
  toFun p := ⟨⟨p.val a,p.val.diff a,p.property a⟩,p.val.remove a,fun i => p.property i.val⟩
  invFun v := ⟨v.2.val.insert a v.1.val v.1.property.1, by
    intro i
    by_cases ha : i=a
    · subst i; simpa only [insert_left] using v.1.property.2
    by_cases hb : i=v.1.val
    · subst i; rw [insert_right,v.1.property.2,hr]
    let x : away a v.1.val := ⟨i,ha,hb⟩
    rw [show v.2.val.insert a v.1.val v.1.property.1 i = (v.2.val x).val from insert_rest _ _ x]
    exact v.2.property x⟩
  left_inv p := by
    apply Subtype.ext
    apply pairs_ext
    intro i
    change (p.val.remove a).insert a (p.val a) (p.val.diff a) i = p.val i
    by_cases ha : i=a
    · simp [ha]
    by_cases hb : i=p.val a
    · subst i; exact (insert_right _ _ _ _).trans (p.val.cancel a).symm
    exact insert_rest _ _ (⟨i,ha,hb⟩ : away a (p.val a))
  right_inv v := by
    rcases v with ⟨⟨b,hb,hl⟩,p⟩
    let t := p.val.insert a b hb
    have he : t a = b := insert_left _ _ _ _
    apply Sigma.ext (Subtype.ext he)
    apply goodAwayHeq he
    intro x y hxy
    change t x.val = (p.val y).val
    rw [hxy]
    exact insert_rest _ _ y

end
end X1Maps
namespace X1Maps

noncomputable section
open Finset
universe u v w

abbrev Slots {V : Type v} (d : V →₀ ℕ) := Σ a : V, Fin (d a)

def labelDegree {I : Type u} {V : Type v} [Fintype I] (l : I → V) : V →₀ ℕ :=
  ∑ i, Finsupp.single (l i) 1

theorem labelDegree_apply {I : Type u} {V : Type v} [Fintype I] (l : I → V) (a : V) :
    labelDegree l a = Nat.card {i // l i = a} := by
  classical
  simp only [labelDegree, Finsupp.finset_sum_apply, Finsupp.single_apply, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  simp only [Finset.card_filter, eq_comm]

def slotFiber {V : Type v} (d : V →₀ ℕ) (a : V) :
    {x : Slots d // x.1 = a} ≃ Fin (d a) where
  toFun x := x.property ▸ x.val.2
  invFun x := ⟨⟨a,x⟩,rfl⟩
  left_inv x := by rcases x with ⟨⟨b,i⟩,h⟩; change b=a at h; subst b; rfl
  right_inv _ := rfl

theorem labelDegree_slots {V : Type v} [Fintype V] (d : V →₀ ℕ) :
    labelDegree (Sigma.fst : Slots d → V) = d := by
  ext a
  rw [labelDegree_apply, Nat.card_congr (slotFiber d a), Nat.card_fin]

def slotEquiv {I : Type u} {V : Type v} [Fintype I] (l : I → V) (d : V →₀ ℕ)
    (h : labelDegree l = d) : Slots d ≃ I := by
  classical
  let j (a : V) : {i // l i = a} ≃ Fin (d a) :=
    Fintype.equivFinOfCardEq (by rw [← h, labelDegree_apply, Nat.card_eq_fintype_card])
  exact (Equiv.sigmaCongrRight (fun a => (j a).symm)).trans (Equiv.sigmaFiberEquiv l)

theorem slotEquiv_label {I : Type u} {V : Type v} [Fintype I] (l : I → V) (d : V →₀ ℕ)
    (h : labelDegree l = d) (x : Slots d) : l (slotEquiv l d h x) = x.1 := by
  classical
  exact ( (Fintype.equivFinOfCardEq (α := {i // l i=x.1}) (n := d x.1)
    (by rw [← Nat.card_eq_fintype_card,← labelDegree_apply]; exact DFunLike.congr_fun h x.1)).symm x.2).property

def wickNum {V : Type v} (rev : V → V) (d : V →₀ ℕ) : ℕ :=
  Nat.card (Good rev (Sigma.fst : Slots d → V))

theorem wick_card {I : Type u} {V : Type v} [Fintype I] (rev : V → V) (l : I → V)
    (d : V →₀ ℕ) (h : labelDegree l=d) : Nat.card (Good rev l) = wickNum rev d :=
  (Nat.card_congr (goodReindex rev (slotEquiv l d h) (slotEquiv_label l d h))).symm

def prepend {I : Type u} {V : Type v} (a : V) (l : I → V) : Option I → V
  | none => a
  | some x => l x

theorem labelDegree_prepend {I : Type u} {V : Type v} [Fintype I] (a : V) (l : I → V) :
    labelDegree (prepend a l) = Finsupp.single a 1 + labelDegree l := by
  classical simp [labelDegree,Fintype.sum_option,prepend]

theorem labelDegree_remove {I : Type u} {V : Type v} [Fintype I] [DecidableEq I]
    (l : I → V) (t : I) :
    labelDegree (fun x : {x : I // x ≠ t} => l x.val) = labelDegree l - Finsupp.single (l t) 1 := by
  classical
  have he := Fintype.sum_eq_add_sum_subtype_ne (fun x => Finsupp.single (l x) (1:ℕ)) t
  change _ = (∑ x, Finsupp.single (l x) 1) - _
  rw [he, add_tsub_cancel_left]
  rfl

def awaySome {I : Type u} (t : I) : {x : I // x ≠ t} ≃ away none (some t) where
  toFun x := ⟨some x.val,Option.some_ne_none _,fun h => x.property (Option.some.inj h)⟩
  invFun
    | ⟨none,h⟩ => False.elim (h.1 rfl)
    | ⟨some x,h⟩ => ⟨x,fun he => h.2 (congrArg some he)⟩
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨_|x,h⟩; exact False.elim (h.1 rfl); rfl

def possSome {I : Type u} {V : Type v} (l : I → V) (a b : V) :
    {t : I // l t = b} ≃ {t : Option I // t ≠ none ∧ prepend a l t = b} where
  toFun x := ⟨some x.val,Option.some_ne_none _,x.property⟩
  invFun
    | ⟨none,h⟩ => False.elim (h.1 rfl)
    | ⟨some x,h⟩ => ⟨x,h.2⟩
  left_inv _ := rfl
  right_inv x := by rcases x with ⟨_|x,h⟩; exact False.elim (h.1 rfl); rfl

theorem wick_add {V : Type v} [Fintype V] (rev : V → V) (hr : Function.Involutive rev)
    (a : V) (d : V →₀ ℕ) :
    wickNum rev (Finsupp.single a 1 + d) = d (rev a) * wickNum rev (d - Finsupp.single (rev a) 1) := by
  classical
  let l : Slots d → V := Sigma.fst
  have hd : labelDegree l=d := labelDegree_slots d
  have ho : labelDegree (prepend a l) = Finsupp.single a 1 + d := by rw [labelDegree_prepend,hd]
  rw [← wick_card rev (prepend a l) _ ho, Nat.card_congr (goodSplit rev hr (prepend a l) none), Nat.card_sigma]
  let J := {b : Option (Slots d) // b ≠ none ∧ prepend a l b = rev a}
  have hf (t : J) : Nat.card (Good rev (fun k : away none t.val => prepend a l k.val)) =
      wickNum rev (d - Finsupp.single (rev a) 1) := by
    rcases t with ⟨_|t,ht⟩
    · exact False.elim (ht.1 rfl)
    have he := Nat.card_congr (goodReindex rev (l := fun x : {x : Slots d // x ≠ t} => l x.val)
      (l' := fun x : away none (some t) => prepend a l x.val) (awaySome t) (fun _ => rfl))
    rw [← he]
    apply wick_card
    rw [labelDegree_remove,hd,show l t = rev a from ht.2]
  have hj : Fintype.card J = d (rev a) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (possSome l a (rev a)), ← labelDegree_apply,hd]
  calc
    _ = ∑ _ : J, wickNum rev (d - Finsupp.single (rev a) 1) := Finset.sum_congr rfl (fun t _ => hf t)
    _ = _ := by simp [hj]

def wickEval {V : Type v} (rev : V → V) : MvPolynomial V ℚ →ₗ[ℚ] ℚ :=
  (Finsupp.linearCombination ℚ (fun d => (wickNum rev d : ℚ))).comp
    (MvPolynomial.basisMonomials V ℚ).repr.toLinearMap

theorem wick_monomial {V : Type v} (rev : V → V) (d : V →₀ ℕ) (s : ℚ) :
    wickEval rev (MvPolynomial.monomial d s) = wickNum rev d * s := by
  change Finsupp.linearCombination ℚ (fun e => (wickNum rev e : ℚ)) (Finsupp.single d s) = _
  rw [Finsupp.linearCombination_single,smul_eq_mul,mul_comm]

theorem wick_IBP {V : Type v} [Fintype V] (rev : V → V) (hr : Function.Involutive rev) (a : V)
    (p : MvPolynomial V ℚ) :
    wickEval rev (MvPolynomial.X a * p) = wickEval rev (MvPolynomial.pderiv (rev a) p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d s =>
    change wickEval rev (MvPolynomial.monomial (Finsupp.single a 1) 1 * _) = _
    rw [MvPolynomial.monomial_mul, MvPolynomial.pderiv_monomial, wick_monomial, wick_monomial,
      wick_add rev hr]
    push_cast
    ring
  | add p q hp hq => rw [mul_add,map_add,map_add,map_add,hp,hq]

end
end X1Maps
namespace X1Maps
noncomputable section
universe u v w x
open Finset Equiv

abbrev Orbit {I : Type u} (f : Equiv.Perm I) := Quotient (Equiv.Perm.SameCycle.setoid f)

def orbitColor {I : Type u} [Finite I] (f : Equiv.Perm I) (A : Type v) :
    (Orbit f → A) ≃ {c : I → A // ∀ i, c (f i) = c i} where
  toFun c := ⟨fun i => c (Quotient.mk _ i), fun i => congrArg c (Quotient.sound (by
    change f.SameCycle (f i) i
    exact (Equiv.Perm.sameCycle_apply_left).mpr (Equiv.Perm.SameCycle.refl _ _)))⟩
  invFun c := Quotient.lift c.val (by
    intro a b h
    obtain ⟨n, rfl⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq (f := f) h
    clear h
    rw [Equiv.Perm.coe_pow]
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', c.property, ← ih])
  left_inv c := by funext x; induction x using Quotient.inductionOn; rfl
  right_inv _ := rfl

def relationColor {I : Type u} (r : I → I → Prop) (B : Type v) :
    (Quot r → B) ≃ {c : I → B // ∀ i j, r i j → c i = c j} where
  toFun c := ⟨fun i => c (Quot.mk r i),fun _ _ h => congrArg c (Quot.sound h)⟩
  invFun c := Quot.lift c.val c.property
  left_inv c := by funext x; induction x using Quot.ind; rfl
  right_inv _ := rfl

theorem connected_card {I : Type u} [Finite I] [Nonempty I] (r : I → I → Prop) :
    (∀ i j, Relation.EqvGen r i j) ↔ Nat.card (Quot r)=1 := by
  constructor
  · intro h
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩,Nonempty.map (Quot.mk r) ‹Nonempty I›⟩
    intro x y
    induction x using Quot.ind with | _ i =>
      induction y using Quot.ind with | _ j => exact Quot.eqvGen_sound (h i j)
  · intro h
    have hq : Subsingleton (Quot r) := (Nat.card_eq_one_iff_unique.mp h).1
    intro i j
    exact Quot.eqvGen_exact (hq.allEq _ _)

theorem orbit_card_min {I : Type u} [Fintype I] (f : Equiv.Perm I) (code : I → ℕ)
    (hc : Function.Injective code) :
    Nat.card {i : I // ∀ k : ℕ, code i ≤ code ((f : I → I)^[k] i)} = Nat.card (Orbit f) := by
  classical
  let minPt := fun i : I => ∀ k : ℕ, code i ≤ code ((f : I → I)^[k] i)
  have hmin {a : I} (ha : minPt a) {b : I} (hb : f.SameCycle a b) : code a ≤ code b := by
    obtain ⟨k,rfl⟩ := hb.exists_nat_pow_eq
    simpa only [Equiv.Perm.coe_pow] using ha k
  let toClass : Subtype minPt → Orbit f := fun x => Quotient.mk _ x.val
  apply Nat.card_congr (Equiv.ofBijective toClass ?_)
  constructor
  · intro x y h
    have hxy : f.SameCycle x.val y.val := Quotient.exact h
    exact Subtype.ext (hc (le_antisymm (hmin x.property hxy) (hmin y.property hxy.symm)))
  · intro c
    induction c using Quotient.inductionOn with
    | _ a =>
      let s := univ.filter (fun i => f.SameCycle a i)
      have hsa : a∈s := mem_filter.mpr ⟨mem_univ _,Equiv.Perm.SameCycle.refl _ _⟩
      obtain ⟨b,hb,hm⟩ := s.exists_min_image code ⟨a,hsa⟩
      have hab : f.SameCycle a b := (mem_filter.mp hb).2
      have he (k : ℕ) : f.SameCycle a ((f : I → I)^[k] b) := by
        rw [← Equiv.Perm.coe_pow]
        simpa only [Equiv.Perm.sameCycle_pow_right] using hab
      exact ⟨⟨b,fun k => hm _ (mem_filter.mpr ⟨mem_univ _,he k⟩)⟩,Quotient.sound hab.symm⟩

def edgeRel {I : Type u} {V : Type v} (vertex : I → V) (p : Pairs I) (a b : V) : Prop :=
  ∃ i, vertex i=a ∧ vertex (p i)=b

def flipLabel {A : Type w} {B : Type x} (v : B × A × A) : B × A × A :=
  (v.1,v.2.2,v.2.1)

def matrixLabel {I : Type u} {V : Type v} {A : Type w} {B : Type x}
    (vertex : I → V) (rot : Equiv.Perm I) (b : V → B) (c : I → A) (i : I) : B × A × A :=
  (b (vertex i),c i,c (rot i))

def Config {I : Type u} {V : Type v} (A : Type w) (B : Type x) (vertex : I → V) (rot : Equiv.Perm I) :=
  Σ b : V → B, Σ c : I → A, Good flipLabel (matrixLabel vertex rot b c)

def colorPair {I : Type u} {V : Type v} [Finite I] (A : Type w) (B : Type x)
    (vertex : I → V) (rot : Equiv.Perm I) :
    Config A B vertex rot ≃ Σ p : Pairs I, (Quot (edgeRel vertex p) → B) × (Orbit (p.perm.trans rot) → A) where
  toFun z := by
    let p := z.2.2.val
    let b := z.1
    let c := z.2.1
    have hb : ∀ x y, edgeRel vertex p x y → b x = b y := by
      rintro _ _ ⟨i,rfl,rfl⟩
      exact (congrArg Prod.fst (z.2.2.property i)).symm
    have hc : ∀ i, c ((p.perm.trans rot) i) = c i := fun i => congrArg (fun t => t.2.2) (z.2.2.property i)
    exact ⟨p,(relationColor _ B).symm ⟨b,hb⟩,(orbitColor _ A).symm ⟨c,hc⟩⟩
  invFun z := by
    let p := z.1
    let b := relationColor (edgeRel vertex p) B z.2.1
    let c := orbitColor (p.perm.trans rot) A z.2.2
    refine ⟨b.val,c.val,p,fun i => ?_⟩
    have hb := b.property _ _ ⟨i,rfl,rfl⟩
    have h1 : c.val (rot (p i))=c.val i := c.property i
    have h2 : c.val (rot i)=c.val (p i) := by
      have h := c.property (p i)
      change c.val (rot (p (p i))) = c.val (p i) at h
      rw [p.cancel i] at h
      exact h
    exact Prod.ext hb.symm (Prod.ext h2.symm h1)
  left_inv _ := rfl
  right_inv z := by
    rcases z with ⟨p,b,c⟩
    apply congrArg (Sigma.mk p)
    exact Prod.ext ((relationColor (edgeRel vertex p) B).symm_apply_apply b)
      ((orbitColor (p.perm.trans rot) A).symm_apply_apply c)

end
end X1Maps
namespace X1Maps
noncomputable section
universe u v w
open Finset
open scoped Classical

variable {A : Type u} {R : Type v} [Fintype A] [DecidableEq A] [CommSemiring R]

def pathProd (M : Matrix A A R) {n : ℕ} (i j : A) (c : Fin n → A) : R :=
  ∏ k : Fin (n+1), M (@Fin.cons n (fun _ => A) i c k) (@Fin.snoc n (fun _ => A) c j k)

private theorem sum_cons {n : ℕ} (F : (Fin (n+1) → A) → R) :
    ∑ c, F c = ∑ i : A, ∑ c : Fin n → A, F (Fin.cons i c) := by
  rw [← (Fin.consEquiv fun _ : Fin (n+1) => A).sum_comp F,Fintype.sum_prod_type]
  rfl

private theorem path_cons (M : Matrix A A R) (i j k : A) {n : ℕ} (c : Fin n → A) :
    pathProd M i j (Fin.cons k c) = M i k * pathProd M k j c := by
  unfold pathProd
  rw [Fin.prod_univ_succ,← Fin.cons_snoc_eq_snoc_cons]
  simp only [Fin.cons_zero,Fin.cons_succ]

theorem pow_path (M : Matrix A A R) (n : ℕ) (i j : A) :
    (M^(n+1)) i j = ∑ c : Fin n → A, pathProd M i j c := by
  induction n generalizing i j with
  | zero => simp [pathProd,Fin.snoc_zero]
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,sum_cons]
    apply sum_congr rfl
    intro k _
    rw [ih,Finset.mul_sum]
    apply sum_congr rfl
    intro c _
    exact (path_cons M i j k c).symm

theorem trace_path (M : Matrix A A R) (n : ℕ) :
    (M^n).trace = (Fintype.card A : R)^(if n=0 then 1 else 0) *
      ∑ c : Fin n → A, ∏ k, M (c k) (c (finRotate n k)) := by
  cases n with
  | zero => simp
  | succ n =>
    simp only [Nat.succ_ne_zero,if_false,pow_zero,one_mul,Matrix.trace,Matrix.diag_apply]
    rw [sum_cons]
    apply sum_congr rfl
    intro i _
    rw [pow_path]
    apply sum_congr rfl
    intro c _
    simp only [pathProd,Fin.snoc_eq_cons_rotate]

abbrev Darts {V : Type w} (d : V → ℕ) := Σ i : V, Fin (d i)

def turn {V : Type w} (d : V → ℕ) : Equiv.Perm (Darts d) :=
  Equiv.sigmaCongrRight (fun i => finRotate (d i))

def dartCurry {V : Type w} (d : V → ℕ) (A : Type u) :
    ((i : V) → Fin (d i) → A) ≃ (Darts d → A) where
  toFun c x := c x.1 x.2
  invFun c i k := c ⟨i,k⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem trace_product {V : Type w} [Fintype V] (d : V → ℕ) (M : V → Matrix A A R) :
    ∏ i, ((M i)^(d i)).trace =
      (Fintype.card A : R)^(∑ i, if d i=0 then 1 else 0) *
      ∑ c : Darts d → A, ∏ x, M x.1 (c x) (c (turn d x)) := by
  classical
  simp_rw [trace_path]
  rw [prod_mul_distrib,← Finset.prod_pow_eq_pow_sum,Fintype.prod_sum]
  congr 1
  rw [← (dartCurry d A).sum_comp]
  apply sum_congr rfl
  intro c _
  rw [Fintype.prod_sigma]
  rfl

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset
open scoped Classical
universe u v w x

instance {I : Type u} [Fintype I] : Fintype (Pairs I) := Fintype.ofFinite _

def entryMat (A : Type u) (B : Type v) (b : B) : Matrix A A (MvPolynomial (B × A × A) ℚ) :=
  fun i j => MvPolynomial.X (b,i,j)

theorem wick_variables {I : Type u} {V : Type v} [Fintype I] (rev : V → V) (l : I → V) :
    wickEval rev (∏ i, MvPolynomial.X (l i)) = (Nat.card (Good rev l) : ℚ) := by
  classical
  have h (s : Finset I) : (∏ i ∈ s, MvPolynomial.X (l i) : MvPolynomial V ℚ) =
      MvPolynomial.monomial (∑ i ∈ s,Finsupp.single (l i) 1) 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [prod_insert hi,sum_insert hi,ih]
      exact (MvPolynomial.monomial_mul (s := Finsupp.single (l i) 1) (a := (1:ℚ))
        (b := 1)).trans (by rw [mul_one])
  rw [h,wick_monomial,wick_card rev l (labelDegree l) rfl,mul_one]
  rfl

theorem config_count {I : Type u} {V : Type v} (A : Type w) (B : Type x)
    [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V] [Fintype A] [Fintype B] (vtx : I → V) (rot : Equiv.Perm I) :
    (∑ b : V → B, ∑ c : I → A, Nat.card (Good flipLabel (matrixLabel vtx rot b c))) =
      ∑ p : Pairs I, Nat.card B ^ Nat.card (Quot (edgeRel vtx p)) *
        Nat.card A ^ Nat.card (Orbit (p.perm.trans rot)) := by
  classical
  have h := Nat.card_congr (colorPair A B vtx rot)
  unfold Config at h
  simpa only [Nat.card_sigma,Nat.card_prod,Nat.card_fun] using h

def nullFaces {V : Type w} [Fintype V] (d : V → ℕ) : ℕ := by
  classical exact ∑ v, if d v=0 then 1 else 0

theorem trace_wick {V : Type w} {W : Type x} [Fintype V] [Fintype W] (d : V → ℕ)
    (label : V → W) (A : Type u) (B : Type v) [Fintype A] [DecidableEq A] [Fintype B] :
    (∑ b : W → B, wickEval flipLabel (∏ i, ((entryMat A B (b (label i)))^(d i)).trace)) =
      (Fintype.card A : ℚ) ^ nullFaces d *
      (∑ p : Pairs (Darts d), ((Nat.card B : ℚ) ^ Nat.card (Quot (edgeRel (label ∘ Sigma.fst) p))) *
        ((Nat.card A : ℚ) ^ Nat.card (Orbit (p.perm.trans (turn d))))) := by
  classical
  have hf (b : W → B) : wickEval flipLabel (∏ i, ((entryMat A B (b (label i)))^(d i)).trace) =
      (Fintype.card A : ℚ)^nullFaces d * ∑ c : Darts d → A,
         (Nat.card (Good flipLabel (matrixLabel (label ∘ Sigma.fst) (turn d) b c)) : ℚ) := by
    rw [trace_product]
    change wickEval flipLabel ((Fintype.card A : MvPolynomial (B × A × A) ℚ)^nullFaces d *
       ∑ c : Darts d → A, ∏ x, MvPolynomial.X (matrixLabel (label ∘ Sigma.fst) (turn d) b c x)) = _
    rw [show (Fintype.card A : MvPolynomial (B × A × A) ℚ)^nullFaces d =
      MvPolynomial.C ((Fintype.card A : ℚ)^nullFaces d) by simp, MvPolynomial.C_mul',
       map_smul, map_sum,smul_eq_mul]
    simp only [wick_variables]
  simp_rw [hf]
  rw [← Finset.mul_sum]
  congr 1
  exact_mod_cast config_count A B (label ∘ (Sigma.fst : Darts d → V)) (turn d)

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset
open scoped Classical
universe u v w
variable {A : Type u} {B : Type v} {V : Type w}

def matDer (k : V) (M : Matrix A A (MvPolynomial V ℚ)) : Matrix A A (MvPolynomial V ℚ) :=
  fun i j => MvPolynomial.pderiv k (M i j)

theorem matDer_mul [Fintype A] (k : V) (M N : Matrix A A (MvPolynomial V ℚ)) :
    matDer k (M*N) = matDer k M * N + M * matDer k N := by
  apply Matrix.ext
  intro i j
  simp only [matDer,Matrix.mul_apply,map_sum,Matrix.add_apply,Derivation.leibniz,smul_eq_mul,
    Finset.sum_add_distrib]
  rw [add_comm]
  apply congrArg (· + _)
  apply sum_congr rfl
  intro s _
  apply mul_comm

theorem matDer_pow [Fintype A] [DecidableEq A] (k : V) (M : Matrix A A (MvPolynomial V ℚ)) (n : ℕ) :
    matDer k (M^n) = ∑ r ∈ range n, M^r * matDer k M * M^(n-1-r) := by
  induction n with
  | zero =>
    ext i j
    by_cases h : i=j <;> simp [matDer,Matrix.one_apply,h]
  | succ n ih =>
    rw [pow_succ,matDer_mul,ih,Finset.sum_mul,sum_range_succ]
    simp only [Nat.add_sub_cancel,Nat.sub_self,pow_zero,mul_one]
    apply congrArg (· + _)
    apply sum_congr rfl
    intro r hr
    rw [mul_assoc,← pow_succ,show n-1-r+1=n-r by have := mem_range.mp hr; omega]

theorem matDer_entry [DecidableEq A] [DecidableEq B] (a b : B) (u v : A) :
    matDer (a,u,v) (entryMat A B b) = if a=b then Matrix.single u v 1 else 0 := by
  ext i j
  by_cases ha : a=b <;> by_cases hi : i=u <;> by_cases hj : j=v <;>
    simp [matDer,entryMat,MvPolynomial.pderiv_X,Pi.single_apply,Matrix.single,ha,hi,hj,
      eq_comm (a := a),eq_comm (a := u),eq_comm (a := v)]

theorem trace_matDer [Fintype A] (k : V) (M : Matrix A A (MvPolynomial V ℚ)) :
    MvPolynomial.pderiv k M.trace=(matDer k M).trace := by
  simp [Matrix.trace,matDer]

theorem pow_trace_der [Fintype A] [DecidableEq A] [DecidableEq B] (a b : B) (u v : A) (n : ℕ) :
    MvPolynomial.pderiv (a,u,v) (((entryMat A B b)^n).trace) =
      if a=b then n • ((entryMat A B b)^(n-1)) v u else 0 := by
  rw [trace_matDer,matDer_pow,matDer_entry]
  by_cases h : a=b
  · rw [if_pos h,if_pos h,Matrix.trace_sum]
    have he (r : ℕ) (hr : r∈range n) :
        (((entryMat A B b)^r * Matrix.single u v 1) * (entryMat A B b)^(n-1-r)).trace =
          ((entryMat A B b)^(n-1)) v u := by
      rw [Matrix.trace_mul_cycle,← pow_add,show n-1-r+r=n-1 by have := mem_range.mp hr; omega,
        Matrix.trace_mul_single]
      simp
    rw [sum_congr rfl he,sum_const,card_range]
  · simp [h]

private theorem mat_single_middle [Fintype A] [DecidableEq A] (M N : Matrix A A (MvPolynomial V ℚ))
    (u v i j : A) : (M * (Matrix.single u v (1 : MvPolynomial V ℚ) : Matrix A A _) * N) i j = M i u * N v j := by
  classical simp [Matrix.mul_apply,Matrix.single,ite_and,Finset.mul_sum,ite_mul,mul_ite]

theorem open_trace_der [Fintype A] [DecidableEq A] [DecidableEq B] (b : B) (n : ℕ) :
    (∑ i : A, ∑ j : A, MvPolynomial.pderiv (b,j,i) (((entryMat A B b)^n) j i)) =
      ∑ r ∈ range n, ((entryMat A B b)^r).trace * ((entryMat A B b)^(n-1-r)).trace := by
  let M := entryMat A B b
  have he (i j : A) :
      MvPolynomial.pderiv (b,j,i) ((M^n) j i) =
        ∑ r ∈ range n, (M^r) j j * (M^(n-1-r)) i i := by
    change matDer (b,j,i) (M^n) j i = _
    rw [matDer_pow]
    simp only [M,matDer_entry,if_true,Matrix.sum_apply,mat_single_middle]
  change (∑ i, ∑ j, MvPolynomial.pderiv (b,j,i) ((M^n) j i)) = _
  simp_rw [he]
  simp_rw [Finset.sum_comm (s := (univ : Finset A)) (t := range n)]
  apply sum_congr rfl
  intro r hr
  change _ = (∑ j : A, (M^r) j j) * ∑ i : A, (M^(n-1-r)) i i
  simp_rw [← Finset.sum_mul]
  rw [← Finset.mul_sum]

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset
open scoped Classical
universe u v w x
variable {A : Type u} {B : Type v} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

theorem wick_open (b : B) (n : ℕ) (F : MvPolynomial (B × A × A) ℚ) :
    wickEval flipLabel (((entryMat A B b)^(n+1)).trace * F) =
      wickEval flipLabel ((∑ r ∈ range n, ((entryMat A B b)^r).trace *
        ((entryMat A B b)^(n-1-r)).trace) * F) +
      wickEval flipLabel (∑ i : A, ∑ j : A, ((entryMat A B b)^n) j i *
        MvPolynomial.pderiv (b,j,i) F) := by
  let M := entryMat A B b
  have hp (i j : A) :
      wickEval flipLabel (M i j * (M^n) j i * F) =
        wickEval flipLabel ((MvPolynomial.pderiv (b,j,i) ((M^n) j i)) * F +
          (M^n) j i * MvPolynomial.pderiv (b,j,i) F) := by
    rw [mul_assoc]
    change wickEval flipLabel (MvPolynomial.X (b,i,j) * _) = _
    rw [wick_IBP (hr := fun _ => rfl)]
    apply congrArg
    rw [Derivation.leibniz]
    simp only [flipLabel]
    change (M^n) j i * _ + F * _ = _ * F + _
    ring
  have ht : (M^(n+1)).trace = ∑ i, ∑ j, M i j * (M^n) j i := by
    simp only [pow_succ',Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  change wickEval flipLabel ((M^(n+1)).trace*F) = _
  rw [ht]
  simp only [Finset.sum_mul,map_sum]
  simp_rw [hp,map_add,Finset.sum_add_distrib]
  congr 1
  have hh := congrArg (fun Z : MvPolynomial (B × A × A) ℚ => wickEval flipLabel (Z*F))
    (open_trace_der (A := A) b n)
  simpa only [Finset.sum_mul,map_sum] using hh

private theorem partialProduct {V : Type w} {I : Type x} [DecidableEq I] (s : Finset I)
    (f : I → MvPolynomial V ℚ) (k : V) :
    MvPolynomial.pderiv k (∏ i ∈ s,f i)=
      ∑ i ∈ s, MvPolynomial.pderiv k (f i)*(∏ j ∈ s.erase i,f j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,erase_insert hi,Derivation.leibniz,ih]
    simp only [smul_eq_mul,Finset.mul_sum]
    rw [add_comm]
    congr 1
    · apply mul_comm
    · apply sum_congr rfl
      intro j hj
      have hji : j≠i := by rintro rfl; exact hi hj
      rw [Finset.erase_insert_of_ne hji.symm,prod_insert (fun h => hi (Finset.mem_of_mem_erase h))]
      ring

theorem wick_other_traces {I : Type w} [DecidableEq I] (s : Finset I)
    (b : B) (n : ℕ) (c : I → B) (d : I → ℕ) :
    (∑ i : A, ∑ j : A, ((entryMat A B b)^n) j i *
      MvPolynomial.pderiv (b,j,i) (∏ k ∈ s,((entryMat A B (c k))^(d k)).trace)) =
      ∑ k ∈ s, if b=c k then (d k) •
        (((entryMat A B b)^(n+(d k-1))).trace *
         ∏ l ∈ s.erase k, ((entryMat A B (c l))^(d l)).trace) else 0 := by
  classical
  simp_rw [partialProduct,Finset.mul_sum,Finset.sum_comm (s := (univ : Finset A)) (t := s)]
  apply sum_congr rfl
  intro k hk
  by_cases he : b=c k
  · simp only [pow_trace_der,if_pos he,← he,nsmul_eq_mul]
    let M := entryMat A B b
    let P := ∏ l ∈ s.erase k,((entryMat A B (c l))^(d l)).trace
    have ht : (M^(n+(d k-1))).trace = ∑ i : A, ∑ j : A,
        (M^(d k-1)) i j * (M^n) j i := by
      rw [Nat.add_comm,pow_add]
      simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
    change (∑ i : A, ∑ j : A, (M^n) j i * ((d k : MvPolynomial _ ℚ) * (M^(d k-1)) i j * P)) =
      (d k : MvPolynomial _ ℚ)*((M^(n+(d k-1))).trace*P)
    rw [ht]
    simp only [Finset.sum_mul,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by ring))
  · simp [pow_trace_der,he]

end
end X1Maps
namespace X1Maps
noncomputable section
open scoped Classical
universe u v w x

def mergeMark {I : Type u} : Option (Option I) → Option I
  | none => none
  | some i => i

def edgeMap {D : Type u} {V : Type v} {W : Type w} (vertex : D → V) (p : Pairs D) (f : V → W) :
    Quot (edgeRel vertex p) → Quot (edgeRel (f ∘ vertex) p) :=
  Quot.lift (fun x => Quot.mk _ (f x)) (by
    rintro _ _ ⟨d,rfl,rfl⟩
    exact Quot.sound ⟨d,rfl,rfl⟩)

def cmpt {D : Type u} {V : Type v} (v : D → V) (p : Pairs D) := Quot.mk (edgeRel v p)

theorem cmpt_edge {D : Type u} {V : Type v} (v : D → V) (p : Pairs D) (i : D) :
    cmpt v p (v i)=cmpt v p (v (p i)) := Quot.sound ⟨i,rfl,rfl⟩

theorem merged_card {D : Type u} {I : Type v} (v : D → Option (Option I)) (p : Pairs D) :
    Nat.card (Quot (edgeRel (mergeMark ∘ v) p))=1 ↔
      ∀ i, cmpt v p i=cmpt v p none ∨ cmpt v p i=cmpt v p (some none) := by
  let Q := cmpt v p
  let R := cmpt (mergeMark ∘ v) p
  let H : Option (Option I) → Prop := fun i => Q i=Q none ∨ Q i=Q (some none)
  have hr (i : Option (Option I)) : H (some (mergeMark i)) ↔ H i := by cases i <;> simp [H,mergeMark]
  constructor
  · intro hh i
    let chk : Quot (edgeRel (mergeMark ∘ v) p) → Prop := Quot.lift (fun j => H (some j)) (by
      rintro _ _ ⟨d,rfl,rfl⟩
      apply propext
      change H (some (mergeMark (v d))) ↔ H (some (mergeMark (v (p d))))
      rw [hr,hr]
      change (Q (v d)=_ ∨ Q (v d)=_) ↔ (Q (v (p d))=_ ∨ Q (v (p d))=_)
      rw [show Q (v d)=Q (v (p d)) from cmpt_edge v p d])
    have he := congrArg chk ((Nat.card_eq_one_iff_unique.mp hh).1.allEq (R (mergeMark i)) (R none))
    change H (some (mergeMark i)) = H (some none) at he
    exact (hr i).mp (he.mpr (Or.inr rfl))
  · intro h
    have one (j : Option I) : R j=R none := by
      rcases h (some j) with he|he <;> exact congrArg (edgeMap v p mergeMark) he
    apply Nat.card_eq_one_iff_unique.mpr
    refine ⟨⟨?_⟩,⟨R none⟩⟩
    intro x y
    induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y => exact (one x).trans (one y).symm

structure Cut {D : Type u} {I : Type v} (v : D → Option (Option I)) (p : Pairs D) where
  side : Option (Option I) → Bool
  first : side none = false
  second : side (some none) = true
  respects : ∀ d, side (v d)=side (v (p d))
  conn : ∀ i j, side i=side j → cmpt v p i=cmpt v p j

def cutColor {D : Type u} {I : Type v} {v : D → Option (Option I)} {p : Pairs D} (s : Cut v p) :
    Quot (edgeRel v p) → Bool :=
  Quot.lift s.side (by rintro _ _ ⟨d,rfl,rfl⟩; exact s.respects d)

theorem cut_side {D : Type u} {I : Type v} {v : D → Option (Option I)} {p : Pairs D} (s : Cut v p)
    (i : Option (Option I)) : s.side i=true ↔ cmpt v p i=cmpt v p (some none) := by
  constructor
  · intro h; exact s.conn _ _ (h.trans s.second.symm)
  · intro h; exact (congrArg (cutColor s) h).trans s.second

instance {D : Type u} {I : Type v} {v : D → Option (Option I)} {p : Pairs D} :
    Subsingleton (Cut v p) where
  allEq s t := by
    have hf : s.side=t.side := by
      funext i
      apply Bool.eq_iff_iff.mpr
      rw [cut_side,cut_side]
    cases s; cases t; cases hf; rfl

theorem cut_exists {D : Type u} {I : Type v} (v : D → Option (Option I)) (p : Pairs D) :
    Nonempty (Cut v p) ↔ Nat.card (Quot (edgeRel (mergeMark ∘ v) p))=1 ∧
      Nat.card (Quot (edgeRel v p))≠1 := by
  let Q := cmpt v p
  constructor
  · rintro ⟨s⟩
    constructor
    · apply (merged_card _ _).mpr
      intro i
      cases he : s.side i with
      | false => exact Or.inl (s.conn _ _ (he.trans s.first.symm))
      | true => exact Or.inr ((cut_side s i).mp he)
    · intro h
      have he := (Nat.card_eq_one_iff_unique.mp h).1.allEq (Q none) (Q (some none))
      have hf : s.side none=true := (cut_side s none).mpr he
      rw [s.first] at hf
      contradiction
  · rintro ⟨h,hdis⟩
    have hcov := (merged_card _ _).mp h
    have hne : Q none ≠ Q (some none) := by
      intro he
      have hz (i) : Q i=Q none := (hcov i).elim id (fun hi => hi.trans he.symm)
      apply hdis
      apply Nat.card_eq_one_iff_unique.mpr
      refine ⟨⟨?_⟩,⟨Q none⟩⟩
      intro x y
      induction x using Quot.ind with | _ x =>
        induction y using Quot.ind with | _ y => exact (hz x).trans (hz y).symm
    let side := fun i => decide (Q i=Q (some none))
    refine ⟨⟨side,by simp [side,hne],by simp [side],?_,?_⟩⟩
    · intro d
      dsimp only [side]
      rw [show Q (v d)=Q (v (p d)) from cmpt_edge v p d]
    · intro i j hij
      have hi := hcov i
      have hj := hcov j
      change Q i=Q none ∨ Q i=Q (some none) at hi
      change Q j=Q none ∨ Q j=Q (some none) at hj
      change decide (Q i=Q (some none))=decide (Q j=Q (some none)) at hij
      rcases hi with hi|hi <;> rcases hj with hj|hj <;> change Q i=Q j <;>
        first | exact hi.trans hj.symm | (change Q i=_ at hi; change Q j=_ at hj; simp [hi,hj,hne] at hij)

end
end X1Maps
namespace X1Maps
noncomputable section
open scoped Classical
universe u v w

def Pairs.restrict {D : Type u} (p : Pairs D) (P : D → Prop) (h : ∀ i, P (p i) ↔ P i) :
    Pairs (Subtype P) where
  mate x := ⟨p x.val,(h _).mpr x.property⟩
  cancel x := Subtype.ext (p.cancel x.val)
  diff x e := p.diff _ (congrArg Subtype.val e)

def Pairs.sum {D : Type u} {E : Type v} (p : Pairs D) (q : Pairs E) : Pairs (D ⊕ E) where
  mate := Sum.map p.mate q.mate
  cancel x := by cases x with
                 | inl x => exact congrArg Sum.inl (p.cancel x)
                 | inr x => exact congrArg Sum.inr (q.cancel x)
  diff x e := by cases x with
                 | inl x => exact p.diff x (Sum.inl.inj e)
                 | inr x => exact q.diff x (Sum.inr.inj e)

def gluePair {D : Type u} (P : D → Prop) (p : Pairs (Subtype P)) (q : Pairs {x // ¬P x}) : Pairs D :=
  pairReindex (Equiv.sumCompl P) (p.sum q)

theorem glue_pos {D : Type u} (P : D → Prop) (p : Pairs (Subtype P)) (q : Pairs {x // ¬P x})
    (x : Subtype P) : gluePair P p q x.val=(p x).val := by
  change Equiv.sumCompl P ((p.sum q) ((Equiv.sumCompl P).symm x.val))=(p x).val
  rw [Equiv.sumCompl_symm_apply_of_pos x.property]
  rfl

theorem glue_neg {D : Type u} (P : D → Prop) (p : Pairs (Subtype P)) (q : Pairs {x // ¬P x})
    (x : {x // ¬P x}) : gluePair P p q x.val=(q x).val := by
  change Equiv.sumCompl P ((p.sum q) ((Equiv.sumCompl P).symm x.val))=(q x).val
  rw [Equiv.sumCompl_symm_apply_of_neg x.property]
  rfl

def pairCut {D : Type u} (P : D → Prop) :
    {p : Pairs D // ∀ x, P (p x) ↔ P x} ≃ Pairs (Subtype P) × Pairs {x // ¬P x} where
  toFun p := (p.val.restrict P p.property,p.val.restrict (fun x => ¬P x) (fun i => not_congr (p.property i)))
  invFun s := ⟨gluePair P s.1 s.2, fun x => by
    by_cases hx : P x
    · rw [show gluePair P s.1 s.2 x=(s.1 ⟨x,hx⟩).val from glue_pos _ _ _ ⟨x,hx⟩]
      exact iff_of_true (s.1 ⟨x,hx⟩).property hx
    · rw [show gluePair P s.1 s.2 x=(s.2 ⟨x,hx⟩).val from glue_neg _ _ _ ⟨x,hx⟩]
      exact iff_of_false (s.2 ⟨x,hx⟩).property hx⟩
  left_inv p := by
    apply Subtype.ext
    apply pairs_ext
    intro x
    by_cases hx : P x
    · exact glue_pos _ _ _ ⟨x,hx⟩
    · exact glue_neg _ _ _ ⟨x,hx⟩
  right_inv s := by
    apply Prod.ext
    · apply pairs_ext
      intro x
      exact Subtype.ext (glue_pos _ _ _ x)
    · apply pairs_ext
      intro x
      exact Subtype.ext (glue_neg _ _ _ x)

def restrictRel {V : Type v} (r : V → V → Prop) (P : V → Prop) (x y : Subtype P) : Prop := r x.val y.val

def partQuot {V : Type v} (r : V → V → Prop) (P : V → Prop)
    (h : ∀ x y, r x y → (P x ↔ P y)) :
    Quot r ≃ Quot (restrictRel r P) ⊕ Quot (restrictRel r fun i => ¬P i) := by
  let f (x : V) : Quot (restrictRel r P) ⊕ Quot (restrictRel r fun i => ¬P i) :=
    if hx : P x then Sum.inl (Quot.mk _ ⟨x,hx⟩) else Sum.inr (Quot.mk _ ⟨x,hx⟩)
  have hf (x y : V) (hxy : r x y) : f x=f y := by
    by_cases hx : P x
    · simp only [f,dif_pos hx,dif_pos ((h x y hxy).mp hx)]
      exact congrArg Sum.inl (Quot.sound hxy)
    · simp only [f,dif_neg hx,dif_neg (fun hy => hx ((h x y hxy).mpr hy))]
      exact congrArg Sum.inr (Quot.sound hxy)
  let forget (Q : V → Prop) : Quot (restrictRel r Q) → Quot r :=
    Quot.lift (fun i => Quot.mk r i.val) (fun x y hr => Quot.sound hr)
  refine ⟨Quot.lift f hf,Sum.elim (forget P) (forget fun i => ¬P i),?_,?_⟩
  · intro q
    induction q using Quot.ind with
    | _ x => by_cases hx : P x <;> simp [f,hx,forget]
  · intro q
    cases q with
    | inl q =>
      induction q using Quot.ind with | _ x =>
        simp [f,forget,x.property]
    | inr q =>
      induction q using Quot.ind with | _ x =>
        simp [f,forget,x.property]

theorem restrict_quot_iff {V : Type v} (r : V → V → Prop) (P : V → Prop)
    (h : ∀ x y, r x y → (P x ↔ P y)) (a b : Subtype P) :
    Quot.mk (restrictRel r P) a = Quot.mk (restrictRel r P) b ↔ Quot.mk r a.val = Quot.mk r b.val := by
  constructor
  · exact congrArg (Quot.lift (fun i : Subtype P => Quot.mk r i.val) (fun _ _ he => Quot.sound he))
  · intro he
    have hh := congrArg (partQuot r P h) he
    change (if ha : P a.val then Sum.inl (Quot.mk (restrictRel r P) ⟨a.val,ha⟩) else Sum.inr (Quot.mk (restrictRel r fun i => ¬P i) ⟨a.val,ha⟩)) =
      (if hb : P b.val then Sum.inl (Quot.mk (restrictRel r P) ⟨b.val,hb⟩) else Sum.inr (Quot.mk (restrictRel r fun i => ¬P i) ⟨b.val,hb⟩)) at hh
    rw [dif_pos a.property,dif_pos b.property] at hh
    exact Sum.inl.inj hh

def restrictPerm {D : Type u} (f : Equiv.Perm D) (P : D → Prop) (h : ∀ d, P (f d) ↔ P d) :
    Equiv.Perm (Subtype P) where
  toFun x := ⟨f x.val,(h _).mpr x.property⟩
  invFun x := ⟨f.symm x.val,(h _).mp (by simpa using x.property)⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x.val)
  right_inv x := Subtype.ext (f.apply_symm_apply x.val)

abbrev stepRel {D : Type u} (f : Equiv.Perm D) (x y : D) := f x=y

def orbitQuot {D : Type u} [Finite D] (f : Equiv.Perm D) : Orbit f ≃ Quot (stepRel f) where
  toFun := (orbitColor f _).symm ⟨Quot.mk (stepRel f), fun i => (Quot.sound (r := stepRel f) (a := i) rfl).symm⟩
  invFun := Quot.lift (Quotient.mk _) (by
    rintro a _ rfl
    exact Quotient.sound ((Equiv.Perm.sameCycle_apply_right).mpr (Equiv.Perm.SameCycle.refl f a)))
  left_inv x := by induction x using Quotient.inductionOn; rfl
  right_inv x := by induction x using Quot.ind; rfl

theorem orbit_cut {D : Type u} [Finite D] (f : Equiv.Perm D) (P : D → Prop)
    (h : ∀ d, P (f d) ↔ P d) : Nat.card (Orbit f) =
      Nat.card (Orbit (restrictPerm f P h)) +
        Nat.card (Orbit (restrictPerm f (fun d => ¬P d) (fun d => not_congr (h d)))) := by
  let r := stepRel f
  have hp (a b : D) (hr : r a b) : P a ↔ P b := hr ▸ (h a).symm
  have hr (Q : D → Prop) (hq : ∀ d, Q (f d) ↔ Q d) :
      restrictRel r Q = stepRel (restrictPerm f Q hq) := by
    funext a b
    apply propext
    exact ⟨fun he => Subtype.ext (show f a.val=b.val from he),fun he => congrArg Subtype.val he⟩
  rw [Nat.card_congr (orbitQuot f),Nat.card_congr (partQuot r P hp),Nat.card_sum,
    hr P h,hr (fun d => ¬P d) (fun d => not_congr (h d)),← Nat.card_congr (orbitQuot _),
    ← Nat.card_congr (orbitQuot _)]

end
end X1Maps
namespace X1Maps
noncomputable section
open scoped Classical
open Finset Polynomial
universe u v w

def allFaces {V : Type v} [Fintype V] (d : V → ℕ) (p : Pairs (Darts d)) : ℕ :=
  Nat.card (Orbit (p.perm.trans (turn d))) + nullFaces d

def numComp {V : Type v} {W : Type w} (d : V → ℕ) (label : V → W) (p : Pairs (Darts d)) : ℕ :=
  Nat.card (Quot (edgeRel (label ∘ Sigma.fst) p))

def colorPoly {V : Type v} [Fintype V] {W : Type w} (d : V → ℕ) (label : V → W) (m : ℕ) : Polynomial ℚ :=
  ∑ p : Pairs (Darts d), Polynomial.monomial (numComp d label p) ((m:ℚ)^(allFaces d p))

def vertexPoly {V : Type v} [Fintype V] {W : Type w} (d : V → ℕ) (label : V → W) : Polynomial ℚ :=
  ∑ p : Pairs (Darts d), if numComp d label p=1 then Polynomial.X^(allFaces d p) else 0

theorem colorPoly_eval {V : Type v} [Fintype V] {W : Type w} [Fintype W] (d : V → ℕ)
    (label : V → W) (m K : ℕ) : (colorPoly d label m).eval (K:ℚ) =
      ∑ b : W → Fin K, wickEval flipLabel (∏ i, ((entryMat (Fin m) (Fin K) (b (label i)))^(d i)).trace) := by
  rw [trace_wick,colorPoly,eval_finsetSum,Finset.mul_sum]
  simp only [eval_monomial,Nat.card_fin,Fintype.card_fin,allFaces,pow_add,numComp]
  exact sum_congr rfl (fun p _ => by ring)

theorem colorPoly_linear {V : Type v} [Fintype V] {W : Type w} (d : V → ℕ)
    (label : V → W) (m : ℕ) : (colorPoly d label m).coeff 1=(vertexPoly d label).eval (m:ℚ) := by
  simp only [colorPoly,vertexPoly,finsetSum_coeff,coeff_monomial,eval_finsetSum]
  apply sum_congr rfl
  intro p _
  by_cases he : numComp d label p=1 <;> simp [he]

theorem poly_nat_ext {p q : Polynomial ℚ} (h : ∀ n : ℕ, p.eval (n:ℚ)=q.eval (n:ℚ)) : p=q :=
  p.eq_of_infinite_eval_eq q ((Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    (by rintro _ ⟨n,rfl⟩; exact h n))

def dropMark {I : Type v} (k : I) : Option I → Option {i // i≠k}
  | none => none
  | some i => if h : i=k then none else some ⟨i,h⟩

def dropColors {I : Type v} {B : Type w} (k : I) :
    (Option {i // i≠k} → B) ≃ {c : Option I → B // c none=c (some k)} where
  toFun c := ⟨c ∘ dropMark k,by simp [dropMark]⟩
  invFun c := c.val ∘ Option.map Subtype.val
  left_inv c := by
    funext x
    cases x with
    | none => rfl
    | some x => simp [dropMark,x.property]
  right_inv c := by
    apply Subtype.ext
    funext x
    cases x with
    | none => rfl
    | some i =>
      by_cases h : i=k
      · subst i; simpa [dropMark] using c.property
      · simp [dropMark,h]

theorem prod_erase_sub {I : Type v} [Fintype I] [DecidableEq I] {R : Type w} [CommMonoid R]
    (k : I) (f : I → R) :
    ∏ i ∈ univ.erase k,f i = ∏ i : {i // i≠k},f i.val := by
  exact Finset.prod_subtype _ (fun i => by simp) _

theorem sum_if_sub {I : Type v} [Fintype I] {R : Type w} [AddCommMonoid R]
    (P : I → Prop) [DecidablePred P] (f : I → R) :
    (∑ i, if P i then f i else 0) = ∑ i : Subtype P,f i.val := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype _ (fun i => by simp) _

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset
open scoped Classical
universe u v w

def dRestrict {V : Type v} (d : V → ℕ) (P : V → Prop) : Subtype P → ℕ := fun i => d i.val

def partDart {V : Type v} (d : V → ℕ) (P : V → Prop) :
    Darts (dRestrict d P) ≃ {x : Darts d // P x.1} where
  toFun x := ⟨⟨x.1.val,x.2⟩,x.1.property⟩
  invFun x := ⟨⟨x.val.1,x.property⟩,x.val.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def keeps {V : Type v} {d : V → ℕ} (P : V → Prop) (p : Pairs (Darts d)) : Prop :=
  ∀ i, P (p i).1 ↔ P i.1

def piece {V : Type v} (d : V → ℕ) (P : V → Prop) (p : Pairs (Darts d)) (h : keeps P p) :
    Pairs (Darts (dRestrict d P)) :=
  pairReindex (partDart d P).symm (p.restrict (P ∘ Sigma.fst) h)

theorem piece_rel {V : Type v} (d : V → ℕ) (P : V → Prop) (p : Pairs (Darts d)) (h : keeps P p) :
    edgeRel Sigma.fst (piece d P p h) = restrictRel (edgeRel Sigma.fst p) P := by
  funext x y
  apply propext
  constructor
  · rintro ⟨⟨i,k⟩,hx,hy⟩
    change i=x at hx
    subst i
    exact ⟨⟨x.val,k⟩,rfl,congrArg Subtype.val hy⟩
  · rintro ⟨⟨i,k⟩,hx,hy⟩
    change i=x.val at hx
    subst i
    exact ⟨⟨x,k⟩,rfl,Subtype.ext hy⟩

theorem piece_cmpt {V : Type v} (d : V → ℕ) (P : V → Prop) (p : Pairs (Darts d)) (h : keeps P p)
    (a b : Subtype P) :
    cmpt Sigma.fst (piece d P p h) a=cmpt Sigma.fst (piece d P p h) b ↔
      cmpt Sigma.fst p a.val=cmpt Sigma.fst p b.val := by
  unfold cmpt
  rw [piece_rel]
  apply restrict_quot_iff
  rintro _ _ ⟨i,rfl,rfl⟩
  exact (h i).symm

def pieceEquiv {V : Type v} (d : V → ℕ) (P : V → Prop) :
    {p : Pairs (Darts d) // keeps P p} ≃
      Pairs (Darts (dRestrict d P)) × Pairs (Darts (dRestrict d fun i => ¬P i)) :=
  (pairCut (P ∘ Sigma.fst)).trans ((pairReindex (partDart d P).symm).prodCongr
    (pairReindex (partDart d (fun i => ¬P i)).symm))

theorem orbit_congr {D : Type u} {E : Type w} [Finite D] [Finite E] (f : Equiv.Perm D) (g : Equiv.Perm E)
    (e : D ≃ E) (he : ∀ d, e (f d)=g (e d)) : Nat.card (Orbit f)=Nat.card (Orbit g) := by
  rw [Nat.card_congr (orbitQuot f),Nat.card_congr (orbitQuot g)]
  apply Nat.card_congr
  apply Quot.congr e
  intro x y
  change (f x=y) ↔ g (e x)=e y
  rw [← he,e.injective.eq_iff]

theorem piece_orbit {V : Type v} [Fintype V] (d : V → ℕ) (P : V → Prop)
    (p : Pairs (Darts d)) (h : keeps P p) :
    Nat.card (Orbit ((piece d P p h).perm.trans (turn (dRestrict d P)))) =
      Nat.card (Orbit (restrictPerm (p.perm.trans (turn d)) (P ∘ Sigma.fst) h)) :=
  orbit_congr _ _ (partDart d P) (fun _ => Subtype.ext rfl)

theorem faces_cut {V : Type v} [Fintype V] (d : V → ℕ) (P : V → Prop) (p : Pairs (Darts d))
    (h : keeps P p) :
    allFaces d p = allFaces (dRestrict d P) (piece d P p h) +
      allFaces (dRestrict d (fun i => ¬P i)) (piece d (fun i => ¬P i) p (fun i => not_congr (h i))) := by
  unfold allFaces
  rw [piece_orbit d P p h, piece_orbit d (fun i => ¬P i) p (fun i => not_congr (h i)),
    orbit_cut (p.perm.trans (turn d)) (P ∘ Sigma.fst) (fun i => h i)]
  have hn : nullFaces (dRestrict d P)+nullFaces (dRestrict d (fun i => ¬P i))=nullFaces d :=
    Fintype.sum_subtype_add_sum_subtype P (fun v => if d v=0 then 1 else 0)
  rw [← hn]
  dsimp only [Function.comp_def]
  ac_rfl

theorem connected_cmpt {D : Type u} {V : Type v} [Nonempty V] (v : D → V) (p : Pairs D) :
    Nat.card (Quot (edgeRel v p))=1 ↔ ∀ a b, cmpt v p a=cmpt v p b := by
  constructor
  · intro h _ _; exact (Nat.card_eq_one_iff_unique.mp h).1.allEq _ _
  · intro h
    refine Nat.card_eq_one_iff_unique.mpr ⟨⟨?_⟩,Nonempty.map (cmpt v p) ‹Nonempty V›⟩
    intro x y
    induction x using Quot.ind with | _ x =>
      induction y using Quot.ind with | _ y => exact h x y

theorem piece_connected {V : Type v} (d : V → ℕ) (P : V → Prop) [Nonempty (Subtype P)]
    (p : Pairs (Darts d)) (h : keeps P p) :
    numComp (dRestrict d P) id (piece d P p h)=1 ↔
      ∀ a b : Subtype P, cmpt Sigma.fst p a.val=cmpt Sigma.fst p b.val := by
  change Nat.card (Quot (edgeRel Sigma.fst _))=1 ↔ _
  rw [connected_cmpt]
  exact forall_congr' (fun a => forall_congr' (fun b => piece_cmpt d P p h a b))

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u

def traceWord (m K : ℕ) (b : Fin K) (n : ℕ) :
    MvPolynomial (Fin K × Fin m × Fin m) ℚ := ((entryMat (Fin m) (Fin K) b)^n).trace

theorem root_fixed {I : Type u} [Fintype I] [DecidableEq I] (a : ℕ) (d : I → ℕ)
    (m K : ℕ) (b : Option I → Fin K) :
    wickEval flipLabel (traceWord m K (b none) (a+1) * ∏ i,traceWord m K (b (some i)) (d i)) =
      (∑ r ∈ range a, wickEval flipLabel (traceWord m K (b none) r *
        traceWord m K (b none) (a-1-r) * ∏ i,traceWord m K (b (some i)) (d i))) +
      ∑ k, if b none=b (some k) then (d k:ℚ) * wickEval flipLabel
        (traceWord m K (b none) (a+(d k-1)) * ∏ l ∈ univ.erase k,traceWord m K (b (some l)) (d l)) else 0 := by
  unfold traceWord
  rw [wick_open,wick_other_traces (s := univ)]
  simp only [Finset.sum_mul,map_sum]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro k _
  by_cases he : b none=b (some k)
  · rw [if_pos he,if_pos he,map_nsmul,nsmul_eq_mul]
  · simp only [if_neg he,map_zero]

private theorem eval_split {I : Type u} [Fintype I] [DecidableEq I] (p q : ℕ) (d : I → ℕ) (m K : ℕ) :
    (colorPoly (prepend p (prepend q d)) mergeMark m).eval (K:ℚ) =
      ∑ b : Option I → Fin K, wickEval flipLabel (traceWord m K (b none) p *
        traceWord m K (b none) q * ∏ i, traceWord m K (b (some i)) (d i)) := by
  rw [colorPoly_eval]
  simp only [Fintype.prod_option,prepend,mergeMark,traceWord,mul_assoc]
  apply sum_congr (by ext c; simp)
  intro c _
  rfl

private theorem eval_join {I : Type u} [Fintype I] [DecidableEq I] (a : ℕ) (d : I → ℕ)
    (m K : ℕ) (k : I) :
    (∑ b : Option I → Fin K, if b none=b (some k) then (d k:ℚ) * wickEval flipLabel
      (traceWord m K (b none) (a+(d k-1)) * ∏ l ∈ univ.erase k,traceWord m K (b (some l)) (d l)) else 0) =
    (d k : ℚ) * (colorPoly (prepend (a+(d k-1)) (fun l : {l // l≠k} => d l.val)) id m).eval (K:ℚ) := by
  rw [sum_if_sub,← (dropColors k).sum_comp,colorPoly_eval,Finset.mul_sum]
  apply sum_congr (by ext c; simp)
  intro c _
  simp only [dropColors,Function.comp_apply,Equiv.coe_fn_mk,prod_erase_sub,Fintype.prod_option,
    prepend,id_eq,traceWord]
  have hn (x : {i // i≠k}) : x.val≠k := x.property
  simp [dropMark,hn]

theorem raw_root {I : Type u} [Fintype I] [DecidableEq I] (a : ℕ) (d : I → ℕ) (m : ℕ) :
    colorPoly (prepend (a+1) d) id m =
      (∑ r ∈ range a, colorPoly (prepend r (prepend (a-1-r) d)) mergeMark m) +
      ∑ k, (d k : Polynomial ℚ) *
        colorPoly (prepend (a+(d k-1)) (fun l : {l // l≠k} => d l.val)) id m := by
  apply poly_nat_ext
  intro K
  rw [colorPoly_eval,eval_add,eval_finsetSum]
  simp only [Fintype.prod_option,prepend,id_eq]
  trans (∑ b : Option I → Fin K, wickEval flipLabel (traceWord m K (b none) (a+1) *
    ∏ i,traceWord m K (b (some i)) (d i)))
  · apply sum_congr (by ext c; simp)
    intro c _
    rfl
  simp_rw [root_fixed]
  rw [sum_add_distrib]
  apply congr
  · apply congrArg
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro r _
    exact (eval_split r (a-1-r) d m K).symm
  · rw [Finset.sum_comm,eval_finsetSum]
    apply sum_congr rfl
    intro k _
    rw [eval_mul,eval_natCast]
    exact eval_join a d m K k

theorem marked_root {I : Type u} [Fintype I] [DecidableEq I] (a : ℕ) (d : I → ℕ) :
    vertexPoly (prepend (a+1) d) id =
      (∑ r ∈ range a, vertexPoly (prepend r (prepend (a-1-r) d)) mergeMark) +
      ∑ k, (d k : Polynomial ℚ) *
        vertexPoly (prepend (a+(d k-1)) (fun l : {l // l≠k} => d l.val)) id := by
  apply poly_nat_ext
  intro m
  have h := congrArg (fun P : Polynomial ℚ => P.coeff 1) (raw_root a d m)
  simp only [coeff_add,finsetSum_coeff,← Polynomial.C_eq_natCast,coeff_C_mul,colorPoly_linear] at h
  simpa only [eval_add,eval_finsetSum,eval_mul,eval_natCast] using h

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u
abbrev Marks (I : Type u) := Option (Option I)
abbrev Separation (I : Type u) := {s : Marks I → Bool // s none=false ∧ s (some none)=true}

def leftSide {I : Type u} (s : Separation I) (v : Marks I) := s.val v=false

def separated {I : Type u} (d : Marks I → ℕ) (s : Separation I) (p : Pairs (Darts d)) : Prop :=
  keeps (leftSide s) p ∧ ∀ a b, s.val a=s.val b → cmpt Sigma.fst p a=cmpt Sigma.fst p b

private theorem bool_eq_false_iff (a b : Bool) : (a=false ↔ b=false) ↔ a=b := by cases a <;> cases b <;> simp

def separationFiber {I : Type u} (d : Marks I → ℕ) (p : Pairs (Darts d)) :
    {s : Separation I // separated d s p} ≃ Cut Sigma.fst p where
  toFun s := {
    side := s.val.val
    first := s.val.property.1
    second := s.val.property.2
    respects := fun i => ((bool_eq_false_iff _ _).mp (s.property.1 i)).symm
    conn := s.property.2 }
  invFun t := ⟨⟨t.side,t.first,t.second⟩,fun i => (bool_eq_false_iff _ _).mpr (t.respects i).symm,t.conn⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem split_test {I : Type u} [Fintype I] (d : Marks I → ℕ) (p : Pairs (Darts d))
    (F : Polynomial ℚ) :
    (if numComp d mergeMark p=1 then F else 0) = (if numComp d id p=1 then F else 0) +
      ∑ s : Separation I, if separated d s p then F else 0 := by
  have hcov : numComp d id p=1 → numComp d mergeMark p=1 := by
    intro he
    apply (merged_card Sigma.fst p).mpr
    intro i
    exact Or.inl ((Nat.card_eq_one_iff_unique.mp he).1.allEq _ _)
  have hsum : (∑ s : Separation I, if separated d s p then F else 0) =
      (Nat.card (Cut Sigma.fst p)) • F := by
    rw [sum_if_sub,Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,
      Nat.card_congr (separationFiber d p)]
  rw [hsum]
  by_cases ht : numComp d mergeMark p=1 ∧ numComp d id p≠1
  · have hne := (cut_exists Sigma.fst p).mpr ht
    rw [Nat.card_eq_one_iff_unique.mpr ⟨inferInstance,hne⟩,if_pos ht.1,if_neg ht.2,one_smul,zero_add]
  · haveI : IsEmpty (Cut Sigma.fst p) := not_nonempty_iff.mp (fun h => ht ((cut_exists _ _).mp h))
    simp only [Nat.card_eq_zero.mpr (Or.inl (inferInstance : IsEmpty (Cut Sigma.fst p))),zero_smul,add_zero]
    by_cases hc : numComp d id p=1
    · rw [if_pos hc,if_pos (hcov hc)]
    · rw [if_neg hc,if_neg (fun hm => ht ⟨hm,hc⟩)]

abbrev ConnPairs {V : Type u} (d : V → ℕ) := {p : Pairs (Darts d) // numComp d id p=1}

theorem both_parts {I : Type u} (d : Marks I → ℕ) (s : Separation I) (p : Pairs (Darts d))
    (h : keeps (leftSide s) p) :
    (numComp _ id (piece d (leftSide s) p h)=1 ∧
      numComp _ id (piece d (fun i => ¬leftSide s i) p (fun i => not_congr (h i)))=1) ↔
      ∀ a b, s.val a=s.val b → cmpt Sigma.fst p a=cmpt Sigma.fst p b := by
  haveI : Nonempty (Subtype (leftSide s)) := ⟨⟨none,s.property.1⟩⟩
  haveI : Nonempty {i // ¬leftSide s i} := ⟨⟨some none,by simp [leftSide,s.property.2]⟩⟩
  rw [piece_connected d (leftSide s) p h,
    piece_connected d (fun i => ¬leftSide s i) p (fun i => not_congr (h i))]
  constructor
  · rintro ⟨hl,hr⟩ a b hab
    by_cases ha : leftSide s a
    · exact hl ⟨a,ha⟩ ⟨b,hab.symm.trans ha⟩
    · exact hr ⟨a,ha⟩ ⟨b,fun hb => ha (hab.trans hb)⟩
  · intro hc
    constructor
    · intro a b; exact hc _ _ (a.property.trans b.property.symm)
    · intro a b
      apply hc
      apply (bool_eq_false_iff _ _).mp
      exact iff_of_false a.property b.property

def sepPairs {I : Type u} (d : Marks I → ℕ) (s : Separation I) :
    {p : Pairs (Darts d) // separated d s p} ≃
      ConnPairs (dRestrict d (leftSide s)) × ConnPairs (dRestrict d fun i => ¬leftSide s i) := by
  let e := pieceEquiv d (leftSide s)
  let eqv := Equiv.subtypeEquiv (p := fun p : {p : Pairs (Darts d) // keeps (leftSide s) p} =>
      ∀ a b, s.val a=s.val b → cmpt Sigma.fst p.val a=cmpt Sigma.fst p.val b)
    (q := fun z => numComp _ id z.1=1 ∧ numComp _ id z.2=1) e
    (fun p => (both_parts d s p.val p.property).symm)
  exact (Equiv.subtypeSubtypeEquivSubtypeInter (keeps (leftSide s))
    (fun p : Pairs (Darts d) => ∀ a b, s.val a=s.val b → cmpt Sigma.fst p a=cmpt Sigma.fst p b)).symm.trans
    (eqv.trans (Equiv.subtypeProdEquivProd
      (p := fun x : Pairs (Darts (dRestrict d (leftSide s))) => numComp _ id x=1)
      (q := fun x : Pairs (Darts (dRestrict d (fun i => ¬leftSide s i))) => numComp _ id x=1)))

theorem vertexPoly_conn {V : Type u} [Fintype V] (d : V → ℕ) :
    vertexPoly d id=∑ p : ConnPairs d, X^(allFaces d p.val) := by
  unfold vertexPoly
  apply sum_if_sub

set_option maxHeartbeats 700000 in
private theorem cut_weight {I : Type u} [Fintype I] (d : Marks I → ℕ) (s : Separation I) :
    (∑ p : Pairs (Darts d), if separated d s p then (X:Polynomial ℚ)^(allFaces d p) else 0) =
      vertexPoly (dRestrict d (leftSide s)) id * vertexPoly (dRestrict d (fun i => ¬leftSide s i)) id := by
  let dl := dRestrict d (leftSide s)
  let dr := dRestrict d (fun i => ¬leftSide s i)
  let f := fun z : ConnPairs dl × ConnPairs dr =>
    (X:Polynomial ℚ)^(allFaces dl z.1.val)*X^(allFaces dr z.2.val)
  rw [sum_if_sub]
  calc
    _ = ∑ p : {p // separated d s p},f (sepPairs d s p) := by
      apply sum_congr rfl
      intro p _
      rw [faces_cut d (leftSide s) p.val p.property.1,pow_add]
      rfl
    _ = ∑ z, f z := (sepPairs d s).sum_comp f
    _ = _ := by
      rw [Fintype.sum_prod_type,vertexPoly_conn,vertexPoly_conn,Finset.sum_mul]
      simp only [Finset.mul_sum,f,dl,dr]

theorem split_weight {I : Type u} [Fintype I] (d : Marks I → ℕ) :
    vertexPoly d mergeMark = vertexPoly d id +
      ∑ s : Separation I, vertexPoly (dRestrict d (leftSide s)) id *
        vertexPoly (dRestrict d (fun i => ¬leftSide s i)) id := by
  unfold vertexPoly
  conv_lhs => enter [2,p]; rw [split_test d p]
  rw [sum_add_distrib]
  apply congrArg (_ + ·)
  rw [Finset.sum_comm]
  exact sum_congr rfl (fun s _ => cut_weight d s)

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u v

abbrev LP := LaurentPolynomial ℚ
abbrev powTag (z : ℤ) : LP := LaurentPolynomial.T z

def offset {V : Type u} [Fintype V] (d : V → ℕ) : ℤ :=
  4+(∑ i,(d i:ℤ))-2*(Fintype.card V : ℤ)

def graded {V : Type u} [Fintype V] (d : V → ℕ) : LP :=
  powTag (offset d) * Polynomial.aeval (powTag (-2)) (vertexPoly d id)

theorem offset_prepend {V : Type u} [Fintype V] (n : ℕ) (d : V → ℕ) :
    offset (prepend n d) = offset d + (n:ℤ)-2 := by
  simp only [offset,Fintype.sum_option,prepend,Fintype.card_option,Nat.cast_add_one]
  ring

theorem offset_parts {V : Type u} [Fintype V] (d : V → ℕ) (P : V → Prop) :
    offset (dRestrict d P) + offset (dRestrict d (fun i => ¬P i)) = offset d + 4 := by
  have hs := Fintype.sum_subtype_add_sum_subtype P (fun i => (d i:ℤ))
  have hn : Fintype.card (Subtype P) + Fintype.card {i // ¬P i} = Fintype.card V := by
    simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)
  have hc : (Fintype.card (Subtype P):ℤ)+(Fintype.card {i // ¬P i}:ℤ)=(Fintype.card V:ℤ) := by exact_mod_cast hn
  unfold offset dRestrict
  linear_combination (norm := ring_nf) hs - 2*hc

theorem offset_join {I : Type u} [Fintype I] [DecidableEq I] (a : ℕ) (d : I → ℕ)
    (k : I) (hk : 0<d k) :
    offset (prepend (a+1) d)=offset (prepend (a+(d k-1)) (fun l : {l // l≠k} => d l.val)) := by
  have hs := Fintype.sum_eq_add_sum_subtype_ne (fun i => (d i:ℤ)) k
  have hn := Fintype.card_congr (Equiv.optionSubtypeNe k)
  rw [Fintype.card_option] at hn
  rw [offset_prepend,offset_prepend]
  unfold offset
  push_cast
  omega

private theorem quotient_without_edges {D : Type u} {V : Type v} [IsEmpty D] (v : D → V) (p : Pairs D) :
    Nat.card (Quot (edgeRel v p)) = Nat.card V := by
  apply Nat.card_congr
  refine ⟨Quot.lift id (by rintro _ _ ⟨x,_,_⟩; exact isEmptyElim x),Quot.mk _,?_,fun _ => rfl⟩
  intro x
  induction x using Quot.ind; rfl

theorem vertex_zero {V : Type u} [Fintype V] :
    vertexPoly (fun _ : V => 0) id=if Fintype.card V=1 then X else 0 := by
  let d := fun _ : V => 0
  haveI : IsEmpty (Darts d) := ⟨fun i => Fin.elim0 i.2⟩
  let p : Pairs (Darts d) := ⟨id,fun _ => rfl,fun i => isEmptyElim i⟩
  haveI : Unique (Pairs (Darts d)) := ⟨⟨p⟩,fun q => pairs_ext (fun i => isEmptyElim i)⟩
  change (∑ q : Pairs (Darts d), if numComp d id q=1 then X^(allFaces d q) else 0)=_
  rw [Fintype.sum_unique]
  have hc : numComp d id p=Fintype.card V :=
    (quotient_without_edges (id ∘ Sigma.fst) p).trans Nat.card_eq_fintype_card
  have ho : IsEmpty (Orbit (p.perm.trans (turn d))) :=
    ⟨fun z => Quotient.inductionOn z (fun i => isEmptyElim i)⟩
  have hf : allFaces d p=Fintype.card V := by
    rw [allFaces,Nat.card_eq_zero.mpr (Or.inl ho),zero_add]; simp [nullFaces,d]
  rw [show (default : Pairs (Darts d))=p from Subsingleton.elim _ _]
  change (if numComp d id p=1 then X^(allFaces d p) else 0)=_
  rw [hc,hf]
  split_ifs with h
  · rw [h,pow_one]
  · rfl

theorem vertex_vanish {V : Type u} [Fintype V] (d : V → ℕ) (a b : V) (ha : d a=0) (hb : b≠a) :
    vertexPoly d id=0 := by
  unfold vertexPoly
  apply Finset.sum_eq_zero
  intro p _
  apply if_neg
  intro hc
  let obs : Quot (edgeRel (id ∘ Sigma.fst) p) → Prop := Quot.lift (fun i => i=a) (by
    rintro _ _ ⟨i,rfl,rfl⟩
    have hn (x : Darts d) : x.1 ≠ a := by
      intro hx
      have hpos := Nat.zero_lt_of_lt x.2.isLt
      exact (Nat.ne_of_gt hpos) ((congrArg d hx).trans ha)
    change (i.1=a) = ((p i).1=a)
    simp [hn])
  have h := congrArg obs ((Nat.card_eq_one_iff_unique.mp hc).1.allEq
    (Quot.mk (edgeRel (id ∘ Sigma.fst) p) a) (Quot.mk _ b))
  exact hb (h.mp rfl)

theorem grade_zero {V : Type u} [Fintype V] :
    graded (fun _ : V => 0) = if Fintype.card V=1 then 1 else 0 := by
  rw [graded,vertex_zero]
  split_ifs with h
  · rw [Polynomial.aeval_X,show offset (fun _ : V => 0)=2 by simp [offset,h],
      show powTag 2 * powTag (-2)=powTag (2 + (-2)) from (LaurentPolynomial.T_add ..).symm]
    exact LaurentPolynomial.T_zero
  · simp

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u v w

theorem tag_add (a b : ℤ) : powTag (a+b)=powTag a*powTag b := LaurentPolynomial.T_add ..

def twoGrade {I : Type u} [Fintype I] (d : Marks I → ℕ) : LP :=
  powTag 4 * graded d + ∑ s : Separation I,
    graded (dRestrict d (leftSide s)) * graded (dRestrict d (fun i => ¬leftSide s i))

private theorem grade_split_term {I : Type u} [Fintype I] (d : Marks I → ℕ) :
    powTag (4+offset d) * Polynomial.aeval (powTag (-2)) (vertexPoly d mergeMark) =
      twoGrade d := by
  unfold twoGrade
  rw [split_weight,map_add,map_sum,mul_add,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · rw [graded,tag_add,mul_assoc]
  · apply sum_congr rfl
    intro s _
    rw [map_mul,show 4+offset d=offset (dRestrict d (leftSide s))+
        offset (dRestrict d (fun i => ¬leftSide s i)) from
        (add_comm ..).trans (offset_parts d (leftSide s)).symm,tag_add]
    unfold graded
    ring

set_option maxHeartbeats 600000 in
theorem graded_root {I : Type u} [Fintype I] [DecidableEq I] (a : ℕ) (d : I → ℕ) :
    graded (prepend (a+1) d) =
      (∑ r ∈ range a, twoGrade (prepend r (prepend (a-1-r) d))) +
      ∑ k, (d k : LP)*graded (prepend (a+(d k-1)) (fun l : {l // l≠k} => d l.val)) := by
  conv_lhs => rw [graded,marked_root,map_add,map_sum,map_sum,mul_add,Finset.mul_sum,Finset.mul_sum]
  apply congrArg₂ (·+·)
  · apply sum_congr rfl
    intro r hr
    have hO : offset (prepend (a+1) d)=4+offset (prepend r (prepend (a-1-r) d)) := by
      simp only [offset_prepend,Nat.cast_add_one]
      have := mem_range.mp hr
      omega
    rw [hO]
    exact grade_split_term (prepend r (prepend (a-1-r) d))
  · apply sum_congr rfl
    intro k _
    rw [map_mul,map_natCast]
    rcases eq_or_lt_of_le (Nat.zero_le (d k)) with h|h
    · simp [← h]
    · rw [offset_join a d k h,graded]
      ring

def pullChoices {V : Type u} {W : Type v} (e : V ≃ W) (A : Type w) : (W → A) ≃ (V → A) where
  toFun c := c ∘ e
  invFun c := c ∘ e.symm
  left_inv c := by funext i; simp
  right_inv c := by funext i; simp

theorem color_reindex {V : Type u} {W : Type v} [Fintype V] [Fintype W] (e : V ≃ W)
    (d : W → ℕ) (m : ℕ) : colorPoly (d ∘ e) id m=colorPoly d id m := by
  apply poly_nat_ext
  intro K
  rw [colorPoly_eval,colorPoly_eval,← (pullChoices e (Fin K)).sum_comp]
  apply sum_congr (by ext c; simp)
  intro c _
  apply congrArg (wickEval flipLabel)
  exact e.prod_comp (fun j => ((entryMat (Fin m) (Fin K) (c j))^(d j)).trace)

theorem vertex_reindex {V : Type u} {W : Type v} [Fintype V] [Fintype W] (e : V ≃ W)
    (d : W → ℕ) : vertexPoly (d ∘ e) id=vertexPoly d id := by
  apply poly_nat_ext
  intro m
  rw [← colorPoly_linear,← colorPoly_linear,color_reindex]

theorem graded_reindex {V : Type u} {W : Type v} [Fintype V] [Fintype W] (e : V ≃ W)
    (d : W → ℕ) : graded (d ∘ e)=graded d := by
  unfold graded offset
  rw [vertex_reindex,Fintype.card_congr e]
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun i => (d i:ℤ))]

def genusEmb : Polynomial ℚ →ₐ[ℚ] LP := Polynomial.aeval (powTag 4)

theorem genusEmb_coeff (P : Polynomial ℚ) (k : ℕ) :
    (genusEmb P).coeff (4*(k:ℤ))=P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp,hq,AddMonoidAlgebra.coeff_add]
  | monomial n c =>
    rw [genusEmb,Polynomial.aeval_monomial,Polynomial.coeff_monomial,LaurentPolynomial.T_pow]
    change (LaurentPolynomial.C c * LaurentPolynomial.T ((n:ℤ)*4)).coeff _ = _
    rw [← LaurentPolynomial.single_eq_C_mul_T]
    rw [AddMonoidAlgebra.coeff_single_apply]
    by_cases h : n=k
    · simp [h,mul_comm]
    · rw [if_neg h,if_neg (by omega : ¬(n:ℤ)*4=4*k)]

theorem genusEmb_inj : Function.Injective genusEmb := by
  intro P Q h
  ext k
  rw [← genusEmb_coeff,← genusEmb_coeff,h]

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u

def sizeD {I : Type u} [Fintype I] (d : I → ℕ) := ∑ i,d i

theorem size_prepend {I : Type u} [Fintype I] (n : ℕ) (d : I → ℕ) :
    sizeD (prepend n d)=n+sizeD d := by simp [sizeD,Fintype.sum_option,prepend]

theorem size_restrict {I : Type u} [Fintype I] (d : I → ℕ) (P : I → Prop) :
    sizeD (dRestrict d P) ≤ sizeD d :=
  Nat.le.intro ((Fintype.sum_subtype_add_sum_subtype P d).symm.symm)

private theorem genus_range_ind (N : ℕ) :
    ∀ {I : Type u} [Fintype I] (d : I → ℕ), sizeD d=N → graded d∈genusEmb.range := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro I inst d hd
    by_cases hz : ∀ i, d i=0
    · have he : d=fun _ => 0 := funext hz
      rw [he,grade_zero]
      split_ifs <;> simp
    obtain ⟨i,hi⟩ := Classical.not_forall.mp hz
    let e := Equiv.optionSubtypeNe i
    let ds := fun j : {j // j≠i} => d j.val
    have he : d ∘ e=prepend (d i) ds := by funext j; cases j <;> rfl
    have hs : d i+sizeD ds=N := by
      rw [← hd]
      exact (Fintype.sum_eq_add_sum_subtype_ne d i).symm
    obtain ⟨a,ha⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [← graded_reindex e d,he,ha,graded_root]
    rw [ha] at hs
    apply add_mem
    · apply sum_mem
      intro r hr
      let w := prepend r (prepend (a-1-r) ds)
      have hw : sizeD w<N := by
        dsimp only [w]
        rw [size_prepend,size_prepend]
        have := mem_range.mp hr
        omega
      apply add_mem
      · apply mul_mem
        · exact genusEmb.mem_range.mpr ⟨X,Polynomial.aeval_X _⟩
        · exact ih (sizeD w) hw w rfl
      · apply sum_mem
        intro s _
        apply mul_mem
        · exact ih _ ((size_restrict w (leftSide s)).trans_lt hw) _ rfl
        · apply ih _ ((size_restrict w (fun j => ¬leftSide s j)).trans_lt hw)
          unfold sizeD
          apply sum_congr (by ext z; simp)
          intro z _
          rfl
    · apply sum_mem
      intro k _
      by_cases hk : ds k=0
      · simp [hk]
      · apply mul_mem (Subalgebra.natCast_mem _ _)
        let w := prepend (a+(ds k-1)) (fun l : {l // l≠k} => ds l.val)
        have hw : sizeD w < N := by
          have he' := Fintype.sum_eq_add_sum_subtype_ne ds k
          change sizeD ds=ds k+sizeD (fun l : {l // l≠k} => ds l.val) at he'
          dsimp only [w]
          rw [size_prepend]
          omega
        exact ih _ hw w rfl

theorem genus_range {V : Type u} [Fintype V] (d : V → ℕ) : ∃ P, genusEmb P=graded d :=
  genusEmb.mem_range.mp (genus_range_ind (sizeD d) d rfl)

def genusPoly {V : Type u} [Fintype V] (d : V → ℕ) : Polynomial ℚ :=
  Classical.choose (genus_range d)

theorem genusPoly_spec {V : Type u} [Fintype V] (d : V → ℕ) :
    genusEmb (genusPoly d)=graded d := Classical.choose_spec (genus_range d)

theorem genus_reindex {V W : Type u} [Fintype V] [Fintype W] (e : V ≃ W) (d : W → ℕ) :
    genusPoly (d ∘ e)=genusPoly d := by
  apply genusEmb_inj
  rw [genusPoly_spec,genusPoly_spec,graded_reindex]

def twoGenus {I : Type u} [Fintype I] (d : Marks I → ℕ) : Polynomial ℚ :=
  X*genusPoly d + ∑ s : Separation I,
    genusPoly (dRestrict d (leftSide s))*genusPoly (dRestrict d (fun i => ¬leftSide s i))

theorem genusEmb_two {I : Type u} [Fintype I] (d : Marks I → ℕ) :
    genusEmb (twoGenus d)=twoGrade d := by
  simp only [twoGenus,twoGrade,map_add,map_sum,map_mul,genusPoly_spec,
    show genusEmb X=powTag 4 from Polynomial.aeval_X _]

theorem genus_root {I : Type u} [Fintype I] [DecidableEq I] (a : ℕ) (d : I → ℕ) :
    genusPoly (prepend (a+1) d) =
      (∑ r ∈ range a, twoGenus (prepend r (prepend (a-1-r) d))) +
      ∑ k, (d k : Polynomial ℚ)*genusPoly (prepend (a+(d k-1)) (fun l : {l // l≠k} => d l.val)) := by
  apply genusEmb_inj
  simp only [genusPoly_spec,genusEmb_two,map_add,map_sum,map_mul,map_natCast]
  exact graded_root a d

theorem genus_zero {V : Type u} [Fintype V] :
    genusPoly (fun _ : V => 0)=if Fintype.card V=1 then 1 else 0 := by
  apply genusEmb_inj
  rw [genusPoly_spec,grade_zero]
  split_ifs <;> simp

theorem genus_vanish {V : Type u} [Fintype V] (d : V → ℕ) (a b : V) (ha : d a=0) (hb : b≠a) :
    genusPoly d=0 := by
  apply genusEmb_inj
  rw [genusPoly_spec,graded,vertex_vanish d a b ha hb,map_zero,map_zero,mul_zero]

end
end X1Maps
namespace X1Maps
noncomputable section
open OMA.S_arxiv_2505_01633
open scoped Classical

def toSite (v j : ℕ) : Darts (fun _ : Fin j => 2*v) ≃ HalfEdge v j where
  toFun x := (x.1,x.2)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem site_inj {v j : ℕ} : Function.Injective (@code v j) := by
  rintro ⟨i,k⟩ ⟨j,l⟩ h
  change (i:ℕ)*(2*v)+k=(j:ℕ)*(2*v)+l at h
  have hk : k.val=l.val := by
    have he := congrArg (fun z => z % (2*v)) h
    simpa only [Nat.add_mod,Nat.mul_mod_left,Nat.mul_mod_right,zero_add,
      Nat.mod_eq_of_lt k.isLt,Nat.mod_eq_of_lt l.isLt] using he
  have hi : (i:ℕ)*(2*v)=(j:ℕ)*(2*v) := by omega
  have hp : 0<2*v := (Nat.zero_le k.val).trans_lt k.isLt
  exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hp hi)) (Fin.ext hk)

def sitePerm (v j : ℕ) (p : Pairs (Darts (fun _ : Fin j => 2*v))) :
    Equiv.Perm (HalfEdge v j) := (pairReindex (toSite v j) p).perm

private theorem site_step (v j : ℕ) (p : Pairs (Darts (fun _ : Fin j => 2*v)))
    (x : Darts (fun _ : Fin j => 2*v)) :
    faceStep (sitePerm v j p) (toSite v j x) =
      toSite v j ((p.perm.trans (turn (fun _ : Fin j => 2*v))) x) := by
  change ((p x).1, ⟨((p x).2.val+1)%(2*v),_⟩) = ((p x).1,finRotate (2*v) (p x).2)
  congr 1
  apply Fin.ext
  letI := (p x).2.neZero
  rw [finRotate_apply]
  change _ = ((p x).2.val + 1%(2*v))%(2*v)
  exact (Nat.add_mod_mod ..).symm

theorem site_faces (v j : ℕ) (p : Pairs (Darts (fun _ : Fin j => 2*v))) :
    faces (sitePerm v j p) = Nat.card (Orbit (p.perm.trans (turn (fun _ : Fin j => 2*v)))) := by
  let e := toSite v j
  let f := p.perm.trans (turn (fun _ : Fin j => 2*v))
  let q := sitePerm v j p
  have he (x) (k : ℕ) : (faceStep q)^[k] (e x) = e ((f : _ → _)^[k] x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,site_step]
  let es := Equiv.subtypeEquiv (p := fun x => ∀ k : ℕ, code (e x) ≤ code (e ((f : _ → _)^[k] x)))
    (q := fun x => ∀ k : ℕ, code x ≤ code ((faceStep q)^[k] x)) e (fun x => by simp only [he])
  change Nat.card {x // ∀ k : ℕ, code x ≤ code ((faceStep q)^[k] x)} = _
  rw [← Nat.card_congr es]
  exact orbit_card_min f (code ∘ e) (site_inj.comp e.injective)

theorem site_conn (v j : ℕ) (hj : 0<j) (p : Pairs (Darts (fun _ : Fin j => 2*v))) :
    (∀ x y, Relation.EqvGen (vertexLink (sitePerm v j p)) x y) ↔
      Nat.card (Quot (edgeRel Sigma.fst p))=1 := by
  haveI : Nonempty (Fin j) := ⟨⟨0,hj⟩⟩
  have h : vertexLink (sitePerm v j p) = edgeRel Sigma.fst p := by
    funext a b
    apply propext
    constructor
    · rintro ⟨k,hk⟩; exact ⟨⟨a,k⟩,rfl,hk⟩
    · rintro ⟨⟨x,k⟩,hx,hk⟩; change x=a at hx; subst x; exact ⟨k,hk⟩
  rw [h,connected_card]

theorem site_count (g v j : ℕ) (hj : 0<j) :
    mapCount g v j = Nat.card {p : Pairs (Darts (fun _ : Fin j => 2*v)) //
      Nat.card (Quot (edgeRel Sigma.fst p))=1 ∧
      j+Nat.card (Orbit (p.perm.trans (turn (fun _ : Fin j => 2*v))))+2*g=v*j+2} := by
  let e := (pairReindex (toSite v j)).trans pairPerm
  let cond := fun q : Equiv.Perm (HalfEdge v j) =>
    (∀ x y, Relation.EqvGen (vertexLink q) x y) ∧ j+faces q+2*g=v*j+2
  let es := Equiv.subtypeEquiv (p := fun p : Pairs (Darts (fun _ : Fin j => 2*v)) =>
    Nat.card (Quot (edgeRel Sigma.fst p))=1 ∧
      j+Nat.card (Orbit (p.perm.trans (turn (fun _ : Fin j => 2*v))))+2*g=v*j+2)
    (q := fun q => cond q.val) e (fun p => by
      change _ ↔ (∀ x y, Relation.EqvGen (vertexLink (sitePerm v j p)) x y) ∧
          j+faces (sitePerm v j p)+2*g=v*j+2
      rw [site_conn v j hj,site_faces])
  rw [Nat.card_congr es]
  apply Nat.card_congr
  refine ⟨fun q => ⟨⟨q.val,q.property.1,q.property.2.1⟩,q.property.2.2⟩,
    fun q => ⟨q.val.val,q.val.property.1,q.val.property.2,q.property⟩,?_,?_⟩ <;> intro q <;> rfl

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u

theorem graded_terms {I : Type u} [Fintype I] (d : I → ℕ) :
    graded d = ∑ p : ConnPairs d, powTag (offset d-2*(allFaces d p.val:ℤ)) := by
  rw [graded,vertexPoly_conn,map_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro p _
  rw [map_pow,Polynomial.aeval_X,LaurentPolynomial.T_pow,← tag_add]
  congr 1
  ring

theorem genus_count {I : Type u} [Fintype I] (d : I → ℕ) (g : ℕ) :
    (genusPoly d).coeff g =
      (Nat.card {p : ConnPairs d // offset d-2*(allFaces d p.val:ℤ)=4*(g:ℤ)} : ℚ) := by
  rw [← genusEmb_coeff,genusPoly_spec,graded_terms]
  simp only [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,LaurentPolynomial.T_apply,powTag]
  rw [sum_if_sub,Finset.sum_const,Finset.card_univ,Nat.card_eq_fintype_card,nsmul_eq_mul,mul_one]

theorem site_grade (g v j : ℕ) (hv : 0<v) (hj : 0<j) :
    (OMA.S_arxiv_2505_01633.mapCount g v j : ℚ) =
      (genusPoly (fun _ : Fin j => 2*v)).coeff g := by
  let d := fun _ : Fin j => 2*v
  rw [site_count _ _ _ hj,genus_count]
  apply congrArg ((↑) : ℕ → ℚ)
  apply Nat.card_congr
  let P := fun p : Pairs (Darts d) => numComp d id p=1
  let A := fun p : Pairs (Darts d) => j+Nat.card (Orbit (p.perm.trans (turn d)))+2*g=v*j+2
  let B := fun p : Pairs (Darts d) => offset d-2*(allFaces d p:ℤ)=4*(g:ℤ)
  have he (p : Pairs (Darts d)) : A p ↔ B p := by
    have hf : nullFaces d=0 := by simp [nullFaces,d,hv.ne']
    have ho : offset d=4+(j:ℤ)*(2*v)-2*j := by simp [offset,d]
    change (j+Nat.card (Orbit (p.perm.trans (turn d)))+2*g=v*j+2) ↔ _
    unfold B allFaces
    rw [hf,add_zero,ho]
    have hi : ((j:ℤ)*(2*v))=2*((v*j:ℕ):ℤ) := by push_cast; ring
    rw [hi]
    omega
  change {p // P p ∧ A p} ≃ {p : Subtype P // B p.val}
  exact (Equiv.subtypeEquivRight (fun p => and_congr_right' (he p))).trans
    (Equiv.subtypeSubtypeEquivSubtypeInter P B).symm

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u

def putSep {I : Type u} (c : I → Bool) : Separation I :=
  ⟨prepend false (prepend true c),rfl,rfl⟩

def sepEquiv (I : Type u) : (I → Bool) ≃ Separation I where
  toFun := putSep
  invFun s i := s.val (some (some i))
  left_inv _ := rfl
  right_inv s := by
    apply Subtype.ext
    funext j
    cases j with
    | none => exact s.property.1.symm
    | some j => cases j with
      | none => exact s.property.2.symm
      | some _ => rfl

def leftEquiv {I : Type u} (c : I → Bool) :
    Option {i // c i=false} ≃ Subtype (leftSide (putSep c)) where
  toFun
    | none => ⟨none,rfl⟩
    | some i => ⟨some (some i.val),i.property⟩
  invFun
    | ⟨none,_⟩ => none
    | ⟨some none,h⟩ => False.elim (Bool.noConfusion h)
    | ⟨some (some i),h⟩ => some ⟨i,h⟩
  left_inv j := by cases j <;> rfl
  right_inv j := by
    rcases j with ⟨_|(_|i),h⟩
    · rfl
    · exact False.elim (Bool.noConfusion h)
    · rfl

def rightEquiv {I : Type u} (c : I → Bool) :
    Option {i // ¬c i=false} ≃ {v // ¬leftSide (putSep c) v} where
  toFun
    | none => ⟨some none,by change ¬true=false; decide⟩
    | some i => ⟨some (some i.val),i.property⟩
  invFun
    | ⟨none,h⟩ => False.elim (h rfl)
    | ⟨some none,_⟩ => none
    | ⟨some (some i),h⟩ => some ⟨i,h⟩
  left_inv j := by cases j <;> rfl
  right_inv j := by
    rcases j with ⟨_|(_|i),h⟩
    · exact False.elim (h rfl)
    · rfl
    · rfl

theorem genus_iso {I J : Type u} [Fintype I] [Fintype J] (e : I ≃ J) (a : I → ℕ) (b : J → ℕ)
    (h : ∀ i,b (e i)=a i) : genusPoly b=genusPoly a := by
  rw [← genus_reindex e b,show b ∘ e=a from funext h]

theorem clean_two {I : Type u} [Fintype I] (r t : ℕ) (d : I → ℕ) :
    twoGenus (prepend r (prepend t d)) = X*genusPoly (prepend r (prepend t d)) +
      ∑ c : I → Bool, genusPoly (prepend r (fun i : {i // c i=false} => d i.val)) *
        genusPoly (prepend t (fun i : {i // ¬c i=false} => d i.val)) := by
  unfold twoGenus
  congr 1
  rw [← (sepEquiv I).sum_comp]
  apply sum_congr (by ext c; simp)
  intro c _
  apply congrArg₂ (·*·)
  · apply genus_iso (leftEquiv c)
    intro j
    cases j <;> rfl
  · apply genus_iso (rightEquiv c)
    intro j
    cases j <;> rfl

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
namespace Ch
open Polynomial.Chebyshev
abbrev U (n : ℕ) : Polynomial ℚ := Polynomial.Chebyshev.S ℚ (n:ℤ)
abbrev P (n : ℕ) : Polynomial ℚ := Polynomial.Chebyshev.C ℚ (n:ℤ)

theorem u_next (n : ℕ) : U (n+2)=X*U (n+1)-U n := S_add_two ℚ n
theorem p_next (n : ℕ) : P (n+2)=X*P (n+1)-P n := C_add_two ℚ n

theorem p_as_u (n : ℕ) : P (n+2)=U (n+2)-U n := by
  have hh := S_eq_X_mul_S_add_C ℚ ((n:ℤ)+1)
  change 2*U (n+2) = X*U (n+1)+P (n+2) at hh
  linear_combination (norm := ring_nf) -hh + u_next n

theorem p_derivative (n : ℕ) : (P (n+1)).derivative = (n+1 : Polynomial ℚ) * U n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P,U]
  | one =>
    change (Polynomial.Chebyshev.C ℚ 2).derivative = (1+1 : Polynomial ℚ) * Polynomial.Chebyshev.S ℚ 1
    norm_num [C_two,derivative_pow,Polynomial.C_ofNat] <;> ring
  | more n h0 h1 =>
    rw [show P (n+2+1) = X*P (n+2) - P (n+1) from p_next (n+1),
      map_sub,derivative_mul,derivative_X,one_mul,h0,h1,p_as_u]
    push_cast
    linear_combination (norm := ring_nf) -((n:Polynomial ℚ)+2)*u_next n

theorem u_product_step (n m : ℕ) :
    U (n+1)*U (m+1) - U n * U m = U (n+m+2) := by
  induction n generalizing m with
  | zero =>
    change Polynomial.Chebyshev.S ℚ 1*U (m+1)-Polynomial.Chebyshev.S ℚ 0*U m=_
    simp only [S_one,S_zero,one_mul,Nat.zero_add]
    exact (u_next m).symm
  | succ n ih =>
    have h := ih (m+1)
    rw [show n+1+m+2=n+(m+1)+2 by omega]
    linear_combination (norm := ring_nf) h + U (m+1)*u_next n - U (n+1)*u_next m

theorem u_product (n k : ℕ) :
    U n * U (n+k)=∑ r ∈ range (n+1), U (k+2*r) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    have h := u_product_step n (n+k)
    rw [show n+1+k=n+k+1 by omega, show k+2*(n+1)=n+(n+k)+2 by omega]
    linear_combination h

theorem u_even (n : ℕ) : U (2*n) = 1 + ∑ r ∈ range n, P (2*(r+1)) := by
  induction n with
  | zero => simp [U]
  | succ n ih =>
    rw [sum_range_succ,show 2*(n+1)=2*n+2 by omega,p_as_u]
    linear_combination ih

theorem u_odd (n : ℕ) : U (2*n+1) = ∑ r ∈ range (n+1), P (2*r+1) := by
  induction n with
  | zero => simp [P,U]
  | succ n ih =>
    rw [sum_range_succ,show 2*(n+1)+1=(2*n+1)+2 by omega,p_as_u]
    linear_combination ih

private theorem pascal (n : ℕ) (F : ℕ → Polynomial ℚ) :
    ∑ k ∈ range (n+2), ((n+1).choose k : Polynomial ℚ) * F k =
      (∑ k ∈ range (n+1), (n.choose k : Polynomial ℚ)*F k) +
      ∑ k ∈ range (n+1), (n.choose k : Polynomial ℚ)*F (k+1) := by
  have hi := sum_range_succ' (fun k => (n.choose k : Polynomial ℚ)*F k) (n+1)
  rw [sum_range_succ] at hi
  simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),Nat.cast_zero,zero_mul,add_zero,
    Nat.choose_zero_right,Nat.cast_one,one_mul] at hi
  rw [sum_range_succ']
  simp only [Nat.choose_succ_succ,Nat.cast_add,add_mul,sum_add_distrib,Nat.choose_zero_right,Nat.cast_one,one_mul]
  linear_combination hi.symm

theorem choose_shift (n : ℕ) (a : ℤ) :
    ∑ k ∈ range (n+1), (n.choose k : Polynomial ℚ)*Polynomial.Chebyshev.C ℚ (a+n-2*k) =
      X^n * Polynomial.Chebyshev.C ℚ a := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pascal]
    have ha (k : ℕ) : a+(↑(n+1):ℤ)-2*k = (a+1)+n-2*k := by push_cast; ring
    have hb (k : ℕ) : a+(↑(n+1):ℤ)-2*(↑(k+1):ℤ)=(a-1)+n-2*k := by push_cast; ring
    simp_rw [ha]
    simp_rw [show ∀ k : ℕ, (a+1)+n-2*(↑(k+1):ℤ) = (a-1)+n-2*k by intro k; push_cast; ring]
    rw [ih,ih,pow_succ,← mul_add,mul_assoc]
    congr 1
    have h := C_add_one ℚ a
    linear_combination h

end Ch
end
end X1Maps
namespace X1Maps.Ch
noncomputable section
open Finset Polynomial TensorProduct
open scoped TensorProduct
abbrev DP := Polynomial ℚ ⊗[ℚ] Polynomial ℚ

def tri (A : ℕ → Polynomial ℚ) (n : ℕ) : DP :=
  ∑ r ∈ range n, A r ⊗ₜ[ℚ] A (n-1-r)

theorem tri_succ (A : ℕ → Polynomial ℚ) (n : ℕ) :
    tri A (n+1)=A 0 ⊗ₜ[ℚ] A n+∑ r ∈ range n,A (r+1) ⊗ₜ[ℚ] A (n-1-r) := by
  unfold tri
  rw [sum_range_succ']
  simp only [Nat.add_sub_cancel,Nat.sub_zero]
  have hh (r : ℕ) : n-(r+1)=n-1-r := by omega
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro r _
  rw [hh r] 

def delta : Polynomial ℚ →ₗ[ℚ] DP :=
  (Polynomial.basisMonomials ℚ).constr ℚ (tri (fun n => X^n))

theorem delta_pow (n : ℕ) : delta (X^n)=tri (fun r => X^r) n := by
  have h := Module.Basis.constr_basis (Polynomial.basisMonomials ℚ) ℚ (tri (fun r => X^r)) n
  simpa only [delta,Polynomial.coe_basisMonomials,← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_1,one_mul] using h

theorem lin_pow_ext {V : Type*} [AddCommMonoid V] [Module ℚ V] {A B : Polynomial ℚ →ₗ[ℚ] V}
    (h : ∀ n : ℕ, A (X^n)=B (X^n)) : A=B := by
  apply (Polynomial.basisMonomials ℚ).ext
  intro n
  simpa only [Polynomial.coe_basisMonomials,← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_1,one_mul] using h n

def leftX : DP →ₗ[ℚ] DP := TensorProduct.map (LinearMap.mulLeft ℚ X) LinearMap.id

theorem delta_X (Q : Polynomial ℚ) : delta (X*Q)=1 ⊗ₜ[ℚ] Q + leftX (delta Q) := by
  have h : delta.comp (LinearMap.mulLeft ℚ X) = TensorProduct.mk ℚ _ _ 1 + leftX.comp delta := by
    apply lin_pow_ext
    intro n
    simp only [LinearMap.comp_apply,LinearMap.add_apply,TensorProduct.mk_apply,
      LinearMap.mulLeft_apply,← pow_succ',delta_pow,tri_succ]
    unfold tri
    rw [map_sum]
    simp only [pow_zero,leftX,TensorProduct.map_tmul,LinearMap.mulLeft_apply,
      LinearMap.id_coe,id_eq,← pow_succ']
  exact DFunLike.congr_fun h Q

private theorem u_shift (r : ℕ) : X*U (r+1)=U (r+2)+U r := by
  linear_combination -(u_next r)

theorem delta_u (n : ℕ) : delta (U n)=tri U n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    simpa [tri,U] using delta_pow 0
  | one =>
    simpa [tri,U] using delta_pow 1
  | more n h0 h1 =>
    rw [u_next,map_sub,delta_X,h1,h0]
    have hshift : leftX (tri U (n+1)) =
        (∑ r ∈ range (n+1), U (r+1) ⊗ₜ[ℚ] U (n-r)) + tri U n := by
      unfold tri
      rw [map_sum,sum_range_succ',sum_range_succ' (fun r => U (r+1) ⊗ₜ[ℚ] U (n-r))]
      simp only [Nat.add_sub_cancel,Nat.sub_zero,Nat.zero_add,leftX,TensorProduct.map_tmul,
        LinearMap.mulLeft_apply,LinearMap.id_coe,id_eq]
      have hterm (r : ℕ) : (X*U (r+1)) ⊗ₜ[ℚ] U (n-(r+1)) =
          U (r+2) ⊗ₜ[ℚ] U (n-(r+1)) + U r ⊗ₜ[ℚ] U (n-1-r) := by
        rw [u_shift,TensorProduct.add_tmul,show n-(r+1)=n-1-r by omega]
      simp_rw [hterm,sum_add_distrib]
      have hx : X*U 0=U 1 := by simp [U]
      rw [hx]
      abel
    rw [hshift,tri_succ U (n+1)]
    simp only [show U 0=1 from Polynomial.Chebyshev.S_zero ℚ,Nat.add_sub_cancel]
    abel

end
end X1Maps.Ch
namespace X1Maps
noncomputable section
open Polynomial
open scoped Classical
universe u v w
variable {I : Type u} {V : Type v} [Finite I] [AddCommMonoid V] [Module ℚ V]

def polyFamily (f : (I → ℕ) → V) : MultilinearMap ℚ (fun _ : I => Polynomial ℚ) V :=
  ((Basis.piTensorProduct (fun _ : I => Polynomial.basisMonomials ℚ)).constr ℚ f).compMultilinearMap
    (PiTensorProduct.tprod ℚ)

theorem family_pow (f : (I → ℕ) → V) (d : I → ℕ) : polyFamily f (fun i => X^(d i))=f d := by
  change (Basis.piTensorProduct (fun _ : I => Polynomial.basisMonomials ℚ)).constr ℚ f
    (PiTensorProduct.tprod ℚ (fun i => X^(d i)))=_
  rw [show PiTensorProduct.tprod ℚ (fun i => (X:Polynomial ℚ)^(d i)) =
    (Basis.piTensorProduct (fun _ : I => Polynomial.basisMonomials ℚ)) d by
      rw [Basis.piTensorProduct_apply]; congr 1; funext i
      simp [Polynomial.coe_basisMonomials,← Polynomial.C_mul_X_pow_eq_monomial]]
  exact Module.Basis.constr_basis .. 

theorem family_ext (F G : MultilinearMap ℚ (fun _ : I => Polynomial ℚ) V)
    (h : ∀ d : I → ℕ, F (fun i => X^(d i))=G (fun i => X^(d i))) : F=G := by
  apply Module.Basis.ext_multilinear (fun _ : I => Polynomial.basisMonomials ℚ)
  intro d
  simpa only [Polynomial.coe_basisMonomials,← Polynomial.C_mul_X_pow_eq_monomial,
    Polynomial.C_1,one_mul] using h d

theorem polyFamily_unique (F : MultilinearMap ℚ (fun _ : I => Polynomial ℚ) V) :
    polyFamily (fun d : I → ℕ => F fun i => X^(d i))=F := by
  apply family_ext
  exact family_pow _

theorem family_reindex {J : Type w} [Finite J] (e : I ≃ J) (f : (I → ℕ) → V)
    (g : (J → ℕ) → V) (h : ∀ d, f (d ∘ e)=g d) (Q : J → Polynomial ℚ) :
    polyFamily f (Q ∘ e)=polyFamily g Q := by
  have he : (polyFamily f).domDomCongr e=polyFamily g := by
    apply family_ext
    intro d
    change polyFamily f (fun i => X^(d (e i)))=_
    rw [family_pow,family_pow]
    exact h d
  exact congrArg (fun F : MultilinearMap ℚ (fun _ : J => Polynomial ℚ) V => F Q) he

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
universe u v w

abbrev Poly := Polynomial ℚ
abbrev Form (I : Type u) := MultilinearMap ℚ (fun _ : I => Poly) Poly

private theorem prepend_update {I : Type u} [DecidableEq I] (p : Poly) (Q : I → Poly) (i : I) (x : Poly) :
    prepend p (Function.update Q i x) = Function.update (prepend p Q) (some i) x := by
  funext z
  cases z with
  | none => simp [prepend,Function.update]
  | some j =>
    by_cases h : j=i <;> simp [prepend,Function.update,h]

def fixRoot {I : Type u} (F : Form (Option I)) (p : Poly) : Form I where
  toFun Q := F (prepend p Q)
  map_update_add' Q i a b := by simp only [prepend_update,MultilinearMap.map_update_add]
  map_update_smul' Q i c a := by simp only [prepend_update,MultilinearMap.map_update_smul]

def rootLin {I : Type u} (F : Form (Option I)) (Q : I → Poly) : Poly →ₗ[ℚ] Poly :=
  F.toLinearMap (prepend 0 Q) none

theorem rootLin_apply {I : Type u} (F : Form (Option I)) (Q : I → Poly) (p : Poly) :
    rootLin F Q p=F (prepend p Q) := by
  apply congrArg F
  funext j
  cases j <;> simp [prepend,Function.update]

theorem fixRoot_fn {I : Type u} [Finite I] (F : Form (Option I)) (p : Poly) (Q : I → Poly) :
    polyFamily (fun d : I → ℕ => F (prepend p (fun i => X^(d i)))) Q = F (prepend p Q) :=
  congrArg (fun A : Form I => A Q) (polyFamily_unique (fixRoot F p))

def cutProduct {I : Type u} (P : I → Prop) (F : Form (Subtype P)) (G : Form {i // ¬P i}) : Form I :=
  ((LinearMap.mul' ℚ Poly).compMultilinearMap (F.domCoprod G)).domDomCongr (Equiv.sumCompl P)

theorem cutProduct_apply {I : Type u} (P : I → Prop) (F : Form (Subtype P)) (G : Form {i // ¬P i})
    (Q : I → Poly) : cutProduct P F G Q=F (fun i => Q i.val)*G (fun j => Q j.val) := by
  simp [cutProduct,MultilinearMap.domDomCongr,LinearMap.mul'_apply]

theorem lift_cut {I : Type u} [Finite I] (P : I → Prop)
    (f : (Subtype P → ℕ) → Poly) (g : ({i // ¬P i} → ℕ) → Poly) :
    polyFamily (fun d : I → ℕ => f (fun i => d i.val)*g (fun i => d i.val)) =
      cutProduct P (polyFamily f) (polyFamily g) := by
  apply family_ext
  intro d
  rw [family_pow,cutProduct_apply,family_pow,family_pow]

theorem lift_sum {I : Type u} [Finite I] {J : Type v} (s : Finset J)
    (f : J → (I → ℕ) → Poly) :
    polyFamily (fun d => ∑ i ∈ s,f i d) = ∑ i ∈ s,polyFamily (f i) := by
  apply family_ext
  intro d
  simp only [family_pow,MultilinearMap.sum_apply]

theorem lift_add {I : Type u} [Finite I] (f g : (I → ℕ) → Poly) :
    polyFamily (fun d => f d+g d) = polyFamily f+polyFamily g := by
  apply family_ext
  intro d
  simp only [family_pow,MultilinearMap.add_apply]

theorem lift_scale {I : Type u} [Finite I] (r : Poly) (f : (I → ℕ) → Poly) :
    polyFamily (fun d => r*f d) = (LinearMap.mulLeft ℚ r).compMultilinearMap (polyFamily f) := by
  apply family_ext
  intro d
  simp [family_pow]

def tailRestriction {I : Type u} (pred : I → Prop) (Q : I → Poly) : Subtype pred → Poly := fun i => Q i.val

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial TensorProduct
open scoped Classical TensorProduct
universe u

def H {I : Type u} [Fintype I] : Form I := polyFamily genusPoly

theorem H_pow {I : Type u} [Fintype I] (d : I → ℕ) :
    H (fun i => X^(d i))=genusPoly d := family_pow _ _

theorem H_congr {I : Type u} {inst₁ inst₂ : Fintype I} (Q R : I → Poly) (h : ∀ i,Q i=R i) :
    @H I inst₁ Q=@H I inst₂ R := by
  cases Subsingleton.elim inst₁ inst₂
  rw [funext h]

theorem fixRoot_apply {I : Type u} (F : Form (Option I)) (p : Poly) (Q : I → Poly) :
    fixRoot F p Q=F (prepend p Q) := rfl

theorem H_reindex {I J : Type u} [Fintype I] [Fintype J] (e : I ≃ J) (Q : J → Poly) :
    H (Q ∘ e)=H Q := family_reindex e _ _ (genus_reindex e) Q

theorem H_root_pow {I : Type u} [Fintype I] (a : ℕ) (d : I → ℕ) :
    H (prepend (X^a) (fun i => X^(d i)))=genusPoly (prepend a d) := by
  rw [← H_pow]
  congr 1
  funext i
  cases i <;> rfl

theorem H_double_pow {I : Type u} [Fintype I] (r t : ℕ) (d : I → ℕ) :
    H (prepend (X^r) (prepend (X^t) (fun i => X^(d i))))=genusPoly (prepend r (prepend t d)) := by
  rw [← H_pow]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i => cases i <;> rfl

def twoForm {I : Type u} [Fintype I] (p q : Poly) : Form I :=
  (LinearMap.mulLeft ℚ X).compMultilinearMap (fixRoot (fixRoot H p) q) +
    ∑ c : I → Bool, cutProduct (fun i => c i=false) (fixRoot H p) (fixRoot H q)

theorem twoForm_apply {I : Type u} [Fintype I] (p q : Poly) (Q : I → Poly) :
    twoForm p q Q = X*H (prepend p (prepend q Q)) +
      ∑ c : I → Bool, H (prepend p (fun i : {i // c i=false} => Q i.val)) *
        H (prepend q (fun i : {i // ¬c i=false} => Q i.val)) := by
  simp only [twoForm,MultilinearMap.add_apply,LinearMap.compMultilinearMap_apply,
    LinearMap.mulLeft_apply,MultilinearMap.sum_apply,cutProduct_apply]
  rfl

theorem twoForm_pow {I : Type u} [Fintype I] (a b : ℕ) (d : I → ℕ) :
    twoForm (X^a) (X^b) (fun i => X^(d i))=twoGenus (prepend a (prepend b d)) := by
  rw [twoForm_apply,H_double_pow,clean_two]
  simp only [H_root_pow]

def onRoot {I : Type u} (F : Form (Option I)) (L : Poly →ₗ[ℚ] Poly) : Form (Option I) :=
  F.compLinearMap (prepend L (fun _ => LinearMap.id))

theorem onRoot_apply {I : Type u} (F : Form (Option I)) (L : Poly →ₗ[ℚ] Poly) (Q : Option I → Poly) :
    onRoot F L Q=F (prepend (L (Q none)) (fun i => Q (some i))) := by
  rw [onRoot,MultilinearMap.compLinearMap_apply]
  apply congrArg F
  funext k
  cases k <;> rfl

def joinMap {I : Type u} [Fintype I] (j : I) (V : Poly) : Form I :=
  (onRoot H ((LinearMap.mulLeft ℚ V).comp Polynomial.derivative)).domDomCongr (Equiv.optionSubtypeNe j)

theorem joinMap_apply {I : Type u} [Fintype I] (j : I) (V : Poly) (Q : I → Poly) :
    joinMap j V Q=H (prepend (V*(Q j).derivative) (fun i : {i // i≠j} => Q i.val)) := by
  rw [joinMap,MultilinearMap.domDomCongr_apply,onRoot_apply]
  rfl

def joinLin {I : Type u} [Fintype I] (j : I) (Q : I → Poly) : Poly →ₗ[ℚ] Poly :=
  (rootLin H (fun i : {i // i≠j} => Q i.val)).comp (LinearMap.mulRight ℚ (Q j).derivative)

theorem joinLin_apply {I : Type u} [Fintype I] (j : I) (Q : I → Poly) (V : Poly) :
    joinLin j Q V=joinMap j V Q := by
  simp only [joinLin,LinearMap.comp_apply,LinearMap.mulRight_apply,rootLin_apply,joinMap_apply]

theorem joinMap_pow {I : Type u} [Fintype I] (j : I) (a : ℕ) (d : I → ℕ) :
    joinMap j (X^a) (fun i => X^(d i)) =
      (d j : Poly)*genusPoly (prepend (a+(d j-1)) (fun i : {i // i≠j} => d i.val)) := by
  rw [joinMap_apply,Polynomial.derivative_X_pow,← rootLin_apply]
  have h : (X:Poly)^a*(Polynomial.C (d j:ℚ)*X^(d j-1)) =
      (d j:ℚ) • (X:Poly)^(a+(d j-1)) := by rw [pow_add,Polynomial.smul_eq_C_mul]; ring
  rw [h,map_smul,rootLin_apply,H_root_pow,Polynomial.smul_eq_C_mul,Polynomial.C_eq_natCast]

def twoHead {I : Type u} (F : Form (Marks I)) (Q : I → Poly) : Poly →ₗ[ℚ] Poly →ₗ[ℚ] Poly :=
  LinearMap.mk₂ ℚ (fun p q => F (prepend p (prepend q Q)))
    (fun p p' q => by simp only [← rootLin_apply,map_add])
    (fun c p q => by simp only [← rootLin_apply,map_smul])
    (fun p q q' => by
      change fixRoot F p (prepend (q+q') Q)=_
      rw [← rootLin_apply,map_add,rootLin_apply,rootLin_apply]; rfl)
    (fun c p q => by
      change fixRoot F p (prepend (c • q) Q)=_
      rw [← rootLin_apply,map_smul,rootLin_apply]; rfl)

def splitLin {I : Type u} [Fintype I] (Q : I → Poly) : Ch.DP →ₗ[ℚ] Poly :=
  (LinearMap.mulLeft ℚ X).comp (TensorProduct.lift (twoHead H Q)) +
    ∑ c : I → Bool, (LinearMap.mul' ℚ Poly).comp (TensorProduct.map
      (rootLin H (fun i : {i // c i=false} => Q i.val)) (rootLin H (fun i : {i // ¬c i=false} => Q i.val)))

theorem splitLin_tmul {I : Type u} [Fintype I] (Q : I → Poly) (p q : Poly) :
    splitLin Q (p ⊗ₜ[ℚ] q)=twoForm p q Q := by
  simp only [splitLin,LinearMap.add_apply,LinearMap.comp_apply,TensorProduct.lift.tmul,
    LinearMap.mulLeft_apply,LinearMap.sum_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,
    rootLin_apply,twoForm_apply]
  rfl

theorem H_root_test {I : Type u} [Fintype I] (a : ℕ) (Q : I → Poly) :
    H (prepend (X^(a+1)) Q) =
      (∑ r ∈ range a, twoForm (X^r) (X^(a-1-r)) Q) + ∑ j, joinMap j (X^a) Q := by
  have hf : fixRoot H (X^(a+1)) =
      (∑ r ∈ range a, twoForm (X^r) (X^(a-1-r))) + ∑ j : I, joinMap j (X^a) := by
    apply family_ext
    intro d
    change H (prepend (X^(a+1)) (fun i => X^(d i)))=_
    simp only [H_root_pow,MultilinearMap.add_apply,MultilinearMap.sum_apply,twoForm_pow,joinMap_pow]
    exact genus_root a d
  simpa only [fixRoot_apply,MultilinearMap.add_apply,MultilinearMap.sum_apply] using congrArg (fun F : Form I => F Q) hf

theorem H_loop {I : Type u} [Fintype I] (V : Poly) (Q : I → Poly) :
    H (prepend (X*V) Q)=splitLin Q (Ch.delta V) + ∑ j, joinMap j V Q := by
  have h : (rootLin H Q).comp (LinearMap.mulLeft ℚ X) =
      (splitLin Q).comp Ch.delta + ∑ j : I,joinLin j Q := by
    apply Ch.lin_pow_ext
    intro a
    simp only [LinearMap.comp_apply,LinearMap.mulLeft_apply,rootLin_apply,← pow_succ',
      LinearMap.add_apply,LinearMap.sum_apply,joinLin_apply,Ch.delta_pow,Ch.tri,map_sum,splitLin_tmul]
    exact H_root_test a Q
  simpa only [LinearMap.comp_apply,LinearMap.mulLeft_apply,rootLin_apply,LinearMap.add_apply,
    LinearMap.sum_apply,joinLin_apply] using DFunLike.congr_fun h V

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial TensorProduct
open scoped Classical TensorProduct
open Ch

def nilP : Empty → Poly := fun e => e.elim

def single : Poly →ₗ[ℚ] Poly := rootLin H nilP

theorem H_single {I : Type} [Fintype I] [IsEmpty I] (p : Poly) (Q : I → Poly) :
    H (prepend p Q)=single p := by
  rw [single,rootLin_apply]
  let e : Option I ≃ Option Empty := Equiv.optionCongr (Equiv.equivEmpty I)
  rw [← H_reindex e (prepend p nilP)]
  congr 1
  funext i
  cases i with
  | none => rfl
  | some i => exact isEmptyElim i

theorem single_one : single 1=1 := by
  rw [single,rootLin_apply]
  have he : prepend (1:Poly) nilP=fun _ => X^(0:ℕ) := by
    funext i
    cases i with
    | none => simp [prepend]
    | some i => exact i.elim
  rw [he,H_pow,genus_zero]
  simp

theorem H_root_one {I : Type} [Fintype I] [Nonempty I] (Q : I → Poly) : H (prepend 1 Q)=0 := by
  have h : fixRoot H 1=(0 : Form I) := by
    apply family_ext
    intro d
    change H (prepend 1 (fun i => X^(d i)))=0
    rw [← pow_zero (X:Poly),H_root_pow]
    obtain ⟨i⟩ := ‹Nonempty I›
    exact genus_vanish _ none (some i) rfl (by simp)
  exact congrArg (fun A : Form I => A Q) h

def disk : Poly →ₗ[ℚ] ℚ := (Polynomial.lcoeff ℚ 0).comp single

theorem disk_eq (p : Poly) : disk p=(single p).coeff 0 := rfl

theorem disk_one : disk 1=1 := by simp [disk_eq,single_one]

theorem H_loop_u {I : Type} [Fintype I] (n : ℕ) (Q : I → Poly) :
    H (prepend (X*U n) Q) =
      (∑ r ∈ range n,twoForm (U r) (U (n-1-r)) Q) + ∑ j,joinMap j (U n) Q := by
  rw [H_loop,delta_u,tri,map_sum]
  simp only [splitLin_tmul]

theorem disk_rec (n : ℕ) :
    disk (X*U n)=∑ r ∈ range n, disk (U r)*disk (U (n-1-r)) := by
  have he := congrArg (fun P : Poly => P.coeff 0) (H_loop_u n nilP)
  simp only [H_single,finsetSum_coeff,coeff_add,twoForm_apply,coeff_X_mul_zero,
    zero_add,add_zero,Fintype.sum_empty,Fintype.sum_unique,Polynomial.mul_coeff_zero,
    ← disk_eq] at he
  simpa using he

theorem disk_u (n : ℕ) : disk (U n)=if n=0 then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _|(_|a)
    · simpa [U] using disk_one
    · have hr := disk_rec 0
      simpa [U] using hr
    · rw [u_next,map_sub,disk_rec,ih a (by omega)]
      simp only [Nat.add_sub_cancel]
      have hs : (∑ r ∈ range (a+1),disk (U r)*disk (U (a-r))) =
          (if a=0 then (1:ℚ) else 0) := by
        trans ∑ r ∈ range (a+1), if r=0 then (if a=0 then (1:ℚ) else 0) else 0
        · apply sum_congr rfl
          intro r hr
          have hr' := mem_range.mp hr
          rw [ih r (by omega),ih (a-r) (by omega)]
          by_cases h : r=0 <;> simp [h]
        · simp
      rw [hs,sub_self,if_neg (by omega)]

theorem disk_p (n : ℕ) : disk (P (n+1))=if n=1 then -1 else 0 := by
  cases n with
  | zero =>
    have hu := disk_u 1
    simpa [P,U] using hu
  | succ n =>
    rw [p_as_u,map_sub,disk_u,disk_u]
    by_cases hn : n=0 <;> simp [hn]

theorem disk_prod_u (a b : ℕ) : disk (U a*U b)=if a=b then 1 else 0 := by
  wlog hl : a≤b generalizing a b
  · rw [mul_comm]
    simpa [eq_comm] using this b a (by omega)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [u_product,map_sum]
  simp only [disk_u]
  by_cases hk : k=0
  · simp [hk]
  · have h (r : ℕ) : k+2*r≠0 := by omega
    simp [h,hk]

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

def diskTerm (I : Type) (p : Poly) := if IsEmpty I then Polynomial.C (disk p) else 0

def redLin {I : Type} [Fintype I] (Q : I → Poly) : Poly →ₗ[ℚ] Poly :=
  rootLin H Q - if IsEmpty I then (Algebra.linearMap ℚ Poly).comp disk else 0

theorem redLin_apply {I : Type} [Fintype I] (Q : I → Poly) (p : Poly) :
    redLin Q p=H (prepend p Q)-diskTerm I p := by
  unfold redLin diskTerm
  split_ifs <;> simp [rootLin_apply,algebraMap_eq]

theorem redLin_one {I : Type} [Fintype I] (Q : I → Poly) : redLin Q 1=0 := by
  rw [redLin_apply]
  cases isEmpty_or_nonempty I with
  | inl h => simp [H_single,diskTerm,h,single_one,disk_one]
  | inr h => simp [H_root_one,diskTerm,not_isEmpty_of_nonempty]

theorem redLin_empty_coeff {I : Type} [Fintype I] [IsEmpty I] (p : Poly) (Q : I → Poly) :
    (redLin Q p).coeff 0=0 := by
  simp [redLin_apply,H_single,diskTerm,disk_eq,if_pos (inferInstance : IsEmpty I)]

theorem H_sub_all {I : Type} [Fintype I] (P : I → Prop) [Fintype (Subtype P)] (h : ∀ i,P i) (p : Poly) (Q : I → Poly) :
    H (prepend p (fun k : Subtype P => Q k.val))=H (prepend p Q) := by
  let e := Equiv.optionCongr (Equiv.subtypeUnivEquiv h)
  rw [← H_reindex e (prepend p Q)]
  apply H_congr
  intro k
  cases k <;> rfl

private theorem empty_sub_iff {I : Type} (P : I → Prop) :
    IsEmpty (Subtype P) ↔ ∀ i,¬P i := by
  constructor
  · intro h i hi; exact h.false ⟨i,hi⟩
  · intro h; exact ⟨fun i => h i.val i.property⟩

theorem red_sub_all {I : Type} [Fintype I] (P : I → Prop) [Fintype (Subtype P)] (h : ∀ i,P i) (p : Poly) (Q : I → Poly) :
    redLin (fun k : Subtype P => Q k.val) p=redLin Q p := by
  rw [redLin_apply,redLin_apply,H_sub_all P h]
  have he : IsEmpty (Subtype P) ↔ IsEmpty I := by
    rw [empty_sub_iff]
    exact ⟨fun hn => ⟨fun i => hn i (h i)⟩,fun hh i => (hh.false i).elim⟩
  simp only [diskTerm,he]

def redTwo {I : Type} [Fintype I] (p q : Poly) (Q : I → Poly) : Poly :=
  X*H (prepend p (prepend q Q)) + ∑ c : I → Bool,
    redLin (fun i : {i // c i=false} => Q i.val) p *
    redLin (fun i : {i // ¬c i=false} => Q i.val) q

private theorem collapse_left {I : Type} [Fintype I] (p q : Poly) (Q : I → Poly) :
    (∑ c : I → Bool, diskTerm {i // c i=false} p *
      H (prepend q (fun i : {i // ¬c i=false} => Q i.val))) =
      Polynomial.C (disk p)*H (prepend q Q) := by
  have he (c : I → Bool) : IsEmpty {i // c i=false} ↔ c=fun _ => true := by
    rw [empty_sub_iff]
    constructor
    · intro h; funext i; exact Bool.eq_true_of_not_eq_false (h i)
    · rintro rfl i; exact (by decide : true ≠ false)
  simp only [diskTerm,he,ite_mul,zero_mul]
  rw [Finset.sum_eq_single (fun _ : I => true)]
  · rw [if_pos rfl]
    apply congrArg (Polynomial.C (disk p)*·)
    exact H_sub_all (fun _ : I => ¬true=false) (fun _ => by decide) q Q
  · intro c _ hc; rw [if_neg hc]
  · simp

private theorem collapse_right {I : Type} [Fintype I] (p q : Poly) (Q : I → Poly) :
    (∑ c : I → Bool, redLin (fun i : {i // c i=false} => Q i.val) p *
      diskTerm {i // ¬c i=false} q) =
      redLin Q p * Polynomial.C (disk q) := by
  have he (c : I → Bool) : IsEmpty {i // ¬c i=false} ↔ c=fun _ => false := by
    rw [empty_sub_iff]
    constructor
    · intro h; funext i; exact Classical.not_not.mp (h i)
    · rintro rfl i; simp
  simp only [diskTerm,he,mul_ite,mul_zero]
  rw [Finset.sum_eq_single (fun _ : I => false)]
  · rw [if_pos rfl]
    apply congrArg (·*Polynomial.C (disk q))
    exact red_sub_all (fun _ : I => false=false) (fun _ => rfl) p Q
  · intro c _ hc; rw [if_neg hc]
  · simp

theorem two_reduce {I : Type} [Fintype I] (p q : Poly) (Q : I → Poly) :
    twoForm p q Q = redTwo p q Q + Polynomial.C (disk p)*H (prepend q Q) + redLin Q p*Polynomial.C (disk q) := by
  rw [twoForm_apply,redTwo,← collapse_left p q Q,← collapse_right p q Q]
  simp only [add_assoc]
  congr 1
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [redLin_apply,redLin_apply]
  ring

theorem red_loop_succ {I : Type} [Fintype I] (n : ℕ) (Q : I → Poly) :
    redLin Q (P (n+2)) =
      (∑ r ∈ range (n+1),redTwo (U r) (U (n-r)) Q) + ∑ j,joinMap j (U (n+1)) Q := by
  have h := H_loop_u (n+1) Q
  simp only [Nat.add_sub_cancel,two_reduce,sum_add_distrib,disk_u,apply_ite Polynomial.C,
    Polynomial.C_1,Polynomial.C_0,ite_mul,mul_ite,one_mul,zero_mul,mul_zero,mul_one] at h
  have h1 : (∑ r ∈ range (n+1), if r=0 then H (prepend (U (n-r)) Q) else 0) =
      H (prepend (U n) Q) := by simp
  have h2 : (∑ r ∈ range (n+1), if n-r=0 then redLin Q (U r) else 0)=redLin Q (U n) := by
    rw [Finset.sum_eq_single n]
    · simp
    · intro r hr hrn
      rw [if_neg (by have := mem_range.mp hr; omega)]
    · simp
  simp only [h1,h2] at h
  have hp : P (n+2)=X*U (n+1)-(U n+U n) := by rw [p_as_u,u_next]; abel
  have hL := congrArg (rootLin H Q) hp
  simp only [map_sub,map_add,rootLin_apply] at hL
  have hD : diskTerm I (P (n+2)) = -diskTerm I (U n) := by
    unfold diskTerm
    rw [disk_p,disk_u]
    by_cases hn : n=0 <;> by_cases hI : IsEmpty I <;> simp [hn,hI]
  rw [redLin_apply,hL,hD]
  rw [redLin_apply] at h
  linear_combination h

theorem red_loop {I : Type} [Fintype I] (n : ℕ) (Q : I → Poly) :
    redLin Q (P (n+1)) =
      (∑ r ∈ range n,redTwo (U r) (U (n-1-r)) Q) + ∑ j,joinMap j (U n) Q := by
  cases n with
  | zero =>
    rw [redLin_apply]
    have hz : disk X=0 := by simpa [U] using disk_u 1
    simpa [P,U,diskTerm,hz] using H_loop_u 0 Q
  | succ n => simpa only [Nat.succ_sub_one] using red_loop_succ n Q

end
end X1Maps
namespace X1Maps.Ch
noncomputable section
open Finset Polynomial
open scoped Classical

def E (n : ℕ) : Polynomial ℚ := if n=0 then 1 else P n

def chip (n k : ℕ) : ℚ := if k≤n ∧ k%2=n%2 then 1 else 0

theorem u_expand (n : ℕ) : U n=∑ k ∈ range (n+1), chip n k • E k := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chip,E,U]
  | one => norm_num [chip,E,U,P,sum_range_succ]
  | more n h0 _ =>
    rw [show U (n+2)=U n+P (n+2) by linear_combination -(p_as_u n)]
    rw [h0,sum_range_succ _ (n+2),sum_range_succ _ (n+1)]
    have hz : chip (n+2) (n+1)=0 := if_neg (by omega)
    have ho : chip (n+2) (n+2)=1 := if_pos (by simp)
    rw [hz,ho,zero_smul,one_smul,add_zero,E,if_neg (by omega)]
    congr 1
    apply sum_congr rfl
    intro k hk
    have hk' := mem_range.mp hk
    have h : (k≤n ∧ k%2=n%2) ↔ (k≤n+2 ∧ k%2=(n+2)%2) := by omega
    simp only [chip,h]

theorem u_pad (n M : ℕ) (hn : n≤M) :
    U n=∑ k ∈ range (M+1),chip n k • E k := by
  rw [u_expand]
  apply sum_subset (range_mono (by omega))
  intro k hk hn'
  have : n<k := by simp at hn'; omega
  simp [chip,not_le.mpr this]

def splitElig (a s t r : ℕ) := s≤r ∧ s%2=r%2 ∧ t≤a-2-r ∧ t%2=(a-2-r)%2

private def splitIndex (a s t : ℕ) (h : (s+t)%2=a%2) :
    {i : Fin (a-1) // splitElig a s t i} ≃ Fin ((a-s-t)/2) where
  toFun i := ⟨(i.val.val-s)/2,by
    obtain ⟨⟨i,hi⟩,hp⟩ := i
    change (i-s)/2<(a-s-t)/2
    change splitElig a s t i at hp
    rcases hp with ⟨_,_,_,_⟩
    omega⟩
  invFun i := ⟨⟨s+2*i.val,by have := i.isLt; omega⟩,by
    have := i.isLt
    change s ≤ s+2*i.val ∧ s%2=(s+2*i.val)%2 ∧ t≤a-2-(s+2*i.val) ∧ t%2=(a-2-(s+2*i.val))%2
    omega⟩
  left_inv i := by
    apply Subtype.ext
    apply Fin.ext
    obtain ⟨⟨r,hr⟩,hp⟩ := i
    change s+2*((r-s)/2)=r
    change splitElig a s t r at hp
    rcases hp with ⟨_,_,_,_⟩
    omega
  right_inv i := by apply Fin.ext; change (s+2*i.val-s)/2=i.val; omega

private theorem indicator_count (n : ℕ) (P : Fin n → Prop) [DecidablePred P] :
    (∑ i : Fin n, if P i then (1:ℚ) else 0)=(Nat.card (Subtype P):ℚ) := by
  rw [← Finset.sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem split_kernel (a s t : ℕ) :
    (∑ r ∈ range (a-1),chip r s * chip (a-2-r) t) =
      if (s+t)%2=a%2 then (((a-s-t)/2:ℕ):ℚ) else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  trans ∑ r : Fin (a-1), if splitElig a s t r then (1:ℚ) else 0
  · apply sum_congr rfl
    intro r _
    simp only [chip,splitElig,← and_assoc]
    split_ifs <;> simp_all
  rw [indicator_count]
  by_cases h : (s+t)%2=a%2
  · rw [if_pos h,Nat.card_congr (splitIndex a s t h),Nat.card_fin]
  · haveI : IsEmpty {r : Fin (a-1) // splitElig a s t r} := ⟨by
        rintro ⟨⟨r,hr⟩,hp⟩
        rcases hp with ⟨_,_,_,_⟩
        omega⟩
    simp [h]

theorem u_prod_range (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    U (a-1)*U (b-1)=∑ i ∈ range (min a b),U (a+b-2-2*i) := by
  wlog hl : a≤b generalizing a b
  · rw [mul_comm,min_comm,add_comm a b]
    exact this b a hb ha (by omega)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hl
  subst b
  rw [min_eq_left hl,show x+1+k-1=x+k by omega,show x.succ-1=x by omega,u_product,
    ← sum_range_reflect (fun i => U (k+2*i)) (x+1)]
  apply sum_congr rfl
  intro i hi
  congr 1
  have := mem_range.mp hi
  omega

theorem join_kernel (a b s : ℕ) :
    (∑ i ∈ range (min a b),chip (a+b-2-2*i) s) =
      if s%2=(a+b)%2 then ((min (min a b) ((a+b-s)/2):ℕ):ℚ) else 0 := by
  rw [← Fin.sum_univ_eq_sum_range]
  by_cases h : s%2=(a+b)%2
  · rw [if_pos h]
    trans ∑ i : Fin (min a b), if i.val < (a+b-s)/2 then (1:ℚ) else 0
    · apply sum_congr rfl
      intro i _
      have hi := i.isLt
      have he : (s≤a+b-2-2*i.val ∧ s%2=(a+b-2-2*i.val)%2) ↔ i.val<(a+b-s)/2 := by omega
      simp only [chip,he]
    rw [indicator_count (min a b) (fun i => i.val<(a+b-s)/2)]
    have e : {i : Fin (min a b) // i.val<(a+b-s)/2} ≃ Fin (min (min a b) ((a+b-s)/2)) :=
      ⟨fun i => ⟨i.val.val,lt_min i.val.isLt i.property⟩,
       fun i => ⟨⟨i.val,(lt_min_iff.mp i.isLt).1⟩,(lt_min_iff.mp i.isLt).2⟩,
       fun _ => rfl,fun _ => rfl⟩
    rw [Nat.card_congr e,Nat.card_fin]
  · rw [if_neg h]
    apply sum_eq_zero
    intro i _
    have hi := i.isLt
    apply if_neg
    omega

theorem absorb_cylinder (a b s : ℕ) (h : s%2=(a+b)%2) :
    (2:ℤ)*min (min a b) ((a+b-s)/2) + 2*((a-b-s:ℕ):ℤ) =
      ((a+b-s:ℕ):ℤ) + if b≤a then ((a-b-s:ℕ):ℤ) else -((b-a-s:ℕ):ℤ) := by
  split_ifs <;> omega

end
end X1Maps.Ch
namespace X1Maps.Ch
noncomputable section
open Finset Polynomial

def sk (a s t : ℕ) : ℚ := if (s+t)%2=a%2 then ((a-s-t)/2:ℕ) else 0
def jk (a b s : ℕ) : ℚ := if s%2=(a+b)%2 then ((min (min a b) ((a+b-s)/2):ℕ):ℚ) else 0

theorem split_expand {A : Type*} [AddCommMonoid A] [Module ℚ A]
    (B : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ →ₗ[ℚ] A) (a : ℕ) :
    (∑ r ∈ range (a-1), B (U r) (U (a-2-r))) =
      ∑ s ∈ range (a+1),∑ t ∈ range (a+1),sk a s t • B (E s) (E t) := by
  trans ∑ r ∈ range (a-1),∑ s ∈ range (a+1),∑ t ∈ range (a+1),
    (chip r s*chip (a-2-r) t) • B (E s) (E t)
  · apply sum_congr rfl
    intro r hr
    have hr' := mem_range.mp hr
    rw [u_pad r a (by omega),u_pad (a-2-r) a (by omega)]
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,Finset.smul_sum,mul_smul]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro s _
    apply sum_congr rfl
    intro t _
    exact smul_comm ..
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  rw [← Finset.sum_smul,split_kernel]
  rfl

theorem join_expand {A : Type*} [AddCommMonoid A] [Module ℚ A] (F : Polynomial ℚ →ₗ[ℚ] A)
    (a b : ℕ) (ha : 0<a) (hb : 0<b) :
    F (U (a-1)*U (b-1)) = ∑ s ∈ range (a+b+1),jk a b s • F (E s) := by
  rw [u_prod_range a b ha hb,map_sum]
  trans ∑ i ∈ range (min a b),∑ s ∈ range (a+b+1),chip (a+b-2-2*i) s • F (E s)
  · apply sum_congr rfl
    intro i _
    rw [u_pad _ (a+b) (by omega)]
    simp only [map_sum,map_smul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← Finset.sum_smul,join_kernel]
  rfl

end
end X1Maps.Ch

namespace X1Maps
noncomputable section
open Finset Polynomial TensorProduct
open scoped Classical TensorProduct
open Ch

def redBL {I : Type} [Fintype I] (Q : I → Poly) : Poly →ₗ[ℚ] Poly →ₗ[ℚ] Poly :=
  TensorProduct.curry
    ((LinearMap.mulLeft ℚ X).comp (TensorProduct.lift (twoHead H Q)) +
      ∑ c : I → Bool, (LinearMap.mul' ℚ Poly).comp (TensorProduct.map
        (redLin (fun i : {i // c i=false} => Q i.val)) (redLin (fun i : {i // ¬c i=false} => Q i.val))))

theorem redBL_apply {I : Type} [Fintype I] (Q : I → Poly) (p q : Poly) :
    redBL Q p q=redTwo p q Q := by
  rw [redBL,TensorProduct.curry_apply]
  simp only [LinearMap.add_apply,LinearMap.comp_apply,TensorProduct.lift.tmul,
    LinearMap.mulLeft_apply,LinearMap.sum_apply,TensorProduct.map_tmul,LinearMap.mul'_apply,redTwo]
  rfl

def incP {I : Type} (b : I → ℕ) : I → Poly := fun i => E (b i)

def rCorr {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) := redLin (incP b) (E a)

theorem rCorr_zero {I : Type} [Fintype I] (b : I → ℕ) : rCorr 0 b=0 := by simp [rCorr,E,redLin_one]

theorem rCorr_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (a : ℕ) (b : J → ℕ) :
    rCorr a (b ∘ e)=rCorr a b := by
  simp only [rCorr,redLin_apply]
  have he : IsEmpty I ↔ IsEmpty J := ⟨fun h => ⟨fun j => h.false (e.symm j)⟩,fun h => ⟨fun i => h.false (e i)⟩⟩
  simp only [diskTerm,he]
  congr 1
  rw [← H_reindex (Equiv.optionCongr e) (prepend (E a) (incP b))]
  apply H_congr
  intro i
  cases i <;> rfl

theorem rCorr2 {I : Type} [Fintype I] (s t : ℕ) (b : I → ℕ) :
    H (prepend (E s) (prepend (E t) (incP b)))=rCorr s (prepend t b) := by
  simp only [rCorr,redLin_apply,diskTerm,not_isEmpty_of_nonempty,if_false,sub_zero]
  apply H_congr
  intro i
  rcases i with _|(_|i) <;> rfl

def rSep {I : Type} [Fintype I] (s t : ℕ) (b : I → ℕ) : Poly :=
  ∑ c : I → Bool, rCorr s (fun i : {i // c i=false} => b i.val) *
    rCorr t (fun i : {i // ¬c i=false} => b i.val)

theorem r_join {I : Type} [Fintype I] (j : I) (a : ℕ) (b : I → ℕ) (ha : 0<a) (hb : 0<b j) :
    joinMap j (U (a-1)) (incP b) =
      (b j:ℚ) • ((∑ s ∈ range (a+b j+1),jk a (b j) s •
        rCorr s (fun i : {i // i≠j} => b i.val)) +
        diskTerm {i // i≠j} (U (a-1)*U (b j-1))) := by
  rw [joinMap_apply]
  have hd : (incP b j).derivative=(b j:Poly)*U (b j-1) := by
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    simp only [incP,E,hn,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,p_derivative,Nat.cast_add_one]
  rw [hd,← rootLin_apply]
  have hp : U (a-1)*((b j:Poly)*U (b j-1)) = (b j:ℚ) • (U (a-1)*U (b j-1)) := by
    rw [Polynomial.smul_eq_C_mul,Polynomial.C_eq_natCast]; ring
  rw [hp,map_smul]
  congr 1
  rw [rootLin_apply]
  let q := fun i : {i // i≠j} => incP b i.val
  have he := redLin_apply q (U (a-1)*U (b j-1))
  rw [join_expand (redLin q) a (b j) ha hb] at he
  change _=(∑ s ∈ range (a+b j+1),jk a (b j) s • redLin q (E s)) + _
  exact (sub_eq_iff_eq_add.mp he.symm).symm.symm

theorem r_root {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) (ha : 0<a) (hb : ∀ j,0<b j) :
    rCorr a b =
      (∑ s ∈ range (a+1),∑ t ∈ range (a+1),sk a s t • (X*rCorr s (prepend t b)+rSep s t b)) +
      ∑ j, (b j:ℚ) • ((∑ s ∈ range (a+b j+1),jk a (b j) s • rCorr s (fun i : {i // i≠j} => b i.val)) +
        diskTerm {i // i≠j} (U (a-1)*U (b j-1))) := by
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have h := red_loop n (incP b)
  rw [rCorr,E,if_neg ha.ne',hn] 
  rw [h,← hn]
  simp_rw [← redBL_apply]
  rw [show n=a-1 by omega,show a-1-1=a-2 by omega,split_expand]
  simp only [redBL_apply,redTwo,rCorr2,rSep]
  simp_rw [r_join _ a b ha (hb _)]
  rfl

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

def ann {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) : ℚ :=
  ∑ j, if (∀ k,k=j) ∧ a=b j then (b j:ℚ) else 0

theorem ann_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (a : ℕ) (b : J → ℕ) :
    ann a (b ∘ e)=ann a b := by
  unfold ann
  rw [← e.sum_comp (fun j : J => if (∀ k,k=j) ∧ a=b j then (b j:ℚ) else 0)]
  apply sum_congr (by ext i; simp)
  intro i _
  have he : (∀ k,k=i) ↔ (∀ k,k=e i) := by
    constructor
    · intro h k; obtain ⟨l,rfl⟩ := e.surjective k; rw [h l]
    · intro h k; exact e.injective (h (e k))
  simp only [he,Function.comp_apply]

def stableCorr {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) : Poly :=
  rCorr a b - Polynomial.C (ann a b)

theorem stable_reindex {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (a : ℕ) (b : J → ℕ) :
    stableCorr a (b ∘ e)=stableCorr a b := by rw [stableCorr,stableCorr,rCorr_reindex,ann_reindex]

theorem r_stable {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) :
    rCorr a b=stableCorr a b+Polynomial.C (ann a b) := by simp [stableCorr]

theorem stable_zero {I : Type} [Fintype I] (b : I → ℕ) : stableCorr 0 b=0 := by
  simp only [stableCorr,rCorr_zero]
  have ha : ann 0 b=0 := by
    apply Finset.sum_eq_zero
    intro j _
    split_ifs with h
    · rw [← h.2,Nat.cast_zero]
    · rfl
  simp [ha]

theorem stable_root {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) (ha : 0<a) (hb : ∀ j,0<b j) :
    stableCorr a b =
      (∑ s ∈ range (a+1),∑ t ∈ range (a+1),sk a s t • (X*rCorr s (prepend t b)+rSep s t b)) +
      ∑ j, (b j:ℚ) • ∑ s ∈ range (a+b j+1),jk a (b j) s • rCorr s (fun i : {i // i≠j} => b i.val) := by
  rw [stableCorr,r_root a b ha hb,sub_eq_iff_eq_add]
  simp only [smul_add,sum_add_distrib,add_assoc]
  congr 2
  rw [ann,map_sum]
  apply congrArg (_+·)
  apply sum_congr rfl
  intro j _
  have he : IsEmpty {i // i≠j} ↔ ∀ i,i=j := by
    constructor
    · intro h i; by_contra hi; exact h.false ⟨i,hi⟩
    · intro h; exact ⟨fun i => i.property (h i.val)⟩
  have eq : a-1=b j-1 ↔ a=b j := by have := hb j; omega
  simp only [diskTerm,he,disk_prod_u,eq]
  split_ifs <;> simp_all [Polynomial.smul_eq_C_mul]

abbrev slice {I : Type} (c : I → Bool) (v : Bool) := {i // c i=v}

def onSlice {I : Type} (c : I → Bool) (v : Bool) (b : I → ℕ) : slice c v → ℕ := fun i => b i.val

def onlyMask {I : Type} (v : Bool) (j : I) (i : I) := if i=j then v else !v

theorem mask_iff {I : Type} (c : I → Bool) (v : Bool) (j : I) :
    c=onlyMask v j ↔ c j=v ∧ ∀ k,c k=v → k=j := by
  constructor
  · rintro rfl
    simp only [onlyMask,ite_true,eq_self_iff_true,true_and]
    intro k hk
    by_contra h
    rw [if_neg h] at hk
    cases v <;> contradiction
  · rintro ⟨hj,hu⟩
    funext k
    by_cases hk : k=j
    · simpa [onlyMask,hk] using hj
    · have hn : c k≠v := fun he => hk (hu k he)
      cases v <;> cases hz : c k <;> simp_all [onlyMask]

theorem ann_slice {I : Type} [Fintype I] (c : I → Bool) (v : Bool) (a : ℕ) (b : I → ℕ) :
    ann a (onSlice c v b) = ∑ j, if c=onlyMask v j ∧ a=b j then (b j:ℚ) else 0 := by
  let f := fun j : I => if (∀ k,c k=v → k=j) ∧ a=b j then (b j:ℚ) else 0
  trans ∑ j : {i // c i=v},f j.val
  · unfold ann
    apply sum_congr rfl
    intro j _
    have ho : (∀ k : slice c v,k=j) ↔ ∀ k,c k=v → k=j.val := by
      constructor
      · intro h k hk; exact congrArg Subtype.val (h ⟨k,hk⟩)
      · intro h k; exact Subtype.ext (h k.val k.property)
    simp only [onSlice,f,ho]
  rw [← sum_if_sub (fun i => c i=v) f]
  apply sum_congr rfl
  intro j _
  simp only [mask_iff]
  dsimp only [f]
  split_ifs <;> simp_all

def residualEquiv {I : Type} (v : Bool) (j : I) : slice (onlyMask v j) (!v) ≃ {i // i≠j} :=
  Equiv.subtypeEquivRight fun i => by
    by_cases he : i=j <;> cases v <;> simp [onlyMask,he]

theorem stable_other {I : Type} [Fintype I] (v : Bool) (j : I) (t : ℕ) (b : I → ℕ) :
    stableCorr t (onSlice (onlyMask v j) (!v) b)=stableCorr t (fun i : {i // i≠j} => b i.val) :=
  stable_reindex (residualEquiv v j) t (fun i => b i.val)

theorem ann_other {I : Type} [Fintype I] (v : Bool) (j : I) (t : ℕ) (b : I → ℕ) :
    ann t (onSlice (onlyMask v j) (!v) b)=ann t (fun i : {i // i≠j} => b i.val) :=
  ann_reindex (residualEquiv v j) t (fun i => b i.val)

theorem collapse_ann {I : Type} [Fintype I] (v : Bool) (a : ℕ) (b : I → ℕ) (G : (I → Bool) → Poly) :
    (∑ c : I → Bool,Polynomial.C (ann a (onSlice c v b))*G c) =
      ∑ j,if a=b j then (b j:Poly)*G (onlyMask v j) else 0 := by
  simp_rw [ann_slice,map_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro j _
  rw [Finset.sum_eq_single (onlyMask v j)]
  · by_cases h : a=b j <;> simp [h]
  · intro c _ hc; simp [hc]
  · simp

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

theorem rCorr_congr {I : Type} {F G : Fintype I} (a : ℕ) (b c : I → ℕ) (h : ∀ i,b i=c i) :
    @rCorr I F a b=@rCorr I G a c := by
  cases Subsingleton.elim F G
  rw [funext h]

theorem rCorr_iso {I J : Type} [Fintype I] [Fintype J] (e : I ≃ J) (a : ℕ)
    (b : I → ℕ) (c : J → ℕ) (h : ∀ i,b i=c (e i)) : rCorr a b=rCorr a c := by
  rw [← rCorr_reindex e a c]
  exact rCorr_congr a _ _ h

theorem rSep_sides {I : Type} [Fintype I] (s t : ℕ) (b : I → ℕ) :
    rSep s t b=∑ c : I → Bool,rCorr s (onSlice c false b)*rCorr t (onSlice c true b) := by
  unfold rSep
  apply sum_congr (by ext i; simp)
  intro c _
  apply congrArg₂ (·*·)
  · exact rCorr_congr s _ _ (fun _ => rfl)
  · let e : {i // ¬c i=false} ≃ slice c true := Equiv.subtypeEquivRight (fun i => by cases c i <;> simp)
    apply rCorr_iso e
    intro i
    rfl

def ssPart {I : Type} [Fintype I] (s t : ℕ) (b : I → ℕ) : Poly :=
  ∑ c : I → Bool,stableCorr s (onSlice c false b)*stableCorr t (onSlice c true b)

def miss {I : Type} (b : I → ℕ) (j : I) : {i // i≠j} → ℕ := fun i => b i.val

def hit (b s : ℕ) (p : Poly) := if s=b then (b:Poly)*p else 0

theorem sep_collect {I : Type} [Fintype I] (s t : ℕ) (b : I → ℕ) :
    rSep s t b=ssPart s t b +
      (∑ j,hit (b j) s (stableCorr t (miss b j))) +
      (∑ j,hit (b j) t (stableCorr s (miss b j))) +
      ∑ j,hit (b j) s (Polynomial.C (ann t (miss b j))) := by
  have hl := collapse_ann false s b (fun c => stableCorr t (onSlice c true b))
  have hr := collapse_ann true t b (fun c => stableCorr s (onSlice c false b))
  have ha := collapse_ann false s b (fun c => Polynomial.C (ann t (onSlice c true b)))
  have hL (j : I) : stableCorr t (onSlice (onlyMask false j) true b)=stableCorr t (miss b j) :=
    stable_other false j t b
  have hR (j : I) : stableCorr s (onSlice (onlyMask true j) false b)=stableCorr s (miss b j) :=
    stable_other true j s b
  have hA (j : I) : ann t (onSlice (onlyMask false j) true b)=ann t (miss b j) :=
    ann_other false j t b
  simp only [hL] at hl
  simp only [hR] at hr
  simp only [hA] at ha
  rw [rSep_sides,ssPart]
  simp only [hit,← hl,← hr,← ha,← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  rw [r_stable,r_stable]
  ring

def cutL (a : ℕ) : (ℕ → ℕ → Poly) →ₗ[Poly] Poly :=
  ∑ s ∈ range (a+1),∑ t ∈ range (a+1),
    Polynomial.C (sk a s t) • (LinearMap.proj t : (ℕ → Poly) →ₗ[Poly] Poly).comp
      (LinearMap.proj s : (ℕ → ℕ → Poly) →ₗ[Poly] (ℕ → Poly))

def dotL (n : ℕ) (w : ℕ → ℚ) : (ℕ → Poly) →ₗ[Poly] Poly :=
  ∑ s ∈ range (n+1), Polynomial.C (w s) • LinearMap.proj s

theorem cutL_apply (a : ℕ) (f : ℕ → ℕ → Poly) :
    cutL a f=∑ s ∈ range (a+1),∑ t ∈ range (a+1),sk a s t • f s t := by
  simp only [cutL,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply,
    smul_eq_mul,Polynomial.smul_eq_C_mul]

theorem dotL_apply (n : ℕ) (w : ℕ → ℚ) (f : ℕ → Poly) :
    dotL n w f=∑ s ∈ range (n+1),w s • f s := by
  simp only [dotL,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,Polynomial.smul_eq_C_mul]

theorem sk_symm (a s t : ℕ) : sk a s t=sk a t s := by
  rw [sk,sk,add_comm s t,show a-s-t=a-t-s by omega]

theorem cut_swap (a : ℕ) (f : ℕ → ℕ → Poly) : cutL a (fun s t => f t s)=cutL a f := by
  rw [cutL_apply,cutL_apply,Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro t _
  rw [sk_symm a t s]

private theorem sk_zero (a b s : ℕ) (h : a<b ∨ a<s) : sk a b s=0 := by
  unfold sk
  rw [show a-b-s=0 by omega]
  split_ifs <;> rfl

theorem cut_hit (a b : ℕ) (f : ℕ → Poly) :
    cutL a (fun s t => hit b s (f t)) =
      (b:Poly) * dotL (a+b) (sk a b) f := by
  rw [cutL_apply,dotL_apply,Finset.mul_sum]
  trans ∑ t ∈ range (a+1),(b:Poly)*(sk a b t • f t)
  · rw [Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    by_cases hb : b∈range (a+1)
    · rw [Finset.sum_eq_single_of_mem b hb]
      · simp [hit,Polynomial.smul_eq_C_mul,mul_left_comm]
      · intro s _ hs; simp [hit,hs]
    · have hh : a<b := by simpa using hb
      rw [sk_zero a b t (Or.inl hh),zero_smul,mul_zero]
      apply sum_eq_zero
      intro s hs
      have hn : s≠b := fun he => hb (he ▸ hs)
      simp [hit,hn]
  · apply sum_subset (range_mono (by omega))
    intro t _ ht
    have hh : a<t := by simpa using ht
    simp [sk_zero a b t (Or.inr hh)]

theorem cut_hit_right (a b : ℕ) (f : ℕ → Poly) :
    cutL a (fun s t => hit b t (f s)) = (b:Poly)*dotL (a+b) (sk a b) f :=
  (cut_swap a (fun s t => hit b s (f t))).trans (cut_hit a b f)

def joinWeight (a b s : ℕ) : ℚ := jk a b s+2*sk a b s
def annWeight (a b s : ℕ) : ℚ := jk a b s+sk a b s

theorem dot_joinWeight (a b : ℕ) (f : ℕ → Poly) :
    dotL (a+b) (joinWeight a b) f=dotL (a+b) (jk a b) f+dotL (a+b) (sk a b) f+dotL (a+b) (sk a b) f := by
  simp only [dotL_apply,← sum_add_distrib]
  apply sum_congr rfl
  intro s _
  simp only [joinWeight,two_mul,add_smul]
  abel

theorem dot_annWeight (a b : ℕ) (f : ℕ → Poly) :
    dotL (a+b) (annWeight a b) f=dotL (a+b) (jk a b) f+dotL (a+b) (sk a b) f := by
  simp only [dotL_apply,annWeight,add_smul,sum_add_distrib]

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

theorem cut_add (a : ℕ) (f g : ℕ → ℕ → Poly) :
    cutL a (fun s t => f s t+g s t)=cutL a f+cutL a g := map_add (cutL a) f g

theorem cut_mul (a : ℕ) (c : Poly) (f : ℕ → ℕ → Poly) :
    cutL a (fun s t => c*f s t)=c*cutL a f := map_smul (cutL a) c f

theorem cut_sum {I : Type} [Fintype I] (a : ℕ) (f : I → ℕ → ℕ → Poly) :
    cutL a (fun s t => ∑ j,f j s t)=∑ j,cutL a (f j) := by
  rw [← map_sum]
  apply congrArg (cutL a)
  funext s t
  simp only [Finset.sum_apply]

theorem dot_add (n : ℕ) (w : ℕ → ℚ) (f g : ℕ → Poly) :
    dotL n w (fun s => f s+g s)=dotL n w f+dotL n w g := map_add (dotL n w) f g

def source {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) : Poly :=
  X*cutL a (fun s t => Polynomial.C (ann s (prepend t b))) +
    ∑ j,(b j:Poly)*dotL (a+b j) (annWeight a (b j)) (fun s => Polynomial.C (ann s (miss b j)))

theorem clean_root {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) (ha : 0<a) (hb : ∀ j,0<b j) :
    stableCorr a b =
      X*cutL a (fun s t => stableCorr s (prepend t b)) +
      cutL a (fun s t => ssPart s t b) +
      (∑ j, (b j:Poly)*dotL (a+b j) (joinWeight a (b j)) (fun s => stableCorr s (miss b j))) +
      source a b := by
  have h : stableCorr a b = cutL a (fun s t => X*rCorr s (prepend t b)+rSep s t b) +
      ∑ j, (b j:Poly)*dotL (a+b j) (jk a (b j)) (fun s => rCorr s (miss b j)) := by
    rw [stable_root a b ha hb,cutL_apply]
    simp only [dotL_apply,Polynomial.smul_eq_C_mul,Polynomial.C_eq_natCast]
    apply congrArg (_+·)
    apply sum_congr rfl
    intro j _
    apply congrArg ((b j:Poly)*·)
    apply sum_congr rfl
    intro s _
    apply congrArg (Polynomial.C (jk a (b j) s)*·)
    exact rCorr_congr s _ _ (fun _ => rfl)
  rw [h,source]
  simp only [r_stable,sep_collect,mul_add,cut_add,cut_mul,cut_sum,cut_hit,cut_hit_right,
    dot_add,dot_joinWeight,dot_annWeight,mul_add,sum_add_distrib]
  abel

end
end X1Maps

namespace X1Maps
open Finset Polynomial

noncomputable def bin (n k : ℕ) : ℚ := n.choose k

private theorem bin_prev (n k : ℕ) (hk : k ≤ n) :
    bin (n+1) (k+1) * (k+1) = (n+1) * bin n k := by
  have h := Nat.choose_mul (n := n+1) (k := k+1) (s := 1) (by omega)
  simp only [Nat.choose_one_right, Nat.add_sub_cancel] at h
  unfold bin
  exact_mod_cast h

private theorem bin_down (n k : ℕ) (hk : k ≤ n+1) :
    bin (n+1) k * ((n:ℚ) + 1 - k) = ((n:ℚ)+1) * bin n k := by
  have h := Nat.choose_mul_succ_eq n k
  unfold bin
  rw [← Nat.cast_add_one, ← Nat.cast_sub hk]
  exact_mod_cast h.symm.trans (Nat.mul_comm _ _)

private theorem bin_cancel (v k : ℕ) (hk : k ≤ v) :
    ((k:ℚ)+1) * (2*(v+1)-(k+1)) * bin (2*(v+1)) (k+1) =
      (2*(v:ℚ)+2) * (2*v+1) * bin (2*v) k := by
  have h := bin_prev (2*v+1) k (by omega)
  have h' := bin_down (2*v) k (by omega)
  have he : 2*(v+1) = (2*v+1)+1 := by omega
  rw [he]
  push_cast at h h'
  calc
    _ = (2*(v:ℚ)+2 - (k+1)) * (bin (2*v+1+1) (k+1) * (k+1)) := by ring
    _ = ((2*(v:ℚ)+1)+1) * (bin (2*v+1) k * (2*v+1-k)) := by rw [h]; ring
    _ = _ := by rw [h']; ring

private theorem bin_center (v : ℕ) :
    ((v:ℚ)+1)^2 * bin (2*(v+1)) (v+1) =
       (2*(v:ℚ)+2) * (2*v+1) * bin (2*v) v := by
  have h := bin_cancel v v le_rfl
  convert h using 1 <;> ring

noncomputable def oddWeight (m v k : ℕ) : ℚ :=
  2 * ((v:ℚ)-k)^(2*m+1) * bin (2*v) k

noncomputable def moment (m v : ℕ) : ℚ :=
  ∑ k ∈ range v, oddWeight m v k

private theorem moment_zero (v : ℕ) : moment 0 v = (v:ℚ) * bin (2*v) v := by
  unfold moment
  let F : ℕ → ℚ := fun k => (k:ℚ)*bin (2*v) k
  calc
    _ = ∑ k ∈ range v, (F (k+1)- F k) := by
      apply sum_congr rfl
      intro k hk
      have h := Nat.choose_succ_right_eq (2*v) k
      have hk' : k ≤ 2*v := by have := mem_range.mp hk; omega
      have he : bin (2*v) (k+1) * ((k:ℚ)+1) =
        bin (2*v) k * (2*(v:ℚ)-k) := by
        have z := congrArg (fun i : ℕ => (i : ℚ)) h
        simpa [bin, Nat.cast_sub hk'] using z
      simp only [F, oddWeight, mul_zero, zero_add, pow_one, Nat.cast_add_one]
      linarith only [he]
    _ = _ := by rw [sum_range_sub]; simp [F]

private theorem weight_step (m v k : ℕ) (hk : k ≤ v) :
    oddWeight (m+1) (v+1) (k+1) =
      ((v:ℚ)+1)^2 * oddWeight m (v+1) (k+1) -
      ((2*(v:ℚ)+2)*(2*v+1)) * oddWeight m v k := by
  have h := bin_cancel v k hk
  unfold oddWeight
  push_cast
  have hp : 2*(m+1)+1 = (2*m+1)+2 := by omega
  rw [hp, pow_add]
  ring_nf at h ⊢ <;> try assumption
  all_goals
    linear_combination -2 * ((v:ℚ)-k)^(2*m+1) * h

private theorem moment_step (m v : ℕ) :
    moment (m+1) (v+1) = ((v:ℚ)+1)^2 * moment m (v+1) -
      ((2*(v:ℚ)+2)*(2*v+1))*moment m v := by
  unfold moment
  rw [sum_range_succ', sum_range_succ' (f := oddWeight m (v+1))]
  have hs := sum_congr (rfl : range v = range v) (fun k hk => weight_step m v k (le_of_lt (mem_range.mp hk)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
  rw [hs]
  have h0 : oddWeight (m+1) (v+1) 0 = ((v:ℚ)+1)^2 * oddWeight m (v+1) 0 := by
    simp only [oddWeight, Nat.cast_add_one, Nat.cast_zero, sub_zero]
    rw [show 2*(m+1)+1=(2*m+1)+2 by omega, pow_add]
    ring
  rw [h0]
  ring

noncomputable def momentPoly : ℕ → Polynomial ℚ
  | 0 => X
  | m+1 => X^2 * (momentPoly m - (momentPoly m).comp (X-1))

theorem moment_eq (m v : ℕ) :
    moment m v = bin (2*v) v * (momentPoly m).eval (v:ℚ) := by
  induction m generalizing v with
  | zero => simpa [momentPoly, mul_comm] using moment_zero v
  | succ m ih =>
    cases v with
    | zero => simp [moment, momentPoly]
    | succ v =>
      rw [moment_step, ih, ih]
      simp only [momentPoly, eval_mul, eval_pow, eval_X, eval_sub, eval_comp,
        eval_one, Nat.cast_add_one, add_sub_cancel_right]
      linear_combination ((momentPoly m).eval (v:ℚ)) * bin_center v

end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial

theorem central_catalan (v : ℕ) : bin (2*v) v=((v:ℚ)+1)*(catalan v:ℚ) := by
  have h := succ_mul_catalan_eq_centralBinom v
  unfold bin
  exact_mod_cast h.symm

theorem center_difference (v : ℕ) (hv : 0<v) :
    bin (2*v) v - bin (2*v) (v-1) = (catalan v:ℚ) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hv.ne'
  have h := Nat.choose_succ_right_eq (2*(n+1)) n
  have hz := congrArg (fun t : ℕ => (t:ℚ)) h
  have hn : n ≤ 2*(n+1) := by omega
  simp only [Nat.cast_mul,Nat.cast_sub hn,Nat.cast_add_one,Nat.cast_ofNat] at hz
  have hc := central_catalan (n+1)
  change ((2*(n+1)).choose (n+1):ℚ)-((2*(n+1)).choose n:ℚ)=_
  change ((2*(n+1)).choose (n+1):ℚ)=_ at hc
  have h2 : (n:ℚ)+2≠0 := by positivity
  apply mul_right_cancel₀ h2
  push_cast at hc
  linear_combination (norm := ring_nf) hz + hc
  rw [Nat.one_add] <;> ring

theorem annular_bin (v : ℕ) :
    (∑ k ∈ range v, (2*((v:ℚ)-k))*(bin (2*v) k)^2) =
      (v:ℚ)/2*(bin (2*v) v)^2 := by
  by_cases hv : v=0
  · simp [hv]
  let F := fun k : ℕ => (k:ℚ)^2*(bin (2*v) k)^2
  have hstep (k : ℕ) (hk : k∈range v) :
      (2*(v:ℚ))*((2*((v:ℚ)-k))*(bin (2*v) k)^2) = F (k+1)-F k := by
    have he := Nat.choose_succ_right_eq (2*v) k
    have hkv : k≤2*v := by have := mem_range.mp hk; omega
    have hq := congrArg (fun t : ℕ => (t:ℚ)) he
    have h' : (bin (2*v) (k+1))*((k:ℚ)+1)=(bin (2*v) k)*(2*(v:ℚ)-k) := by
      simpa [bin,Nat.cast_sub hkv] using hq
    have hsq := congrArg (fun t : ℚ => t^2) h'
    dsimp [F]
    push_cast
    linear_combination (norm := ring_nf) -hsq
  apply mul_left_cancel₀ (show 2*(v:ℚ)≠0 by exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hv))
  rw [Finset.mul_sum,Finset.sum_congr rfl hstep,Finset.sum_range_sub]
  simp only [F,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul,sub_zero]
  ring

theorem torus_sum (n : ℕ) :
    ∑ r ∈ range n, (r:ℚ)*((n:ℚ)-r)=((n:ℚ)^3-n)/6 := by
  have hi (n : ℕ) : (∑ r ∈ range n,(r:ℚ))=((n:ℚ)^2-n)/2 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ,ih]; push_cast; ring
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    have he (i : ℕ) : (i:ℚ)*(n+1-i)=(i:ℚ)*(n-i)+i := by ring
    simp_rw [he,sum_add_distrib,ih,hi]
    ring

theorem pants_weight (a b c : ℕ) (he : (a+b+c)%2=0) :
    min (min a b) ((a+b-c)/2)+min (min a c) ((a+c-b)/2)+(a-b-c)=a := by
  omega

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

theorem ann_nonone {I : Type} [Fintype I] (h : Fintype.card I≠1) (a : ℕ) (b : I → ℕ) : ann a b=0 := by
  apply sum_eq_zero
  intro j _
  apply if_neg
  rintro ⟨hh,_⟩
  letI : Unique I := ⟨⟨j⟩,hh⟩
  exact h Fintype.card_unique

theorem ann_unique {I : Type} [Fintype I] [Unique I] (a : ℕ) (b : I → ℕ) :
    ann a b=if a=b default then (b default:ℚ) else 0 := by
  rw [ann,Fintype.sum_unique]
  simp only [show ∀ k : I,k=default from fun k => Subsingleton.elim _ _,forall_true_iff,true_and]

theorem ann_nonzero_arg {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) (j : I) (h : b j=0) :
    ann a b=0 := by
  apply sum_eq_zero
  intro k _
  split_ifs with hk
  · rw [← hk.1 j,h,Nat.cast_zero]
  · rfl

theorem H_unit_at {J : Type} [Fintype J] (Q : J → Poly) (j k : J) (h : Q j=1) (hk : k≠j) : H Q=0 := by
  let e := Equiv.optionSubtypeNe j
  have he : Q ∘ e=prepend 1 (fun i : {i // i≠j} => Q i.val) := by
    funext i
    cases i with
    | none => exact h
    | some i => rfl
  haveI : Nonempty {i // i≠j} := ⟨⟨k,hk⟩⟩
  rw [← H_reindex e Q,he,H_root_one]

theorem stable_tail_zero {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) (j : I) (h : b j=0) :
    stableCorr a b=0 := by
  haveI : Nonempty I := ⟨j⟩
  rw [stableCorr,ann_nonzero_arg a b j h,rCorr,redLin_apply,H_unit_at _ (some j) none
    (by simp [prepend,incP,E,h]) (by simp)]
  simp [diskTerm,not_isEmpty_of_nonempty]

theorem card_miss {I : Type} [Fintype I] (j : I) :
    Fintype.card {i // i≠j}+1=Fintype.card I := by
  simpa only [Fintype.card_option] using Fintype.card_congr (Equiv.optionSubtypeNe j)

theorem source_general {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ)
    (h₁ : Fintype.card I≠0) (h₂ : Fintype.card I≠2) : source a b=0 := by
  have hx (s t : ℕ) : ann s (prepend t b)=0 :=
    ann_nonone (by rw [Fintype.card_option]; omega) s _
  have hy (j : I) (s : ℕ) : ann s (miss b j)=0 :=
    ann_nonone (by have := card_miss j; omega) s _
  simp only [source,hx,hy,map_zero,dotL_apply,cutL_apply,smul_zero,sum_const_zero,mul_zero,add_zero]

theorem torus_weight (a : ℕ) :
    (∑ s ∈ range (a+1),sk a s s*(s:ℚ)) =
      if a%2=0 then (a:ℚ)*((a:ℚ)^2-4)/48 else 0 := by
  by_cases ha : a%2=0
  · obtain ⟨n,hn⟩ := Nat.even_iff.mpr ha
    have he : a=2*n := by omega
    clear hn
    subst a
    rw [if_pos ha]
    trans ∑ s ∈ range n,(s:ℚ)*((n:ℚ)-s)
    · symm
      trans ∑ s ∈ range n,sk (2*n) s s * (s:ℚ)
      · apply sum_congr rfl
        intro s hs
        have hs' := mem_range.mp hs
        have hp : (s+s)%2=(2*n)%2 := by omega
        rw [sk,if_pos hp,show (2*n-s-s)/2=n-s by omega,Nat.cast_sub hs'.le,mul_comm]
      · apply sum_subset (range_mono (by omega))
        intro s _ hs
        have hns : n ≤ s := by simpa using hs
        simp [sk,show 2*n-s-s=0 by omega]
    · rw [torus_sum]; push_cast; ring
  · rw [if_neg ha]
    apply sum_eq_zero
    intro s _
    simp [sk,show (s+s)%2≠a%2 by omega]

theorem source_empty {I : Type} [Fintype I] [IsEmpty I] (a : ℕ) (b : I → ℕ) :
    source a b=X*Polynomial.C (if a%2=0 then (a:ℚ)*((a:ℚ)^2-4)/48 else 0) := by
  have hA (s t : ℕ) : ann s (prepend t b) = if s=t then (t:ℚ) else 0 := by
    rw [ann_unique]; rfl
  rw [source,Fintype.sum_empty,add_zero,cutL_apply,← torus_weight,map_sum]
  congr 1
  apply sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single s]
  · simp [hA,Polynomial.smul_eq_C_mul]
  · intro t _ ht; simp [hA,Ne.symm ht]
  · simp_all

theorem annWeight_pair (a b c : ℕ) :
    annWeight a b c+annWeight a c b=if (a+b+c)%2=0 then (a:ℚ) else 0 := by
  by_cases he : (a+b+c)%2=0
  · simp only [annWeight,jk,sk,if_pos he,if_pos (by omega : c%2=(a+b)%2),
      if_pos (by omega : b%2=(a+c)%2),if_pos (by omega : (b+c)%2=a%2),
      if_pos (by omega : (c+b)%2=a%2)]
    exact_mod_cast (show min (min a b) ((a+b-c)/2)+(a-b-c)/2+
      (min (min a c) ((a+c-b)/2)+(a-c-b)/2)=a by have := pants_weight a b c he; omega)
  · simp [annWeight,jk,sk,he,show c%2≠(a+b)%2 by omega,show b%2≠(a+c)%2 by omega,
      show (b+c)%2≠a%2 by omega,show (c+b)%2≠a%2 by omega]

theorem dot_indicator (a b c : ℕ) :
    dotL (a+b) (annWeight a b) (fun s => Polynomial.C (if s=c then (c:ℚ) else 0)) =
      Polynomial.C (annWeight a b c*(c:ℚ)) := by
  rw [dotL_apply]
  by_cases hm : c∈range (a+b+1)
  · rw [Finset.sum_eq_single_of_mem c hm]
    · simp [Polynomial.smul_eq_C_mul]
    · intro s _ hs; simp [hs]
  · have hl : a+b<c := by simpa using hm
    have hz : annWeight a b c=0 := by
      unfold annWeight jk sk
      simp [show a+b-c=0 by omega,show a-b-c=0 by omega]
    rw [hz,zero_mul,map_zero]
    apply sum_eq_zero
    intro s hs
    have hn : s≠c := fun h => hm (h ▸ hs)
    simp [hn]

private theorem ann_miss_pair {I : Type} [Fintype I] (j k : I) (hne : j≠k)
    (hall : ∀ i,i=j ∨ i=k) (s : ℕ) (b : I → ℕ) :
    ann s (miss b j)=if s=b k then (b k:ℚ) else 0 := by
  letI : Unique {i // i≠j} := ⟨⟨⟨k,Ne.symm hne⟩⟩,fun q => Subtype.ext ((hall q.val).resolve_left q.property)⟩
  rw [ann_unique]
  rfl

theorem source_two {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) (h : Fintype.card I=2) :
    source a b=Polynomial.C (if (a+∑ i,b i)%2=0 then (a:ℚ)*∏ i,(b i:ℚ) else 0) := by
  have hx (s t : ℕ) : ann s (prepend t b)=0 := ann_nonone (by rw [Fintype.card_option,h]; decide) s _
  obtain ⟨j,k,hjk,hu⟩ := Finset.card_eq_two.mp (show (univ : Finset I).card=2 by simpa using h)
  have hall (i : I) : i=j ∨ i=k := by
    have hh := mem_univ i
    rw [hu] at hh
    simpa using hh
  have h1 := fun s => ann_miss_pair j k hjk hall s b
  have h2 := fun s => ann_miss_pair k j (Ne.symm hjk) (fun i => (hall i).symm) s b
  simp only [source,hx,map_zero,cutL_apply,smul_zero,sum_const_zero,mul_zero,zero_add,
    hu,sum_pair hjk,prod_pair hjk,h1,h2,dot_indicator,← Polynomial.C_eq_natCast,← map_mul,← map_add]
  apply congrArg Polynomial.C
  have hw := annWeight_pair a (b j) (b k)
  by_cases he : (a+b j+b k)%2=0
  · rw [if_pos he] at hw
    rw [if_pos (by omega)]
    linear_combination ((b j:ℚ)*(b k:ℚ))*hw
  · rw [if_neg he] at hw
    rw [if_neg (by omega)]
    linear_combination ((b j:ℚ)*(b k:ℚ))*hw

theorem r_empty_coeff {I : Type} [Fintype I] [IsEmpty I] (a : ℕ) (b : I → ℕ) :
    (rCorr a b).coeff 0=0 := redLin_empty_coeff .. 

theorem stable_unstable {I : Type} [Fintype I] (g a : ℕ) (b : I → ℕ)
    (hu : 2*g+Fintype.card I+1≤2) : (stableCorr a b).coeff g=0 := by
  have hg : g=0 := by omega
  subst g
  by_cases ha : a=0
  · simp [ha,stable_zero]
  by_cases hb : ∀ j,0<b j
  swap
  · obtain ⟨j,hj⟩ := Classical.not_forall.mp hb
    rw [stable_tail_zero a b j (by omega)]
    simp
  rcases isEmpty_or_nonempty I with he|he
  · simpa [stableCorr,ann] using r_empty_coeff a b
  · have hcard : Fintype.card I=1 := by have := Fintype.card_pos_iff.mpr he; omega
    obtain ⟨u⟩ := (Nat.card_eq_one_iff_unique.mp (by rwa [Nat.card_eq_fintype_card] : Nat.card I=1)).2
    have hsub := (Nat.card_eq_one_iff_unique.mp (by rwa [Nat.card_eq_fintype_card] : Nat.card I=1)).1
    haveI : Unique I := ⟨⟨u⟩,fun i => hsub.allEq i u⟩
    have hM (j : I) : IsEmpty {i // i≠j} := ⟨fun q => q.property (hsub.allEq _ _)⟩
    have hs (s t : ℕ) : (rSep s t b).coeff 0=0 := by
      rw [rSep_sides,finsetSum_coeff]
      apply sum_eq_zero
      intro c _
      rw [mul_coeff_zero]
      by_cases hc : c u=false
      · haveI : IsEmpty (slice c true) := ⟨fun q => by
          have hq := q.property
          rw [hsub.allEq q.val u,hc] at hq
          contradiction⟩
        rw [r_empty_coeff t (onSlice c true b),mul_zero]
      · haveI : IsEmpty (slice c false) := ⟨fun q => hc ((congrArg c (hsub.allEq u q.val)).trans q.property)⟩
        rw [r_empty_coeff s (onSlice c false b),zero_mul]
    rw [stable_root a b (by omega) hb]
    simp only [coeff_add,finsetSum_coeff,Polynomial.coeff_smul,coeff_X_mul_zero,hs,
      zero_add,smul_zero,sum_const_zero]
    apply sum_eq_zero
    intro j _
    letI := hM j
    simp [r_empty_coeff]


end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

def qCut (a : ℕ) (f : ℕ → ℕ → ℚ) := ∑ s ∈ range (a+1),∑ t ∈ range (a+1),sk a s t*f s t

def qJoin (a b : ℕ) (f : ℕ → ℚ) := ∑ s ∈ range (a+b+1),joinWeight a b s*f s

def val {I : Type} [Fintype I] (g a : ℕ) (b : I → ℕ) := (stableCorr a b).coeff g

def trueSideEquiv {I : Type} (c : I → Bool) : {i // ¬c i=false} ≃ slice c true :=
  Equiv.subtypeEquivRight (fun i => by cases c i <;> simp)

theorem stable_true_neg {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) (c : I → Bool) :
    stableCorr a (onSlice c true b)=stableCorr a (fun i : {i // ¬c i=false} => b i.val) :=
  (stable_reindex (trueSideEquiv c) a (onSlice c true b)).symm

theorem cut_coeff (a : ℕ) (f : ℕ → ℕ → Poly) (g : ℕ) :
    (cutL a f).coeff g=qCut a (fun s t => (f s t).coeff g) := by
  simp only [cutL_apply,qCut,finsetSum_coeff,Polynomial.coeff_smul,smul_eq_mul]

theorem qCut_sum {I : Type} [Fintype I] (a : ℕ) (F : I → ℕ → ℕ → ℚ) :
    qCut a (fun s t => ∑ i,F i s t)=∑ i,qCut a (F i) := by
  simp only [qCut,Finset.mul_sum]
  conv_lhs =>
    enter [2,s]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

theorem ss_coeff {I : Type} [Fintype I] (g s t : ℕ) (b : I → ℕ) :
    (ssPart s t b).coeff g=∑ c : I → Bool,∑ k : Fin (g+1),
      val k.val s (onSlice c false b)*val (g-k.val) t (fun i : {i // ¬c i=false} => b i.val) := by
  rw [ssPart,finsetSum_coeff]
  apply sum_congr rfl
  intro c _
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Fin.sum_univ_eq_sum_range (fun k => val k s (onSlice c false b)*val (g-k) t (fun i : {i // ¬c i=false} => b i.val)) (g+1)]
  simp only [stable_true_neg,val]

theorem val_root {I : Type} [Fintype I] (g a : ℕ) (b : I → ℕ) (ha : 0<a) (hb : ∀ j,0<b j) :
    val g a b= (if g=0 then 0 else qCut a (fun s t => val (g-1) s (prepend t b))) +
      (∑ c : I → Bool,∑ k : Fin (g+1),qCut a (fun s t =>
        val k.val s (onSlice c false b)*val (g-k.val) t (fun i : {i // ¬c i=false} => b i.val))) +
      (∑ j,(b j:ℚ)*qJoin a (b j) (fun s => val g s (miss b j))) +
      (source a b).coeff g := by
  unfold val
  rw [clean_root a b ha hb]
  simp only [coeff_add,cut_coeff,ss_coeff,qCut_sum,finsetSum_coeff,dotL_apply,← Polynomial.C_eq_natCast,
    coeff_C_mul,Polynomial.coeff_smul,smul_eq_mul,qJoin]
  cases g with
  | zero => simp [coeff_X_mul_zero,val]
  | succ g => simp only [coeff_X_mul,Nat.succ_sub_one,Nat.succ_ne_zero,if_false,cut_coeff,val]

end
end X1Maps
namespace X1Maps.Ch
noncomputable section
open Finset Polynomial Polynomial.Chebyshev

theorem even_power (v : ℕ) : (X : Polynomial ℚ)^(2*v) =
    ((2*v).choose v : Polynomial ℚ) +
      ∑ k ∈ range v, ((2*v).choose k : Polynomial ℚ) * P (2*(v-k)) := by
  let F := fun k : ℕ => ((2*v).choose k : Polynomial ℚ) * Polynomial.Chebyshev.C ℚ ((2*v:ℕ)-2*(k:ℤ))
  have h := choose_shift (2*v) 0
  change (∑ k ∈ range (2*v+1), _ ) = _ at h
  simp only [Int.zero_add,C_zero] at h
  change (∑ k ∈ range (2*v+1), F k) = X^(2*v)*2 at h
  have fold : (∑ k ∈ range v, F (v+1+k)) = ∑ k ∈ range v, F k := by
    rw [← sum_range_reflect F v]
    apply sum_congr rfl
    intro k hk
    have hkv := mem_range.mp hk
    have hi : 2*v-(v+1+k)=v-1-k := by omega
    have hc := Nat.choose_symm (n := 2*v) (k := v+1+k) (by omega)
    have he : ((2*v:ℕ):ℤ)-2*((v+1+k:ℕ):ℤ) =
       -(((2*v:ℕ):ℤ)-2*((v-1-k:ℕ):ℤ)) := by omega
    simp only [F, he, C_neg, ← hi, hc]
  rw [show 2*v+1 = (v+1)+v by omega, sum_range_add,fold,sum_range_succ] at h
  have hcen : F v = ((2*v).choose v:Polynomial ℚ)*2 := by simp [F]
  have hlow : (∑ k ∈ range v,F k) = ∑ k ∈ range v, ((2*v).choose k : Polynomial ℚ)*P (2*(v-k)) := by
    apply sum_congr rfl
    intro k hk
    dsimp only [F,P]
    congr 2
    have := mem_range.mp hk
    omega
  rw [hcen,hlow] at h
  apply mul_right_cancel₀ (show (2:Polynomial ℚ) ≠ 0 by norm_num)
  linear_combination (norm := ring_nf) -h

end
end X1Maps.Ch
namespace X1Maps
open Polynomial

private theorem difference_coeff (p : Polynomial ℚ) (n : ℕ) (hp : p.natDegree ≤ n+1) :
    (p-p.comp (X-1)).coeff n = ((n:ℚ)+1) * p.coeff (n+1) := by
  have hd : (hasseDeriv n p).natDegree ≤ 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [hasseDeriv_coeff,coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i+n),mul_zero]
  have he := congrArg (Polynomial.eval (-1 : ℚ)) (eq_X_add_C_of_natDegree_le_one hd)
  have ht : p.comp (X-1) = taylor (-1) p := by simp [taylor_apply,sub_eq_add_neg]
  rw [ht,coeff_sub,taylor_coeff,he]
  simp only [eval_add,eval_mul,eval_C,eval_X,hasseDeriv_coeff,zero_add,Nat.choose_self,
    Nat.cast_one,one_mul]
  rw [Nat.add_comm 1 n,Nat.choose_succ_self_right]
  push_cast
  ring

private theorem difference_le (p : Polynomial ℚ) (n : ℕ) (hp : p.natDegree=n+1) :
    (p-p.comp (X-1)).natDegree ≤ n := by
  have ht : p.comp (X-1) = taylor (-1) p := by simp [taylor_apply,sub_eq_add_neg]
  rw [ht,natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with h|h
  · subst k
    rw [coeff_sub]
    change p.coeff (n+1)-((taylor (-1)) p).coeff (n+1)=0
    rw [← hp,coeff_natDegree,coeff_taylor_natDegree,sub_self]
  · rw [coeff_sub,coeff_eq_zero_of_natDegree_lt (hp ▸ h),
      coeff_eq_zero_of_natDegree_lt (by simpa only [natDegree_taylor,hp] using h),sub_self]

theorem momentPoly_degree (m : ℕ) :
    (momentPoly m).natDegree=m+1 ∧ (momentPoly m).leadingCoeff=(m.factorial:ℚ) := by
  induction m with
  | zero => simp [momentPoly]
  | succ m ih =>
    let P := momentPoly m - (momentPoly m).comp (X-1)
    have hc : P.coeff m = ((m:ℚ)+1) * m.factorial := by
      rw [show P.coeff m = _ from difference_coeff _ _ ih.1.le, ← ih.1,coeff_natDegree,ih.2]
    have hne : P.coeff m ≠ 0 := by rw [hc]; positivity
    have hd : P.natDegree=m := natDegree_eq_of_le_of_coeff_ne_zero (difference_le _ _ ih.1) hne
    have hn : P≠0 := by intro h; simp [h] at hne
    change (X^2*P).natDegree=m+1+1 ∧ (X^2*P).leadingCoeff=_
    constructor
    · rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hn,natDegree_X_pow,hd]
      omega
    · rw [leadingCoeff_mul,leadingCoeff_X_pow,one_mul,← coeff_natDegree,hd,hc,Nat.factorial_succ]
      push_cast
      ring

end X1Maps
namespace X1Maps.Parity
noncomputable section
open PowerSeries
abbrev PS := PowerSeries ℚ

def T : PS := PowerSeries.mk fun n => if n%2=1 then 1 else 0
def S : PS := 1+2*(X*T)

theorem denT : (1-X^2)*T=X := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',coeff_X]
  simp only [T,coeff_mk]
  cases n with
  | zero => norm_num
  | succ n =>
    cases n with
    | zero => norm_num
    | succ n =>
      simp only [show 2≤n+1+1 by omega,if_true,show n+1+1-2=n by omega,
        show (n+1+1)%2=n%2 by omega,sub_self]
      simp

private theorem den_ne : (1-(X:PS)^2)≠0 := by
  intro h
  have hh := congrArg (PowerSeries.constantCoeff (R := ℚ)) h
  simpa using hh

def theta (f : PS) : PS := X * derivative ℚ f

theorem theta_coeff (n : ℕ) (f : PS) : coeff n (theta f)=(n:ℚ)*coeff n f := by
  cases n with
  | zero => simp [theta]
  | succ n => rw [theta,coeff_succ_X_mul,coeff_derivative,Nat.cast_add_one,mul_comm]

theorem theta_add (f g : PS) : theta (f+g)=theta f+theta g := by simp [theta,mul_add]
theorem theta_mul (f g : PS) : theta (f*g)=theta f*g+f*theta g := by
  simp only [theta,Derivation.leibniz,smul_eq_mul]
  ring

theorem theta_nat (n : ℕ) : theta (n:PS)=0 := by
  induction n with
  | zero => simp [theta]
  | succ n ih => rw [Nat.cast_add_one,theta_add,ih]; simp [theta]

theorem theta_T : theta T = T*S := by
  have hd := congrArg (derivative ℚ) denT
  simp only [Derivation.leibniz,smul_eq_mul,map_sub,derivative_one,derivative_pow,
    derivative_X,Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one] at hd
  apply mul_right_cancel₀ den_ne
  unfold theta S
  linear_combination (norm := ring_nf) (X:PS)*hd - (1+2*(X*T))*denT

theorem S_sq : S^2=1+4*T^2 := by
  unfold S
  linear_combination (norm := ring_nf) -4*T*denT

theorem theta_S : theta S=4*T^2 := by
  have hx : theta (X:PS)=X := by simp [theta]
  change theta (1+(2:PS)*(X*T))=_
  rw [theta_add,theta_mul,theta_mul,theta_T,hx,show theta (2:PS)=0 from theta_nat 2,
    show theta (1:PS)=0 from theta_nat 1,zero_mul,zero_add,zero_add]
  unfold S
  linear_combination (norm := ring_nf) -4*T*denT

theorem theta_power (a : ℕ) : theta (T^a) = (a:PS)*T^a*S := by
  cases a with
  | zero => simp [theta,derivative_one]
  | succ a =>
    unfold theta
    rw [derivative_pow,Nat.add_sub_cancel,pow_succ]
    have h : X * derivative ℚ T=T*S := theta_T
    linear_combination (norm := ring_nf) (↑(a+1):PS)*T^a*h

theorem theta_two_power (a : ℕ) :
    theta (theta (T^a)) = (a:PS)^2*T^a+(4*a*(a+1):PS)*T^(a+2) := by
  simp only [theta_power,theta_mul,theta_nat,theta_S,zero_mul,zero_add,pow_add]
  linear_combination (norm := ring_nf) (a:PS)^2*T^a*S_sq

theorem theta_odd (a : ℕ) :
    theta (T^a*S) = (a:PS)*T^a+(4*(a+1):PS)*T^(a+2) := by
  rw [theta_mul,theta_power,theta_S,pow_add]
  linear_combination (norm := ring_nf) (a:PS)*T^a*S_sq

theorem theta_two_odd (a : ℕ) :
    theta (theta (T^a*S)) = (a:PS)^2*T^a*S+(4*(a+1)*(a+2):PS)*T^(a+2)*S := by
  rw [theta_odd,theta_add,theta_mul,theta_mul]
  have hz : theta (4*((a:PS)+1))=0 := by
    rw [theta_mul,theta_add,theta_nat,show theta (1:PS)=0 from theta_nat 1,
      show theta (4:PS)=0 from theta_nat 4]
    ring
  rw [hz,theta_nat,theta_power,theta_power]
  push_cast
  ring

def basis (odd : Bool) (k : ℕ) : PS :=
  if odd then T^(2*k+1)*S else T^(2*k+2)

theorem basis_mul (e f : Bool) (k l : ℕ) :
    basis e k * basis f l =
      if e && f then basis false (k+l)+4*basis false (k+l+1)
      else basis (xor e f) (k+l+1) := by
  cases e <;> cases f <;> simp only [basis,Bool.false_and,Bool.true_and,Bool.false_eq_true,
    if_false,if_true,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true]
  all_goals simp only [pow_add,pow_mul]
  all_goals ring_nf
  rw [S_sq]
  ring

end
end X1Maps.Parity
namespace X1Maps.Parity
noncomputable section
open PowerSeries
def low (e : Bool) (k : ℕ) : ℕ := if e then (2*k+1)^2 else (2*k+2)^2
def up (k : ℕ) : ℕ := 4*(2*k+2)*(2*k+3)

theorem up_pos (k : ℕ) : 0<up k := by unfold up; positivity

theorem theta_basis (e : Bool) (k : ℕ) : theta (theta (basis e k)) =
    (low e k : PS)*basis e k + (up k : PS)*basis e (k+1) := by
  cases e with
  | false =>
    simp only [basis,low,Bool.false_eq_true,if_false,theta_two_power,up,Nat.cast_pow,Nat.cast_mul,
      Nat.cast_add,Nat.cast_ofNat]
    rw [show 2*(k+1)+2=(2*k+2)+2 by omega]
    push_cast
    ring
  | true =>
    simp only [basis,low,if_true,theta_two_odd,up,Nat.cast_pow,Nat.cast_mul,Nat.cast_add,
      Nat.cast_ofNat,Nat.cast_one]
    rw [show 2*(k+1)+1=(2*k+1)+2 by omega]
    push_cast
    ring

private theorem coeff_nat_mul (m n : ℕ) (F : PS) : coeff n ((m:PS)*F)=(m:ℚ)*coeff n F := by
  rw [← map_natCast (PowerSeries.C : ℚ →+* PS) m, coeff_C_mul]

theorem coeff_basis_step (e : Bool) (k n : ℕ) :
    (n:ℚ)^2 * coeff n (basis e k) =
    (low e k : ℚ)*coeff n (basis e k) + (up k : ℚ)*coeff n (basis e (k+1)) := by
  have h := congrArg (coeff n) (theta_basis e k)
  simp only [theta_coeff,map_add,coeff_nat_mul] at h
  rw [pow_two,mul_assoc]; exact h

private theorem S_coeff (n : ℕ) : coeff (n+1) S = if n%2=1 then 2 else 0 := by
  unfold S
  rw [two_mul,map_add,map_add,coeff_one,coeff_succ_X_mul,T,coeff_mk]
  simp only [Nat.add_one_ne_zero,if_false,zero_add]
  split_ifs <;> norm_num

def coefPoly (e : Bool) : ℕ → Polynomial ℚ
  | 0 => if e then 1 else Polynomial.C (1/2)
  | k+1 => Polynomial.C (up k : ℚ)⁻¹ *
      ((Polynomial.X-Polynomial.C (low e k : ℚ))*coefPoly e k)

theorem basis_coeff (e : Bool) (k n : ℕ) :
    coeff n (basis e k) =
      if n%2=e.toNat then (n:ℚ)*(coefPoly e k).eval ((n:ℚ)^2) else 0 := by
  induction k with
  | zero =>
    cases e with
    | true =>
      rw [show basis true 0 = theta T by simp [basis,theta_T],theta_coeff]
      simp only [T,coeff_mk,Bool.toNat_true,coefPoly,if_true,Polynomial.eval_one,mul_one]
      split_ifs <;> simp
    | false =>
      have h := congrArg (coeff n) theta_S
      rw [theta_coeff,show (4:PS)*T^2=(T^2+T^2)+(T^2+T^2) by ring,map_add,map_add] at h
      change coeff n (T^2) = _
      simp only [coefPoly,Bool.false_eq_true,if_false,Bool.toNat_false,Polynomial.eval_C]
      cases n with
      | zero => norm_num [T,PowerSeries.constantCoeff_mk]
      | succ n =>
        rw [S_coeff] at h
        by_cases he : n%2=1
        · rw [if_pos he] at h
          rw [if_pos (by omega : (n+1)%2=0)]
          linarith
        · rw [if_neg he] at h
          rw [if_neg (by omega : ¬(n+1)%2=0)]
          linarith
  | succ k ih =>
    have h := coeff_basis_step e k n
    have hu : (up k : ℚ) ≠ 0 := by exact_mod_cast (up_pos k).ne'
    rw [ih] at h
    by_cases he : n%2=e.toNat
    · rw [if_pos he] at h ⊢
      simp only [coefPoly,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_sub,Polynomial.eval_X]
      field_simp [hu]
      linear_combination -h
    · rw [if_neg he] at h ⊢
      simp only [mul_zero,zero_add] at h
      exact (mul_eq_zero.mp h.symm).resolve_left hu

theorem coefPoly_deg (e : Bool) (k : ℕ) :
    (coefPoly e k).natDegree=k ∧ 0<(coefPoly e k).leadingCoeff := by
  induction k with
  | zero => cases e <;> norm_num [coefPoly]
  | succ k ih =>
    have hn : coefPoly e k ≠ 0 := fun h => by simp [h] at ih
    have hu : 0<(up k : ℚ) := by exact_mod_cast up_pos k
    have hc : Polynomial.C ((up k : ℚ)⁻¹)≠0 := Polynomial.C_ne_zero.mpr (inv_ne_zero hu.ne')
    have hl := Polynomial.X_sub_C_ne_zero (low e k : ℚ)
    constructor
    · rw [coefPoly,Polynomial.natDegree_mul hc (mul_ne_zero hl hn),Polynomial.natDegree_C,
        zero_add,Polynomial.natDegree_mul hl hn,Polynomial.natDegree_X_sub_C,ih.1]
      omega
    · rw [coefPoly,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C,Polynomial.leadingCoeff_mul,
        Polynomial.leadingCoeff_X_sub_C,one_mul]
      exact mul_pos (inv_pos.mpr hu) ih.2

end
end X1Maps.Parity
namespace X1Maps.Parity
noncomputable section
open PowerSeries

inductive Band (e : Bool) : ℕ → PS → Prop
  | basis (k : ℕ) : Band e k (Parity.basis e k)
  | scale {k : ℕ} {F : PS} (c : ℚ) (hc : 0<c) (hf : Band e k F) :
      Band e k (PowerSeries.C c * F)
  | add {k l : ℕ} {F G : PS} (hf : Band e k F) (hg : Band e l G) : Band e (max k l) (F+G)

theorem band_basis_mul (e f : Bool) (k l : ℕ) :
    Band (xor e f) (k+l+1) (basis e k * basis f l) := by
  rw [basis_mul]
  cases e <;> cases f <;> simp only [Bool.false_and,Bool.true_and,Bool.false_eq_true,
    if_false,if_true,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true]
  all_goals try exact Band.basis _
  have h := Band.add (Band.basis (e := false) (k+l))
    (Band.scale 4 (by norm_num) (Band.basis (e := false) (k+l+1)))
  simpa only [max_eq_right (Nat.le_succ _),map_ofNat] using h

private theorem band_basis_right {e f : Bool} {k : ℕ} {F : PS} (h : Band e k F) (l : ℕ) :
    Band (xor e f) (k+l+1) (F*basis f l) := by
  induction h with
  | basis k => exact band_basis_mul e f k l
  | scale c hc h ih => rw [mul_assoc]; exact Band.scale c hc ih
  | @add k j F G hf hg ihf ihg =>
    rw [add_mul,show max k j+l+1=max (k+l+1) (j+l+1) by omega]
    exact Band.add ihf ihg

theorem Band.mul {e f : Bool} {k l : ℕ} {F G : PS} (hf : Band e k F) (hg : Band f l G) :
    Band (xor e f) (k+l+1) (F*G) := by
  induction hg with
  | basis l => exact band_basis_right hf l
  | scale c hc h ih =>
    rw [mul_left_comm]
    exact Band.scale c hc ih
  | @add i j G H hG hH ihG ihH =>
    rw [mul_add,show k+max i j+1=max (k+i+1) (k+j+1) by omega]
    exact Band.add ihG ihH

private theorem theta_scalar (c : ℚ) (F : PS) :
    theta (PowerSeries.C c*F)=PowerSeries.C c*theta F := by
  rw [theta_mul]
  simp [theta,derivative_C]

theorem Band.euler {e : Bool} {k : ℕ} {F : PS} (hf : Band e k F) :
    Band e (k+1) (theta (theta F)) := by
  induction hf with
  | basis k =>
    rw [theta_basis]
    have hl : 0<(low e k : ℚ) := by cases e <;> simp [low] <;> positivity
    have hu : 0<(up k : ℚ) := by exact_mod_cast up_pos k
    have h := Band.add (Band.scale (low e k) hl (Band.basis (e := e) k))
      (Band.scale (up k) hu (Band.basis (e := e) (k+1)))
    simpa only [max_eq_right (Nat.le_succ _),map_natCast] using h
  | scale c hc h ih => simp only [theta_scalar]; exact Band.scale c hc ih
  | @add i j F G hf hg ihf ihg =>
    rw [theta_add,theta_add,show max i j+1=max (i+1) (j+1) by omega]
    exact Band.add ihf ihg

def oddMon (e : Bool) (k : ℕ) : PS :=
  PowerSeries.mk (fun n => if n%2=e.toNat then (n:ℚ)^(2*k+1) else 0)

theorem oddMon_band (e : Bool) (k : ℕ) : Band e k (oddMon e k) := by
  induction k with
  | zero =>
    let c : ℚ := if e then 1 else 2
    have hc : 0<c := by cases e <;> norm_num [c]
    have he : oddMon e 0 = PowerSeries.C c * basis e 0 := by
      apply PowerSeries.ext
      intro n
      rw [oddMon,coeff_mk,coeff_C_mul,basis_coeff]
      by_cases h : n%2=e.toNat
      · rw [if_pos h,if_pos h]
        cases e <;> simp [c,coefPoly] <;> ring
      · rw [if_neg h,if_neg h,mul_zero]
    rw [he]; exact Band.scale _ hc (Band.basis _)
  | succ k ih =>
    have he : oddMon e (k+1) = theta (theta (oddMon e k)) := by
      apply PowerSeries.ext
      intro n
      simp only [theta_coeff,oddMon,coeff_mk]
      split_ifs
      · rw [show 2*(k+1)+1=(2*k+1)+2 by omega,pow_add]; ring
      · simp
    rw [he]
    exact ih.euler

private theorem add_degree_ordered (p q : Polynomial ℚ)
    (hp : 0<p.leadingCoeff) (hq : 0<q.leadingCoeff) (h : p.natDegree ≤ q.natDegree) :
    (p+q).natDegree=q.natDegree ∧ 0<(p+q).leadingCoeff := by
  have hge : 0≤p.coeff q.natDegree := by
    rcases eq_or_lt_of_le h with he|hlt
    · rw [← he,Polynomial.coeff_natDegree]; exact hp.le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
  have hc : 0<(p+q).coeff q.natDegree := by
    rw [Polynomial.coeff_add,Polynomial.coeff_natDegree]
    exact add_pos_of_nonneg_of_pos hge hq
  have he := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    (by simpa [max_eq_right h] using Polynomial.natDegree_add_le p q) hc.ne'
  exact ⟨he,by rwa [← Polynomial.coeff_natDegree,he]⟩

theorem Band.polynomial {e : Bool} {k : ℕ} {F : PS} (hf : Band e k F) :
    ∃ p : Polynomial ℚ, p.natDegree=k ∧ 0<p.leadingCoeff ∧
      ∀ n, coeff n F=if n%2=e.toNat then (n:ℚ)*p.eval ((n:ℚ)^2) else 0 := by
  induction hf with
  | basis k => exact ⟨coefPoly e k,(coefPoly_deg e k).1,(coefPoly_deg e k).2,basis_coeff e k⟩
  | scale c hc hf ih =>
    obtain ⟨p,hd,hp,he⟩ := ih
    refine ⟨Polynomial.C c*p,?_,?_,?_⟩
    · rwa [Polynomial.natDegree_C_mul hc.ne']
    · rw [Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C]
      exact mul_pos hc hp
    · intro n
      rw [coeff_C_mul,he,Polynomial.eval_mul,Polynomial.eval_C]
      split_ifs <;> ring
  | add hf hg ihf ihg =>
    obtain ⟨p,rfl,hp,he⟩ := ihf
    obtain ⟨q,rfl,hq,hf⟩ := ihg
    have hdeg : (p+q).natDegree=max p.natDegree q.natDegree ∧ 0<(p+q).leadingCoeff := by
      rcases le_total p.natDegree q.natDegree with h|h
      · simpa [max_eq_right h] using add_degree_ordered p q hp hq h
      · simpa [max_eq_left h,add_comm] using add_degree_ordered q p hq hp h
    refine ⟨p+q,hdeg.1,hdeg.2,?_⟩
    intro n
    rw [map_add,he,hf,Polynomial.eval_add]
    split_ifs <;> ring

end
end X1Maps.Parity
namespace X1Maps.Parity
noncomputable section
open PowerSeries Finset

def convPoly {e : Bool} {d : ℕ} {F : PS} (hf : Band e d F) : Polynomial ℚ :=
  Classical.choose hf.polynomial

theorem convPoly_spec {e : Bool} {d : ℕ} {F : PS} (hf : Band e d F) :
    (convPoly hf).natDegree=d ∧ 0<(convPoly hf).leadingCoeff ∧
      ∀ n, coeff n F=if n%2=e.toNat then (n:ℚ)*(convPoly hf).eval ((n:ℚ)^2) else 0 :=
  Classical.choose_spec hf.polynomial

def joinP (e : Bool) (d : ℕ) :=
  convPoly ((oddMon_band e d).mul (oddMon_band false 0))

def cutP (e f : Bool) (d k : ℕ) :=
  convPoly ((oddMon_band e d).mul ((oddMon_band f k).mul (oddMon_band false 0)))

theorem joinP_deg (e : Bool) (d : ℕ) :
    (joinP e d).natDegree=d+1 ∧ 0<(joinP e d).leadingCoeff :=
  ⟨(convPoly_spec _).1,(convPoly_spec _).2.1⟩

theorem cutP_deg (e f : Bool) (d k : ℕ) :
    (cutP e f d k).natDegree=d+k+2 ∧ 0<(cutP e f d k).leadingCoeff := by
  have h := convPoly_spec ((oddMon_band e d).mul ((oddMon_band f k).mul (oddMon_band false 0)))
  exact ⟨h.1.trans (by omega),h.2.1⟩

def oddSeq (e : Bool) (d n : ℕ) : ℚ :=
  if n%2=e.toNat then (n:ℚ)^(2*d+1) else 0

theorem sum_conv (F G : PS) (n : ℕ) :
    coeff n (F*G)=∑ p ∈ range (n+1),coeff p F * coeff (n-p) G := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem sum_join (e : Bool) (d n : ℕ) :
    (∑ p ∈ range (n+1),oddSeq e d p*oddSeq false 0 (n-p)) =
      if n%2=e.toNat then (n:ℚ)*(joinP e d).eval ((n:ℚ)^2) else 0 := by
  have h := (convPoly_spec ((oddMon_band e d).mul (oddMon_band false 0))).2.2 n
  rw [sum_conv] at h
  simpa only [oddMon,coeff_mk,Bool.xor_false,oddSeq,joinP] using h

theorem sum_cut (e f : Bool) (d k n : ℕ) :
    (∑ p ∈ range (n+1),oddSeq e d p * ∑ q ∈ range (n-p+1),oddSeq f k q*oddSeq false 0 (n-p-q)) =
      if n%2=(xor e f).toNat then (n:ℚ)*(cutP e f d k).eval ((n:ℚ)^2) else 0 := by
  have h := (convPoly_spec ((oddMon_band e d).mul ((oddMon_band f k).mul (oddMon_band false 0)))).2.2 n
  simp only [sum_conv,oddMon,coeff_mk,Bool.xor_false] at h
  simpa only [oddSeq,cutP,oddMon,coeff_mk,Bool.xor_false] using h

def evenBin (n m : ℕ) : ℚ := if m%2=0 then (2*n+1).choose m else 0

theorem evenBin_nonneg (n m : ℕ) : 0≤evenBin n m := by
  unfold evenBin
  split_ifs <;> positivity

theorem plusminus (n : ℕ) (a b : ℚ) :
    (a+b)^(2*n+1)+(a-b)^(2*n+1)=2*a*
      ∑ m ∈ range (2*n+2),evenBin n m*a^(2*(n-m/2))*b^(2*(m/2)) := by
  rw [add_comm a b,sub_eq_add_neg,add_comm a (-b),add_pow,add_pow,← sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl
  intro m hm
  have hl := mem_range.mp hm
  by_cases he : m%2=0
  · rw [(Nat.even_iff.mpr he).neg_pow,evenBin,if_pos he,
      show 2*n+1-m=2*(n-m/2)+1 by omega,show 2*(m/2)=m by omega,pow_succ]
    ring
  · rw [(Nat.odd_iff.mpr (by omega : m%2=1)).neg_pow,evenBin,if_neg he]
    ring

theorem poly_plusminus (p : Polynomial ℚ) (k : ℕ) (hd : p.natDegree≤k) (a b : ℚ) :
    (a+b)*p.eval ((a+b)^2)+(a-b)*p.eval ((a-b)^2) = 2*a*
      ∑ n ∈ range (k+1),p.coeff n * ∑ m ∈ range (2*n+2),evenBin n m*a^(2*(n-m/2))*b^(2*(m/2)) := by
  simp only [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd)]
  rw [Finset.mul_sum (range (k+1)),Finset.mul_sum (range (k+1)),← sum_add_distrib,Finset.mul_sum (range (k+1))]
  apply sum_congr rfl
  intro n _
  have h := congrArg (fun y : ℚ => p.coeff n*y) (plusminus n a b)
  rw [pow_succ,pow_succ (a-b),pow_mul,pow_mul (a-b)] at h
  linear_combination (norm := ring_nf) h

end
end X1Maps.Parity
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical

structure Recipe (I : Type) where
  tag : Type
  fin : Fintype tag
  amp : tag → ℚ
  exp : tag → I → ℕ

instance {I} (R : Recipe I) : Fintype R.tag := R.fin

def Recipe.rank {I} [Fintype I] (R : Recipe I) (t : R.tag) := ∑ i,R.exp t i

def Recipe.value {I} [Fintype I] (R : Recipe I) (b : I → ℕ) : ℚ :=
  ∑ t, R.amp t * ∏ i, (b i:ℚ)^(2*R.exp t i)

def Recipe.bounded {I} [Fintype I] (R : Recipe I) (D : ℕ) :=
  (∀ t,R.rank t≤D) ∧ ∀ t,R.rank t=D → 0≤R.amp t

def Recipe.full {I} [Fintype I] (R : Recipe I) (D : ℕ) := ∃ t,R.rank t=D ∧ 0<R.amp t

def oneMoment (m : ℕ) : Polynomial ℚ :=
  Polynomial.C ((2:ℚ)^(2*m))*(X+1)*momentPoly m

theorem oneMoment_deg (m : ℕ) :
    (oneMoment m).natDegree=m+2 ∧ 0<(oneMoment m).leadingCoeff := by
  obtain ⟨hd,hl⟩ := momentPoly_degree m
  have hp : momentPoly m≠0 := by intro h; simp [h] at hd
  have hs : (X+1 : Polynomial ℚ)≠0 := X_add_C_ne_zero 1
  have hc : (Polynomial.C ((2:ℚ)^(2*m)) : Polynomial ℚ) ≠ 0 := by simp
  constructor
  · rw [oneMoment,natDegree_mul (mul_ne_zero hc hs) hp,natDegree_mul hc hs,natDegree_C,
      show (X+1:Polynomial ℚ).natDegree=1 from natDegree_X_add_C 1,hd]
    omega
  · rw [oneMoment,leadingCoeff_mul,leadingCoeff_mul,leadingCoeff_C,show (X+1:Polynomial ℚ).leadingCoeff=1 from monic_X_add_C 1,hl]
    positivity

def prodMoment {I : Type} [Fintype I] (e : I → ℕ) : Polynomial ℚ := ∏ i,oneMoment (e i)

theorem prodMoment_deg {I : Type} [Fintype I] (e : I → ℕ) :
    (prodMoment e).natDegree=(∑ i,e i)+2*Fintype.card I ∧ 0<(prodMoment e).leadingCoeff := by
  constructor
  · rw [prodMoment,natDegree_prod _ _ (by
          intro i _
          intro h
          have := (oneMoment_deg (e i)).2
          simp [h] at this)]
    simp only [fun i => (oneMoment_deg (e i)).1,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,Nat.cast_id]
    ac_rfl
  · rw [prodMoment,leadingCoeff_prod]
    exact prod_pos (fun i _ => (oneMoment_deg (e i)).2)

def Recipe.diagonal {I} [Fintype I] (R : Recipe I) : Polynomial ℚ :=
  ∑ t,Polynomial.C (R.amp t)*prodMoment (R.exp t)

theorem Recipe.diagonal_deg {I} [Fintype I] (R : Recipe I) (D : ℕ) (hb : R.bounded D)
    (hf : R.full D) : R.diagonal.natDegree=D+2*Fintype.card I := by
  let N := D+2*Fintype.card I
  have hl (t : R.tag) : (prodMoment (R.exp t)).natDegree=R.rank t+2*Fintype.card I :=
    (prodMoment_deg _).1
  have hle (t : R.tag) : (prodMoment (R.exp t)).natDegree≤N := by
    rw [hl]; exact Nat.add_le_add_right (hb.1 t) _
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · apply natDegree_sum_le_of_forall_le
    intro t _
    exact (natDegree_C_mul_le _ _).trans (hle t)
  · apply ne_of_gt
    rw [Recipe.diagonal,finsetSum_coeff]
    simp only [coeff_C_mul]
    apply sum_pos'
    · intro t _
      rcases (hb.1 t).lt_or_eq with ht|ht
      · rw [coeff_eq_zero_of_natDegree_lt (by rw [hl]; omega),mul_zero]
      · rw [← ht,← hl,coeff_natDegree]
        exact mul_nonneg (hb.2 t ht) (prodMoment_deg _).2.le
    · obtain ⟨t,hr,hp⟩ := hf
      refine ⟨t,mem_univ _,?_⟩
      rw [← hr,← hl,coeff_natDegree]
      exact mul_pos hp (prodMoment_deg _).2

theorem even_as_fin (v : ℕ) : (X:Polynomial ℚ)^(2*v) =
    ∑ k : Fin (v+1), bin (2*v) k.val • Ch.E (2*(v-k.val)) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => bin (2*v) k • Ch.E (2*(v-k))) (v+1),sum_range_succ,Ch.even_power,add_comm]
  simp only [Nat.sub_self,mul_zero,Ch.E,if_pos rfl,if_true,Polynomial.smul_eq_C_mul,
    mul_one,bin,Polynomial.C_eq_natCast]
  congr 1
  apply sum_congr rfl
  intro k hk
  have : 2*(v-k)≠0 := by have := mem_range.mp hk; omega
  simp [this]

theorem moment_fin (v m : ℕ) :
    (∑ k : Fin (v+1),bin (2*v) k.val * ((2*(v-k.val):ℕ):ℚ)^(2*m+1)) =
      (catalan v:ℚ)*(oneMoment m).eval (v:ℚ) := by
  rw [Fin.sum_univ_eq_sum_range (fun k => bin (2*v) k * ((2*(v-k):ℕ):ℚ)^(2*m+1)) (v+1),sum_range_succ]
  simp only [Nat.sub_self,mul_zero,Nat.cast_zero,Nat.succ_ne_zero,ne_eq,not_false_eq_true,
    zero_pow,mul_zero,add_zero]
  trans (2:ℚ)^(2*m)*moment m v
  · rw [moment,Finset.mul_sum]
    apply sum_congr rfl
    intro k hk
    have hk' := (mem_range.mp hk).le
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hk',mul_pow,pow_succ (2:ℚ) (2*m)]
    unfold oddWeight
    ring
  · rw [moment_eq,central_catalan,oneMoment]
    simp only [eval_mul,eval_add,eval_X,eval_one,eval_C]
    ring

theorem transform_recipe {I : Type} [Fintype I]
    (F : MultilinearMap ℚ (fun _ : I => Polynomial ℚ) ℚ) (R : Recipe I)
    (hr : ∀ b : I → ℕ, F (fun i => Ch.E (2*b i))=
      (∏ i,((2*b i:ℕ):ℚ))*R.value (fun i => 2*b i)) (v : ℕ) :
    F (fun _ => X^(2*v))=(catalan v:ℚ)^(Fintype.card I)*R.diagonal.eval (v:ℚ) := by
  simp_rw [even_as_fin v]
  rw [F.map_sum]
  simp only [MultilinearMap.map_smul_univ,smul_eq_mul]
  simp_rw [hr,Recipe.value,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Recipe.diagonal,eval_finsetSum,eval_mul,eval_C,prodMoment,eval_prod,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  trans R.amp t * ∑ k : I → Fin (v+1), ∏ i,
    bin (2*v) (k i).val * ((2*(v-(k i).val):ℕ):ℚ)^(2*R.exp t i+1)
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [pow_succ,prod_mul_distrib]
    ring
  · rw [← Fintype.prod_sum (fun i (k : Fin (v+1)) => bin (2*v) k.val * ((2*(v-k.val):ℕ):ℚ)^(2*R.exp t i+1))]
    simp_rw [moment_fin]
    simp only [prod_mul_distrib,prod_const,card_univ]
    ring

end
end X1Maps
namespace X1Maps.Recipe
noncomputable section
open Finset
open scoped Classical

def mono {I : Type} (c : ℚ) (m : I → ℕ) : Recipe I :=
  ⟨Unit,inferInstance,fun _ => c,fun _ => m⟩

def empty (I : Type) : Recipe I := ⟨Empty,inferInstance,Empty.elim,Empty.elim⟩

theorem mono_value {I : Type} [Fintype I] (c : ℚ) (m b : I → ℕ) :
    (mono c m).value b=c*∏ i,(b i:ℚ)^(2*m i) := by
  unfold Recipe.value mono
  rw [Fintype.sum_unique]

theorem empty_value {I : Type} [Fintype I] (b : I → ℕ) : (empty I).value b=0 := by
  unfold Recipe.value empty
  simp

theorem empty_bounded {I : Type} [Fintype I] (D : ℕ) : (empty I).bounded D :=
  ⟨fun t => t.elim,fun t => t.elim⟩

def collect {I J : Type} [Fintype J] (R : J → Recipe I) : Recipe I :=
  ⟨Σ j,(R j).tag,inferInstance,fun t => (R t.1).amp t.2,fun t => (R t.1).exp t.2⟩

theorem collect_value {I J : Type} [Fintype I] [Fintype J] (R : J → Recipe I) (b : I → ℕ) :
    (collect R).value b=∑ j,(R j).value b := by
  unfold Recipe.value collect
  rw [Fintype.sum_sigma]

theorem collect_bounded {I J : Type} [Fintype I] [Fintype J] (R : J → Recipe I) (D : ℕ)
    (h : ∀ j,(R j).bounded D) : (collect R).bounded D :=
  ⟨fun t => (h t.1).1 t.2,fun t => (h t.1).2 t.2⟩

theorem collect_full {I J : Type} [Fintype I] [Fintype J] (R : J → Recipe I) {D : ℕ} (j : J)
    (h : (R j).full D) : (collect R).full D := by
  obtain ⟨t,ht,hp⟩ := h
  exact ⟨⟨j,t⟩,ht,hp⟩

def scale {I} (c : ℚ) (R : Recipe I) : Recipe I :=
  ⟨R.tag,R.fin,fun t => c*R.amp t,R.exp⟩

theorem scale_value {I} [Fintype I] (c : ℚ) (R : Recipe I) (b : I → ℕ) :
    (scale c R).value b=c*R.value b := by
  unfold Recipe.value scale
  rw [Finset.mul_sum]
  simp only [mul_assoc]

theorem scale_bounded {I} [Fintype I] {c : ℚ} (h : 0≤c) {R : Recipe I} {D : ℕ}
    (hr : R.bounded D) : (scale c R).bounded D :=
  ⟨hr.1,fun t ht => mul_nonneg h (hr.2 t ht)⟩

theorem scale_full {I} [Fintype I] {c : ℚ} (h : 0<c) {R : Recipe I} {D : ℕ}
    (hr : R.full D) : (scale c R).full D := by
  obtain ⟨t,ht,hp⟩ := hr
  exact ⟨t,ht,mul_pos h hp⟩

theorem bounded_weaken {I} [Fintype I] {R : Recipe I} {D E : ℕ} (h : R.bounded D)
    (he : D≤E) : R.bounded E := by
  refine ⟨fun t => (h.1 t).trans he,fun t ht => h.2 t ?_⟩
  have := h.1 t
  omega

def reindex {I J : Type} (e : I ≃ J) (R : Recipe I) : Recipe J :=
  ⟨R.tag,R.fin,R.amp,fun t j => R.exp t (e.symm j)⟩

theorem reindex_rank {I J} [Fintype I] [Fintype J] (e : I ≃ J) (R : Recipe I) (t : R.tag) :
    (reindex e R).rank t=R.rank t := e.symm.sum_comp (R.exp t)

theorem reindex_value {I J} [Fintype I] [Fintype J] (e : I ≃ J) (R : Recipe I) (b : J → ℕ) :
    (reindex e R).value b=R.value (b ∘ e) := by
  unfold Recipe.value reindex
  apply sum_congr rfl
  intro t _
  rw [← e.prod_comp]
  simp

theorem reindex_bounded {I J} [Fintype I] [Fintype J] (e : I ≃ J) {R : Recipe I} {D : ℕ}
    (h : R.bounded D) : (reindex e R).bounded D := by
  refine ⟨fun t => (reindex_rank e R t).trans_le (h.1 t),fun t ht => h.2 t ?_⟩
  exact (reindex_rank e R t).symm.trans ht

theorem reindex_full {I J} [Fintype I] [Fintype J] (e : I ≃ J) {R : Recipe I} {D : ℕ}
    (h : R.full D) : (reindex e R).full D := by
  obtain ⟨t,ht,hp⟩ := h
  exact ⟨t,(reindex_rank e R t).trans ht,hp⟩

def joinOut {I : Type} (e : Bool) (R : Recipe (Option I)) : Recipe (Marks I) where
  tag := Σ t : R.tag, Σ n : Fin (R.exp t none+2), Fin (2*n.val+2)
  fin := inferInstance
  amp z := R.amp z.1 * (Parity.joinP e (R.exp z.1 none)).coeff z.2.1.val *
    Parity.evenBin z.2.1.val z.2.2.val
  exp z := prepend (z.2.1.val-z.2.2.val/2) (prepend (z.2.2.val/2) (fun i => R.exp z.1 (some i)))

theorem join_rank {I : Type} [Fintype I] (e : Bool) (R : Recipe (Option I)) (t : (joinOut e R).tag) :
    (joinOut e R).rank t=t.2.1.val+∑ i,R.exp t.1 (some i) := by
  simp only [Recipe.rank,joinOut,Fintype.sum_option,prepend]
  have := t.2.2.isLt
  omega

theorem join_bounded {I : Type} [Fintype I] (e : Bool) {R : Recipe (Option I)} {D : ℕ}
    (h : R.bounded D) : (joinOut e R).bounded (D+1) := by
  have hr (t : R.tag) : R.rank t=R.exp t none+∑ i,R.exp t (some i) := Fintype.sum_option _
  refine ⟨fun t => ?_,fun t ht => ?_⟩
  · rw [join_rank]
    have h1 := h.1 t.1
    rw [hr] at h1
    have h2 := t.2.1.isLt
    omega
  · rw [join_rank] at ht
    have h1 := h.1 t.1
    rw [hr] at h1
    have h2 := t.2.1.isLt
    have hk : t.2.1.val=R.exp t.1 none+1 := by omega
    have hR := h.2 t.1 (by rw [hr]; omega)
    apply mul_nonneg _ (Parity.evenBin_nonneg ..)
    apply mul_nonneg hR
    rw [hk,← (Parity.joinP_deg e (R.exp t.1 none)).1,Polynomial.coeff_natDegree]
    exact (Parity.joinP_deg ..).2.le

theorem join_full {I : Type} [Fintype I] (e : Bool) {R : Recipe (Option I)} {D : ℕ}
    (h : R.full D) : (joinOut e R).full (D+1) := by
  obtain ⟨t,ht,hp⟩ := h
  let n : Fin (R.exp t none+2) := ⟨R.exp t none+1,by omega⟩
  let z : (joinOut e R).tag := ⟨t,n,0⟩
  refine ⟨z,?_,?_⟩
  · rw [join_rank]
    change R.exp t none+1+(∑ i,R.exp t (some i))=D+1
    rw [Recipe.rank,Fintype.sum_option] at ht
    omega
  · change 0<R.amp t * (Parity.joinP e (R.exp t none)).coeff (R.exp t none+1) * Parity.evenBin _ 0
    rw [← (Parity.joinP_deg e (R.exp t none)).1,Polynomial.coeff_natDegree]
    simpa [Parity.evenBin] using mul_pos hp (Parity.joinP_deg e _).2

def cutOut {I : Type} (e f : Bool) (R : Recipe (Marks I)) : Recipe (Option I) where
  tag := Σ t : R.tag,Fin (R.exp t none+R.exp t (some none)+3)
  fin := inferInstance
  amp z := R.amp z.1 * (Parity.cutP e f (R.exp z.1 none) (R.exp z.1 (some none))).coeff z.2.val
  exp z := prepend z.2.val (fun i => R.exp z.1 (some (some i)))

theorem cut_rank {I} [Fintype I] (e f : Bool) (R : Recipe (Marks I)) (t : (cutOut e f R).tag) :
    (cutOut e f R).rank t=t.2.val+∑ i,R.exp t.1 (some (some i)) := Fintype.sum_option _

theorem cut_bounded {I} [Fintype I] (e f : Bool) {R : Recipe (Marks I)} {D : ℕ}
    (h : R.bounded D) : (cutOut e f R).bounded (D+2) := by
  have hr (t : R.tag) : R.rank t=R.exp t none+(R.exp t (some none)+∑ i,R.exp t (some (some i))) := by
    simp only [Recipe.rank,Fintype.sum_option]
  refine ⟨fun t => ?_,fun t ht => ?_⟩
  · rw [cut_rank]
    have h1 := h.1 t.1
    rw [hr] at h1
    have h2 := t.2.isLt
    omega
  · rw [cut_rank] at ht
    have h1 := h.1 t.1
    rw [hr] at h1
    have h2 := t.2.isLt
    have hk : t.2.val=R.exp t.1 none+R.exp t.1 (some none)+2 := by omega
    apply mul_nonneg (h.2 t.1 (by rw [hr]; omega))
    rw [hk,← (Parity.cutP_deg e f _ _).1,Polynomial.coeff_natDegree]
    exact (Parity.cutP_deg ..).2.le

theorem cut_full {I} [Fintype I] (e f : Bool) {R : Recipe (Marks I)} {D : ℕ}
    (h : R.full D) : (cutOut e f R).full (D+2) := by
  obtain ⟨t,ht,hp⟩ := h
  let n := R.exp t none+R.exp t (some none)
  let z : (cutOut e f R).tag := ⟨t,⟨n+2,by omega⟩⟩
  refine ⟨z,?_,?_⟩
  · rw [cut_rank]
    change n+2+(∑ i,R.exp t (some (some i)))=D+2
    dsimp [n]
    simp only [Recipe.rank,Fintype.sum_option] at ht
    omega
  · change 0<R.amp t * (Parity.cutP e f _ _).coeff (n+2)
    rw [show n+2=(Parity.cutP e f (R.exp t none) (R.exp t (some none))).natDegree from (Parity.cutP_deg ..).1.symm,
      Polynomial.coeff_natDegree]
    exact mul_pos hp (Parity.cutP_deg ..).2

end
end X1Maps.Recipe
namespace X1Maps.Recipe
noncomputable section
open Finset Polynomial
open scoped Classical

def tailVal {I : Type} [Fintype I] (m b : I → ℕ) : ℚ := ∏ i,(b i:ℚ)^(2*m i)

theorem cut_value {I : Type} [Fintype I] (e f : Bool) (R : Recipe (Marks I)) (a : ℕ) (b : I → ℕ) :
    (cutOut e f R).value (prepend a b) =
      ∑ t, R.amp t * tailVal (fun i => R.exp t (some (some i))) b *
        (Parity.cutP e f (R.exp t none) (R.exp t (some none))).eval ((a:ℚ)^2) := by
  unfold Recipe.value cutOut
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro t _
  let p := Parity.cutP e f (R.exp t none) (R.exp t (some none))
  let d := R.exp t none+R.exp t (some none)+2
  have hd : p.natDegree=d := (Parity.cutP_deg ..).1
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hd.le),Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun k => R.amp t * tailVal (fun i => R.exp t (some (some i))) b *
      (p.coeff k*(((a:ℚ)^2)^k))) (d+1)]
  apply sum_congr (by ext i; simp)
  intro i _
  simp only [Fintype.prod_option,prepend,tailVal,← pow_mul]
  dsimp only [p,d]
  ring

theorem join_value {I : Type} [Fintype I] (e : Bool) (R : Recipe (Option I)) (a b : ℕ) (x : I → ℕ) :
    2*(a:ℚ)*(joinOut e R).value (prepend a (prepend b x)) =
      ∑ t, R.amp t * tailVal (fun i => R.exp t (some i)) x *
        (((a:ℚ)+b)*(Parity.joinP e (R.exp t none)).eval (((a:ℚ)+b)^2) +
          ((a:ℚ)-b)*(Parity.joinP e (R.exp t none)).eval (((a:ℚ)-b)^2)) := by
  unfold Recipe.value joinOut
  rw [Fintype.sum_sigma,Finset.mul_sum]
  apply sum_congr rfl
  intro t _
  let d := R.exp t none+1
  let p := Parity.joinP e (R.exp t none)
  have hd : p.natDegree=d := (Parity.joinP_deg ..).1
  rw [Parity.poly_plusminus p d hd.le]
  rw [Fintype.sum_sigma]
  rw [mul_left_comm (R.amp t * tailVal _ _) (2*(a:ℚ))]
  apply congrArg (fun y : ℚ => 2*(a:ℚ)*y)
  rw [Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun n => R.amp t * tailVal (fun i => R.exp t (some i)) x *
    (p.coeff n * ∑ m ∈ range (2*n+2),Parity.evenBin n m*(a:ℚ)^(2*(n-m/2))*(b:ℚ)^(2*(m/2)))) (d+1)]
  apply sum_congr (by ext i; simp)
  intro n _
  rw [← mul_assoc (R.amp t * tailVal _ _) (p.coeff n.val),Finset.mul_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun m => R.amp t * tailVal (fun i => R.exp t (some i)) x *
    p.coeff n.val * (Parity.evenBin n.val m*(a:ℚ)^(2*(n.val-m/2))*(b:ℚ)^(2*(m/2)))) (2*n.val+2)]
  apply sum_congr rfl
  intro m _
  simp only [Fintype.prod_option,prepend,tailVal]
  dsimp only [p]
  ring

def productCut {I : Type} (P : I → Prop) (A : Recipe (Option (Subtype P))) (B : Recipe (Option {i // ¬P i})) :
    Recipe (Marks I) where
  tag := A.tag × B.tag
  fin := inferInstance
  amp z := A.amp z.1 * B.amp z.2
  exp z := prepend (A.exp z.1 none) (prepend (B.exp z.2 none)
    (fun i => if h : P i then A.exp z.1 (some ⟨i,h⟩) else B.exp z.2 (some ⟨i,h⟩)))

theorem product_rank {I : Type} [Fintype I] (P : I → Prop)
    (A : Recipe (Option (Subtype P))) (B : Recipe (Option {i // ¬P i})) (z : (productCut P A B).tag) :
    (productCut P A B).rank z=A.rank z.1+B.rank z.2 := by
  simp only [Recipe.rank,productCut,Fintype.sum_option,prepend]
  let f := fun i => if h : P i then A.exp z.1 (some ⟨i,h⟩) else B.exp z.2 (some ⟨i,h⟩)
  have hh := Fintype.sum_subtype_add_sum_subtype P f
  have hL (i : Subtype P) : f i.val=A.exp z.1 (some i) := dif_pos i.property
  have hR (i : {j // ¬P j}) : f i.val=B.exp z.2 (some i) := dif_neg i.property
  simp only [hL,hR] at hh
  dsimp only [f] at hh
  rw [← hh]
  ac_rfl

theorem product_bounded {I : Type} [Fintype I] (P : I → Prop)
    {A : Recipe (Option (Subtype P))} {B : Recipe (Option {i // ¬P i})}
    {D E : ℕ} (ha : A.bounded D) (hb : B.bounded E) : (productCut P A B).bounded (D+E) := by
  refine ⟨fun z => ?_,fun z h => ?_⟩
  · rw [product_rank]; exact Nat.add_le_add (ha.1 _) (hb.1 _)
  · rw [product_rank] at h
    have h1 := ha.1 z.1
    have h2 := hb.1 z.2
    exact mul_nonneg (ha.2 _ (by omega)) (hb.2 _ (by omega))

theorem product_full {I : Type} [Fintype I] (P : I → Prop)
    {A : Recipe (Option (Subtype P))} {B : Recipe (Option {i // ¬P i})}
    {D E : ℕ} (ha : A.full D) (hb : B.full E) : (productCut P A B).full (D+E) := by
  obtain ⟨t,ht,hp⟩ := ha
  obtain ⟨u,hu,hq⟩ := hb
  exact ⟨(t,u),(product_rank P A B (t,u)).trans (congrArg₂ (·+·) ht hu),mul_pos hp hq⟩

theorem product_value {I : Type} [Fintype I] (P : I → Prop)
    (A : Recipe (Option (Subtype P))) (B : Recipe (Option {i // ¬P i})) (s t : ℕ) (b : I → ℕ) :
    (productCut P A B).value (prepend s (prepend t b)) =
      A.value (prepend s (fun i => b i.val))*B.value (prepend t (fun i => b i.val)) := by
  unfold Recipe.value productCut
  rw [Fintype.sum_prod_type,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Fintype.prod_option,prepend]
  let f := fun k => (b k:ℚ)^(2*(if h : P k then A.exp i (some ⟨k,h⟩) else B.exp j (some ⟨k,h⟩)))
  have h := Fintype.prod_subtype_mul_prod_subtype P f
  have hL (k : Subtype P) : f k.val=(b k.val:ℚ)^(2*A.exp i (some k)) := by simp [f,k.property]
  have hR (k : {k // ¬P k}) : f k.val=(b k.val:ℚ)^(2*B.exp j (some k)) := by simp [f,k.property]
  simp only [hL,hR] at h
  dsimp only [f] at h
  rw [← h]
  ring

end
end X1Maps.Recipe
namespace X1Maps.Recipe
noncomputable section
open Finset Parity
open scoped Classical

theorem oddSeq_shift (e : Bool) (d n : ℕ) : oddSeq e 0 n*(n:ℚ)^(2*d)=oddSeq e d n := by
  unfold oddSeq
  split_ifs <;> simp [pow_succ,mul_comm]

def jFold {I : Type} [Fintype I] (e : Bool) (R : Recipe (Option I)) (n : ℕ) (x : I → ℕ) : ℚ :=
  ∑ s ∈ range (n+1),oddSeq e 0 s * oddSeq false 0 (n-s) * R.value (prepend s x)

theorem jFold_eval {I : Type} [Fintype I] (e : Bool) (R : Recipe (Option I))
    (n : ℕ) (x : I → ℕ) (hn : n%2=e.toNat) :
    jFold e R n x=(n:ℚ)*∑ t,R.amp t*tailVal (fun i => R.exp t (some i)) x *
      (joinP e (R.exp t none)).eval ((n:ℚ)^2) := by
  unfold jFold Recipe.value
  simp only [Fintype.prod_option,prepend,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro t _
  let c := R.amp t*tailVal (fun i => R.exp t (some i)) x
  trans c*(∑ s ∈ range (n+1),oddSeq e (R.exp t none) s*oddSeq false 0 (n-s))
  · rw [Finset.mul_sum]
    apply sum_congr rfl
    intro s _
    rw [← oddSeq_shift e (R.exp t none) s]
    dsimp only [c,tailVal]
    ring
  · rw [sum_join,if_pos hn]
    dsimp only [c]
    ring

theorem jFold_pair {I : Type} [Fintype I] (e : Bool) (R : Recipe (Option I)) (a b : ℕ)
    (x : I → ℕ) (h : (a+b)%2=e.toNat) :
    jFold e R (a+b) x + (if b≤a then jFold e R (a-b) x else -jFold e R (b-a) x) =
      2*(a:ℚ)*(joinOut e R).value (prepend a (prepend b x)) := by
  rw [join_value,jFold_eval e R _ x h]
  by_cases hl : b≤a
  · rw [if_pos hl,jFold_eval e R _ x (by omega)]
    simp only [Nat.cast_add,Nat.cast_sub hl,Finset.mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    ring
  · have hk : a≤b := by omega
    rw [if_neg hl,jFold_eval e R _ x (by omega)]
    simp only [Nat.cast_add,Nat.cast_sub hk,Finset.mul_sum,← Finset.sum_neg_distrib,← sum_add_distrib]
    apply sum_congr rfl
    intro t _
    rw [show ((b:ℚ)-a)^2=((a:ℚ)-b)^2 by ring]
    ring

def cFold {I : Type} [Fintype I] (e f : Bool) (R : Recipe (Marks I)) (n : ℕ) (x : I → ℕ) : ℚ :=
  ∑ s ∈ range (n+1),oddSeq e 0 s * ∑ t ∈ range (n-s+1),oddSeq f 0 t *
    oddSeq false 0 (n-s-t) * R.value (prepend s (prepend t x))

theorem cFold_eval {I : Type} [Fintype I] (e f : Bool) (R : Recipe (Marks I)) (n : ℕ) (x : I → ℕ) :
    cFold e f R n x = if n%2=(xor e f).toNat then (n:ℚ)*(cutOut e f R).value (prepend n x) else 0 := by
  unfold cFold
  trans ∑ z,R.amp z*tailVal (fun i => R.exp z (some (some i))) x *
    (∑ s ∈ range (n+1),oddSeq e (R.exp z none) s * ∑ t ∈ range (n-s+1),
      oddSeq f (R.exp z (some none)) t * oddSeq false 0 (n-s-t))
  · simp only [Recipe.value,Fintype.prod_option,prepend,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro t _
    apply sum_congr rfl
    intro z _
    rw [← oddSeq_shift e (R.exp t none) s,← oddSeq_shift f (R.exp t (some none)) z]
    unfold tailVal
    ring
  · simp_rw [sum_cut]
    split_ifs with hn
    · rw [cut_value,Finset.mul_sum]
      apply sum_congr rfl
      intro z _
      ring
    · simp

end
end X1Maps.Recipe
namespace X1Maps
noncomputable section
open Finset
open scoped Classical
open Ch Parity

def oddity (n : ℕ) : Bool := decide (n%2=1)

theorem oddity_val (n : ℕ) : (oddity n).toNat=n%2 := by
  unfold oddity
  by_cases h : n%2=1
  · simp [h]
  · simp [h,show n%2=0 by omega]

theorem parity_unique {e f : Bool} (h : e.toNat=f.toNat) : e=f := by cases e <;> cases f <;> simp_all

theorem oddSeq_zero_degree (e : Bool) (n : ℕ) :
    oddSeq e 0 n=if n%2=e.toNat then (n:ℚ) else 0 := by simp [oddSeq]

theorem even_residual (n s : ℕ) : oddSeq false 0 (n-s) =
    if s%2=n%2 then ((n-s:ℕ):ℚ) else 0 := by
  rw [oddSeq_zero_degree]
  by_cases h : s≤n
  · simp only [Bool.toNat_false,show (n-s)%2=0 ↔ s%2=n%2 by omega]
  · simp [Nat.sub_eq_zero_of_le (by omega : n≤ s)]

theorem sk_twice (a s t : ℕ) : 2*sk a s t=oddSeq false 0 (a-s-t) := by
  rw [oddSeq_zero_degree]
  unfold sk
  by_cases h : s+t≤a
  · have he : (a-s-t)%2=0 ↔ (s+t)%2=a%2 := by omega
    simp only [Bool.toNat_false,he]
    split_ifs with hh
    · exact_mod_cast (show 2*((a-s-t)/2)=a-s-t by omega)
    · ring
  · simp [show a-s-t=0 by omega]

theorem jk_twice (a b s : ℕ) :
    2*joinWeight a b s = oddSeq false 0 (a+b-s) +
      (if b≤a then oddSeq false 0 (a-b-s) else -oddSeq false 0 (b-a-s)) := by
  simp only [even_residual,joinWeight,jk,sk]
  by_cases he : s%2=(a+b)%2
  · have hp : (b+s)%2=a%2 := by omega
    have hf : 2*((a-b-s)/2)=a-b-s := by omega
    by_cases hb : b≤a
    · simp only [if_pos he,if_pos hb,if_pos hp,if_pos (by omega : s%2=(a-b)%2)]
      exact_mod_cast (show (2:ℤ)*((min (min a b) ((a+b-s)/2):ℕ)+2*((a-b-s)/2:ℕ)) =
        ((a+b-s:ℕ):ℤ)+((a-b-s:ℕ):ℤ) by omega)
    · simp only [if_pos he,if_neg hb,if_pos hp,if_pos (by omega : s%2=(b-a)%2)]
      have hN : 2*(min (min a b) ((a+b-s)/2)+2*((a-b-s)/2))+(b-a-s)=a+b-s := by omega
      have hQ : 2*((min (min a b) ((a+b-s)/2):ℕ):ℚ)+4*(((a-b-s)/2:ℕ):ℚ)+((b-a-s:ℕ):ℚ)=
          ((a+b-s:ℕ):ℚ) := by
        have hh := congrArg (fun v : ℕ => (v:ℚ)) hN
        simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hh
        linarith
      linarith
  · by_cases hb : b≤a
    · simp [he,hb,show (b+s)%2≠a%2 by omega,show s%2≠(a-b)%2 by omega]
    · simp [he,hb,show (b+s)%2≠a%2 by omega,show s%2≠(b-a)%2 by omega]

def mass {I : Type} [Fintype I] (b : I → ℕ) : ℚ := ∏ i,(b i:ℚ)

theorem mass_prepend {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) :
    mass (prepend a b)=(a:ℚ)*mass b := Fintype.prod_option _

private theorem pad_fold (m n : ℕ) (h : m≤n) (F : ℕ → ℚ) :
    (∑ s ∈ range (n+1),oddSeq false 0 (m-s)*F s)=
      ∑ s ∈ range (m+1),oddSeq false 0 (m-s)*F s := by
  symm
  apply sum_subset (range_mono (by omega))
  intro s _ hs
  have he : m≤ s := by simp at hs; omega
  simp [Nat.sub_eq_zero_of_le he,oddSeq]

private theorem my_fold {I : Type} [Fintype I] (e : Bool) (R : Recipe (Option I))
    (F : ℕ → ℚ) (x : I → ℕ) (hF : ∀ s,s%2=e.toNat → F s=(s:ℚ)*mass x*R.value (prepend s x))
    (n : ℕ) (hn : n%2=e.toNat) :
    (∑ s ∈ range (n+1),oddSeq false 0 (n-s)*F s)=mass x*Recipe.jFold e R n x := by
  rw [Recipe.jFold,Finset.mul_sum]
  apply sum_congr rfl
  intro s hs
  by_cases h : s%2=e.toNat
  · rw [hF s h,oddSeq_zero_degree e s,if_pos h]
    ring
  · have hh : s%2≠n%2 := by omega
    rw [even_residual,if_neg hh]
    simp

theorem qJoin_profile {I : Type} [Fintype I] (a b : ℕ) (e : Bool) (he : (a+b)%2=e.toNat)
    (x : I → ℕ) (F : ℕ → ℚ) (R : Recipe (Option I))
    (hf : ∀ s,s%2=e.toNat → F s=(s:ℚ)*mass x*R.value (prepend s x)) :
    qJoin a b F = (a:ℚ)*mass x*(Recipe.joinOut e R).value (prepend a (prepend b x)) := by
  have h := Recipe.jFold_pair e R a b x he
  apply mul_left_cancel₀ (by norm_num : (2:ℚ)≠0)
  rw [qJoin,Finset.mul_sum]
  simp_rw [← mul_assoc (2:ℚ),jk_twice,add_mul,Finset.sum_add_distrib]
  rw [my_fold e R F x hf _ he]
  by_cases hl : b≤a
  · simp only [if_pos hl] at h ⊢
    rw [pad_fold (a-b) (a+b) (by omega),my_fold e R F x hf _ (by omega)]
    linear_combination (norm := ring_nf) mass x*h
  · simp only [if_neg hl,neg_mul,Finset.sum_neg_distrib] at h ⊢
    rw [pad_fold (b-a) (a+b) (by omega),my_fold e R F x hf _ (by omega)]
    linear_combination (norm := ring_nf) mass x*h

theorem qCut_twice (a : ℕ) (F : ℕ → ℕ → ℚ) :
    2*qCut a F=∑ s ∈ range (a+1),∑ t ∈ range (a-s+1),oddSeq false 0 (a-s-t)*F s t := by
  unfold qCut
  simp only [Finset.mul_sum,← mul_assoc (2:ℚ),sk_twice]
  apply sum_congr rfl
  intro s _
  exact pad_fold _ _ (by omega) (F s)

def cutPack {I : Type} (v : Bool) (R : Bool → Bool → Recipe (Marks I)) : Recipe (Option I) :=
  Recipe.collect (fun w : Bool × Bool => if xor w.1 w.2=v then
    Recipe.scale (1/2) (Recipe.cutOut w.1 w.2 (R w.1 w.2)) else Recipe.empty _)

theorem cutPack_bounded {I : Type} [Fintype I] (e : Bool) (R : Bool → Bool → Recipe (Marks I))
    (D : ℕ) (h : ∀ v w,(R v w).bounded D) : (cutPack e R).bounded (D+2) := by
  apply Recipe.collect_bounded
  intro z
  split_ifs
  · exact Recipe.scale_bounded (by norm_num) (Recipe.cut_bounded _ _ (h _ _))
  · exact Recipe.empty_bounded _

theorem cutPack_full {I : Type} [Fintype I] (R : Bool → Bool → Recipe (Marks I))
    (D : ℕ) (h : (R false false).full D) : (cutPack false R).full (D+2) := by
  apply Recipe.collect_full _ (false,false)
  change (Recipe.scale (1/2) (Recipe.cutOut false false (R false false))).full (D+2)
  exact Recipe.scale_full (by norm_num) (Recipe.cut_full _ _ h)

private theorem fold_pair_point {I : Type} [Fintype I] (x : I → ℕ) (F : ℕ → ℕ → ℚ)
    (R : Bool → Bool → Recipe (Marks I))
    (hf : ∀ e f s t,s%2=e.toNat → t%2=f.toNat →
      F s t=(s:ℚ)*(t:ℚ)*mass x*(R e f).value (prepend s (prepend t x))) (a s t : ℕ) :
    oddSeq false 0 (a-s-t)*F s t = mass x*∑ z : Bool × Bool,
      oddSeq z.1 0 s * (oddSeq z.2 0 t*oddSeq false 0 (a-s-t)*
        (R z.1 z.2).value (prepend s (prepend t x))) := by
  rw [Finset.sum_eq_single (oddity s,oddity t)]
  · rw [hf _ _ _ _ (oddity_val _).symm (oddity_val _).symm]
    simp [oddSeq_zero_degree,oddity_val]
    ring
  · rintro ⟨e,f⟩ _ hh
    by_cases he : s%2=e.toNat
    · have ht : t%2≠f.toNat := by
        intro hf
        exact hh (Prod.ext (parity_unique (he.symm.trans (oddity_val s).symm))
          (parity_unique (hf.symm.trans (oddity_val t).symm)))
      simp [oddSeq_zero_degree,ht]
    · simp [oddSeq_zero_degree,he]
  · simp

theorem qCut_profile {I : Type} [Fintype I] (a : ℕ) (v : Bool) (ha : a%2=v.toNat) (x : I → ℕ)
    (F : ℕ → ℕ → ℚ) (R : Bool → Bool → Recipe (Marks I))
    (hf : ∀ e f s t,s%2=e.toNat → t%2=f.toNat →
      F s t=(s:ℚ)*(t:ℚ)*mass x*(R e f).value (prepend s (prepend t x))) :
    qCut a F=(a:ℚ)*mass x*(cutPack v R).value (prepend a x) := by
  apply mul_left_cancel₀ (by norm_num : (2:ℚ)≠0)
  rw [qCut_twice]
  trans mass x*∑ z : Bool × Bool,Recipe.cFold z.1 z.2 (R z.1 z.2) a x
  · simp_rw [fold_pair_point x F R hf]
    simp only [Recipe.cFold,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
  · rw [cutPack,Recipe.collect_value]
    simp only [Finset.mul_sum,Recipe.cFold_eval]
    apply sum_congr rfl
    intro z _
    by_cases h : xor z.1 z.2=v
    · simp [h,ha,Recipe.scale_value]
      ring
    · have hh : a%2≠(xor z.1 z.2).toNat := fun he => h (parity_unique (he.symm.trans ha))
      simp [h,hh,Recipe.empty_value]

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

abbrev RootFn (I : Type) := ℕ → (I → ℕ) → ℚ

def evenClass {I : Type} (e : Bool) (v : I → Bool) := e=false ∧ ∀ i,v i=false

structure Chart (I : Type) [Fintype I] (D : ℕ) (e : Bool) (v : I → Bool) (F : RootFn I) (T : Prop) where
  recipe : Recipe (Option I)
  bound : recipe.bounded D
  top : T → recipe.full D
  spec : ∀ a b,a%2=e.toNat → (∀ i,b i%2=(v i).toNat) →
    F a b=(a:ℚ)*mass b*recipe.value (prepend a b)

def chartZero {I : Type} [Fintype I] {D : ℕ} {e : Bool} {v : I → Bool} {F : RootFn I} {T : Prop}
    (hz : ∀ a b,F a b=0) (hn : ¬T) : Chart I D e v F T where
  recipe := Recipe.empty _
  bound := Recipe.empty_bounded D
  top h := (hn h).elim
  spec a b _ _ := by rw [hz,Recipe.empty_value,mul_zero]

def chartSum {I J : Type} [Fintype I] [Fintype J] {D : ℕ} {e : Bool} {v : I → Bool}
    {F : J → RootFn I} {T : J → Prop} (A : ∀ j,Chart I D e v (F j) (T j)) :
    Chart I D e v (fun a b => ∑ j,F j a b) (∃ j,T j) where
  recipe := Recipe.collect (fun j => (A j).recipe)
  bound := Recipe.collect_bounded _ D (fun j => (A j).bound)
  top := fun ⟨j,h⟩ => Recipe.collect_full _ j ((A j).top h)
  spec a b ha hb := by
    rw [Recipe.collect_value,Finset.mul_sum]
    exact sum_congr rfl fun j _ => (A j).spec a b ha hb

def recipeAdd {I : Type} (p q : Recipe I) : Recipe I :=
  ⟨p.tag ⊕ q.tag,inferInstance,Sum.elim p.amp q.amp,Sum.elim p.exp q.exp⟩

theorem recipeAdd_value {I : Type} [Fintype I] (p q : Recipe I) (b : I → ℕ) :
    (recipeAdd p q).value b=p.value b+q.value b := by
  unfold Recipe.value recipeAdd
  rw [Fintype.sum_sum_type] <;> rfl

def chartAdd {I : Type} [Fintype I] {D : ℕ} {e : Bool} {v : I → Bool} {F G : RootFn I} {S T : Prop}
    (A : Chart I D e v F S) (B : Chart I D e v G T) : Chart I D e v (fun a b => F a b+G a b) (S∨T) where
  recipe := recipeAdd A.recipe B.recipe
  bound := ⟨fun t => by cases t with
    | inl t => exact A.bound.1 t
    | inr t => exact B.bound.1 t,fun t => by cases t with
    | inl t => exact A.bound.2 t
    | inr t => exact B.bound.2 t⟩
  top h := by
    rcases h with h|h
    · obtain ⟨t,ht,hp⟩ := A.top h
      exact ⟨Sum.inl t,ht,hp⟩
    · obtain ⟨t,ht,hp⟩ := B.top h
      exact ⟨Sum.inr t,ht,hp⟩
  spec a b ha hb := by rw [A.spec a b ha hb,B.spec a b ha hb,recipeAdd_value,mul_add]

def chartChange {I : Type} [Fintype I] {D : ℕ} {e : Bool} {v : I → Bool} {F G : RootFn I} {S T : Prop}
    (A : Chart I D e v F S) (ht : T → S) (he : ∀ a b,a%2=e.toNat → (∀ i,b i%2=(v i).toNat) →
      G a b=F a b) : Chart I D e v G T where
  recipe := A.recipe
  bound := A.bound
  top := A.top ∘ ht
  spec a b ha hb := (he a b ha hb).trans (A.spec a b ha hb)

def chartCastDeg {I : Type} [Fintype I] {d D : ℕ} {e : Bool} {v : I → Bool} {F : RootFn I} {T : Prop}
    (A : Chart I d e v F T) (h : d=D) : Chart I D e v F T := h ▸ A

theorem parity_add (a b : ℕ) (e f : Bool) (ha : a%2=e.toNat) (hb : b%2=f.toNat) :
    (a+b)%2=(xor e f).toNat := by cases e <;> cases f <;> simp_all <;> omega

theorem mass_miss {I : Type} [Fintype I] (b : I → ℕ) (j : I) :
    mass b=(b j:ℚ)*mass (miss b j) := Fintype.prod_eq_mul_prod_subtype_ne (fun i => (b i:ℚ)) j

theorem mass_both {I : Type} [Fintype I] (P : I → Prop) (b : I → ℕ) :
    mass (fun i : Subtype P => b i.val)*mass (fun i : {i // ¬P i} => b i.val)=mass b :=
  Fintype.prod_subtype_mul_prod_subtype P (fun i => (b i:ℚ))

theorem card_both {I : Type} [Fintype I] (P : I → Prop) :
    Fintype.card (Subtype P)+Fintype.card {i // ¬P i}=Fintype.card I := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (Equiv.sumCompl P)

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

theorem prepend_eta {I A : Type} (b : Option I → A) :
    prepend (b none) (fun i => b (some i))=b := by funext i; cases i <;> rfl

def joinChart {I : Type} [Fintype I] (j : I) {D : ℕ} (e : Bool) (v : I → Bool)
    {F : RootFn {i // i≠j}} {T : Prop}
    (A : Chart {i // i≠j} D (xor e (v j)) (fun i => v i.val) F T) :
    Chart I (D+1) e v (fun a b => (b j:ℚ)*qJoin a (b j) (fun s => F s (miss b j))) T := by
  let w := xor e (v j)
  let E := Equiv.optionCongr (Equiv.optionSubtypeNe j)
  let R := Recipe.reindex E (Recipe.joinOut w A.recipe)
  refine ⟨R,Recipe.reindex_bounded E (Recipe.join_bounded w A.bound),
    fun h => Recipe.reindex_full E (Recipe.join_full w (A.top h)),?_⟩
  intro a b ha hb
  have hx (s : ℕ) (hs : s%2=w.toNat) :
      F s (miss b j)=(s:ℚ)*mass (miss b j)*A.recipe.value (prepend s (miss b j)) :=
    A.spec s _ hs (fun i => hb i.val)
  rw [qJoin_profile a _ w (parity_add a (b j) _ _ ha (hb j)) (miss b j) _ A.recipe hx]
  have hE : (prepend a b) ∘ E=prepend a (prepend (b j) (miss b j)) := by
    funext i
    rcases i with _|(_|i) <;> rfl
  rw [show R.value (prepend a b)=_ from Recipe.reindex_value E _ _,hE,mass_miss b j]
  ring

def cutChart {I : Type} [Fintype I] {D : ℕ} (e : Bool) (v : I → Bool)
    {F : RootFn (Option I)} {T : Bool → Bool → Prop}
    (A : ∀ p q,Chart (Option I) D p (prepend q v) F (T p q)) :
    Chart I (D+2) e v (fun a b => qCut a (fun s t => F s (prepend t b))) (e=false ∧ T false false) where
  recipe := cutPack e (fun p q => (A p q).recipe)
  bound := cutPack_bounded _ _ _ (fun p q => (A p q).bound)
  top h := by
    obtain ⟨rfl,ht⟩ := h
    exact cutPack_full _ _ ((A false false).top ht)
  spec a b ha hb := by
    apply qCut_profile a e ha b
    intro p q s t hs ht
    have h := (A p q).spec s (prepend t b) hs (by intro i; cases i with
      | none => exact ht
      | some i => exact hb i)
    rw [mass_prepend] at h
    rw [h]
    ring

def productChart {I : Type} [Fintype I] (P : I → Prop) {d k : ℕ} {e f : Bool} (v : I → Bool)
    {F : RootFn (Subtype P)} {G : RootFn {i // ¬P i}} {S T : Prop}
    (A : Chart (Subtype P) d e (fun i => v i.val) F S)
    (B : Chart {i // ¬P i} k f (fun i => v i.val) G T) :
    Chart (Option I) (d+k) e (prepend f v) (fun s b =>
      F s (fun i => b (some i.val))*G (b none) (fun i => b (some i.val))) (S∧T) where
  recipe := Recipe.productCut P A.recipe B.recipe
  bound := Recipe.product_bounded P A.bound B.bound
  top h := Recipe.product_full P (A.top h.1) (B.top h.2)
  spec s b hs hb := by
    let x := fun i => b (some i)
    have hA := A.spec s (fun i => x i.val) hs (fun i => hb (some i.val))
    have hB := B.spec (b none) (fun i => x i.val) (hb none) (fun i => hb (some i.val))
    rw [hA,hB]
    have hv := Recipe.product_value P A.recipe B.recipe s (b none) x
    have he : prepend (b none) x=b := prepend_eta b
    rw [he] at hv
    rw [hv,show mass b=(b none:ℚ)*mass x from he ▸ mass_prepend (b none) x,← mass_both P x]
    ring

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

def degreeG (g m : ℕ) := 3*g+m-2
def baseType (g m : ℕ) := (g=1 ∧ m=0) ∨ (g=0 ∧ m=2)
def stableType (g m : ℕ) := 3≤2*g+m+1

def chartZeroOn {I : Type} [Fintype I] {D : ℕ} {e : Bool} {v : I → Bool} {F : RootFn I} {T : Prop}
    (hz : ∀ a b,a%2=e.toNat → (∀ i,b i%2=(v i).toNat) → F a b=0)
    (hn : ¬T) : Chart I D e v F T where
  recipe := Recipe.empty _
  bound := Recipe.empty_bounded D
  top h := (hn h).elim
  spec a b ha hb := by rw [hz a b ha hb,Recipe.empty_value,mul_zero]

theorem mod_two {b : ℕ} {e : Bool} (h : b%2=e.toNat) : Nat.ModEq 2 b e.toNat := by
  change b%2=e.toNat%2
  cases e <;> simpa using h

theorem parity_total {I : Type} [Fintype I] {a : ℕ} {b : I → ℕ} {e : Bool} {v : I → Bool}
    (ha : a%2=e.toNat) (hb : ∀ i,b i%2=(v i).toNat) :
    (a+∑ i,b i)%2=(e.toNat+∑ i,(v i).toNat)%2 :=
  (mod_two ha).add (Nat.ModEq.sum (fun i _ => mod_two (hb i)))

def torusR (I : Type) : Recipe (Option I) := recipeAdd
  (Recipe.mono (1/48) (prepend 1 (fun _ => 0))) (Recipe.mono (-1/12) (fun _ => 0))

theorem torusR_bound (I : Type) [Fintype I] : (torusR I).bounded 1 := by
  have hL (t : Unit) : (torusR I).rank (Sum.inl t)=1 := by
    change (∑ i : Option I,prepend (1:ℕ) (fun _ : I => 0) i)=1
    simp [Fintype.sum_option,prepend]
  have hR (t : Unit) : (torusR I).rank (Sum.inr t)=0 := by
    change (∑ _i : Option I,(0:ℕ))=0
    simp
  constructor
  · rintro (t|t)
    · exact (hL t).le
    · exact (hR t).le.trans (by decide : 0≤1)
  · rintro (t|t) ht
    · change 0≤(1/48:ℚ); norm_num
    · exact (Nat.zero_ne_one ((hR t).symm.trans ht)).elim

theorem torusR_top (I : Type) [Fintype I] : (torusR I).full 1 := by
  refine ⟨Sum.inl (),?_,?_⟩
  · simp [Recipe.rank,torusR,recipeAdd,Sum.elim_inl,Sum.elim_inr,Recipe.mono,Fintype.sum_option,prepend]
  · change 0<(1/48:ℚ); norm_num

theorem torusR_value {I : Type} [Fintype I] (a : ℕ) (b : I → ℕ) :
    (torusR I).value (prepend a b)=((a:ℚ)^2-4)/48 := by
  rw [torusR,recipeAdd_value,Recipe.mono_value,Recipe.mono_value]
  simp only [Fintype.prod_option,prepend,mul_one,mul_zero,pow_zero,prod_const_one]
  ring

theorem source_empty_coeff {I : Type} [Fintype I] [IsEmpty I] (a g : ℕ) (b : I → ℕ) :
    (source a b).coeff g=if g=1 ∧ a%2=0 then (a:ℚ)*((a:ℚ)^2-4)/48 else 0 := by
  rw [source_empty,mul_comm X,coeff_C_mul,coeff_X]
  split_ifs <;> simp_all

def sourceChart {I : Type} [Fintype I] (g : ℕ) (e : Bool) (v : I → Bool) :
    Chart I (degreeG g (Fintype.card I)) e v (fun a b => (source a b).coeff g)
      (baseType g (Fintype.card I) ∧ evenClass e v) := by
  by_cases h0 : Fintype.card I=0
  · letI : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    by_cases hge : g=1 ∧ e=false
    · obtain ⟨rfl,rfl⟩ := hge
      have hd : degreeG 1 (Fintype.card I)=1 := by simp [degreeG,h0]
      refine ⟨torusR I,by rw [hd]; exact torusR_bound I,fun _ => by rw [hd]; exact torusR_top I,?_⟩
      intro a b ha _
      simp only [source_empty_coeff,ha,Bool.toNat_false,true_and,if_true,torusR_value,mass,Fintype.prod_empty,mul_one]
      ring
    · apply chartZeroOn
      · intro a b ha _
        rw [source_empty_coeff,if_neg]
        intro h
        exact hge ⟨h.1,by cases e <;> simp_all⟩
      · rintro ⟨⟨hg,hi⟩|⟨hg,hi⟩,hE⟩
        · exact hge ⟨hg,hE.1⟩
        · omega
  · by_cases h2 : Fintype.card I=2
    · by_cases hge : g=0 ∧ (e.toNat+∑ i,(v i).toNat)%2=0
      · obtain ⟨rfl,hpar⟩ := hge
        have hd : degreeG 0 (Fintype.card I)=0 := by simp [degreeG,h2]
        let R : Recipe (Option I) := Recipe.mono 1 (fun _ => 0)
        have hr (t : R.tag) : R.rank t=0 := by simp [R,Recipe.mono,Recipe.rank]
        refine ⟨R,⟨fun t => (hr t).le.trans hd.ge,fun _ _ => by change (0:ℚ)≤1; norm_num⟩,
          fun _ => ⟨(),(hr ()).trans hd.symm,by change (0:ℚ)<1; norm_num⟩,?_⟩
        intro a b ha hb
        have hpar' := (parity_total ha hb).trans hpar
        rw [source_two a b h2,if_pos hpar',coeff_C_zero,show R.value _=_ from Recipe.mono_value ..]
        simp [mass]
      · apply chartZeroOn
        · intro a b ha hb
          rw [source_two a b h2,coeff_C]
          split_ifs <;> simp_all [parity_total ha hb]
        · rintro ⟨⟨hg,hm⟩|⟨hg,_⟩,he⟩
          · omega
          · exact hge ⟨hg,by simp [he.1,he.2]⟩
    · apply chartZero (fun a b => by rw [source_general a b h0 h2,coeff_zero])
      rintro ⟨⟨_,h⟩|⟨_,h⟩,_⟩
      · exact h0 h
      · exact h2 h

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial
open scoped Classical
open Ch

def level (g m : ℕ) := 2*g+m+1

def smaller (N : ℕ) := ∀ (g : ℕ) (I : Type) [Fintype I], level g (Fintype.card I)<N →
  ∀ e v,Nonempty (Chart I (degreeG g (Fintype.card I)) e v (val g)
    (stableType g (Fintype.card I) ∧ evenClass e v))

def connFn {I : Type} [Fintype I] (g : ℕ) : RootFn I := fun a b =>
  if g=0 then 0 else qCut a (fun s t => val (g-1) s (prepend t b))

def splitFn {I : Type} [Fintype I] (g : ℕ) (c : I → Bool) (k : Fin (g+1)) : RootFn I := fun a b =>
  qCut a (fun s t => val k.val s (onSlice c false b)*val (g-k.val) t (fun i : {i // ¬c i=false} => b i.val))

def joinFn {I : Type} [Fintype I] (g : ℕ) (j : I) : RootFn I := fun a b =>
  (b j:ℚ)*qJoin a (b j) (fun s => val g s (miss b j))

def connPiece {I : Type} [Fintype I] (g : ℕ) (e : Bool) (v : I → Bool)
    (ih : smaller (level g (Fintype.card I))) :
    Chart I (degreeG g (Fintype.card I)) e v (connFn g)
      (g≠0 ∧ stableType (g-1) (Fintype.card (Option I)) ∧ evenClass e v) := by
  by_cases hg : g=0
  · apply chartZero (fun a b => by simp [connFn,hg])
    exact fun h => h.1 hg
  by_cases hl : stableType (g-1) (Fintype.card (Option I))
  swap
  · apply chartZero _ (fun h => hl h.2.1)
    intro a b
    have hh : 2*(g-1)+Fintype.card (Option I)+1≤2 := by unfold stableType at hl; omega
    simp [connFn,hg,qCut,val,fun s t => stable_unstable (g-1) s (prepend t b) hh]
  have hs : level (g-1) (Fintype.card (Option I))<level g (Fintype.card I) := by
    simp only [level,Fintype.card_option]; omega
  let A (p q : Bool) := Classical.choice (ih (g-1) (Option I) hs p (prepend q v))
  let B := cutChart e v A
  have hd : degreeG (g-1) (Fintype.card (Option I))+2=degreeG g (Fintype.card I) := by
    simp only [stableType,Fintype.card_option] at hl
    simp only [degreeG,Fintype.card_option]; omega
  apply chartChange (chartCastDeg B hd)
  · intro h
    refine ⟨h.2.2.1,h.2.1,rfl,?_⟩
    intro i
    cases i with
    | none => rfl
    | some i => exact h.2.2.2 i
  · intro a b _ _; simp [connFn,hg]

def joinPiece {I : Type} [Fintype I] (g : ℕ) (j : I) (e : Bool) (v : I → Bool)
    (ih : smaller (level g (Fintype.card I))) :
    Chart I (degreeG g (Fintype.card I)) e v (joinFn g j)
      (stableType g (Fintype.card {i // i≠j}) ∧ evenClass e v) := by
  let K := {i : I // i≠j}
  have hc : Fintype.card K+1=Fintype.card I := card_miss j
  by_cases hl : stableType g (Fintype.card K)
  swap
  · apply chartZero _ (fun h => hl h.1)
    intro a b
    have hh : 2*g+Fintype.card K+1≤2 := by unfold stableType at hl; omega
    simp [joinFn,qJoin,val,fun s => stable_unstable g s (miss b j) hh]
  have hs : level g (Fintype.card K)<level g (Fintype.card I) := by unfold level; omega
  let A := Classical.choice (ih g K hs (xor e (v j)) (fun i => v i.val))
  let B := joinChart j e v A
  have hd : degreeG g (Fintype.card K)+1=degreeG g (Fintype.card I) := by
    unfold stableType at hl
    unfold degreeG
    omega
  apply chartChange (chartCastDeg B hd)
  · intro h
    exact ⟨h.1,by simp [h.2.1,h.2.2 j],fun i => h.2.2 i.val⟩
  · intro a b _ _; rfl

def chartFintype {I : Type} (u v : Fintype I) {D : ℕ} {e : Bool} {w : I → Bool} {F : RootFn I} {T : Prop}
    (A : @Chart I u D e w F T) : @Chart I v D e w F T := by
  cases Subsingleton.elim u v
  exact A

def splitPiece {I : Type} [Fintype I] (g : ℕ) (c : I → Bool) (k : Fin (g+1)) (e : Bool) (v : I → Bool)
    (ih : smaller (level g (Fintype.card I))) :
    Chart I (degreeG g (Fintype.card I)) e v (splitFn g c k) False := by
  let P := fun i => c i=false
  let L := Subtype P
  let R := {i // ¬P i}
  have hc : Fintype.card L+Fintype.card R=Fintype.card I := by
    simpa only [Fintype.card_sum] using (Fintype.card_congr (Equiv.sumCompl P) : Fintype.card (L ⊕ R)=Fintype.card I)
  have hk := k.isLt
  by_cases hl : stableType k.val (Fintype.card L)
  swap
  · apply chartZero _ id
    intro a b
    have hh : 2*k.val+Fintype.card L+1≤2 := by unfold stableType at hl; omega
    simp [splitFn,qCut,val,fun s => stable_unstable k.val s (onSlice c false b) hh]
  by_cases hr : stableType (g-k.val) (Fintype.card R)
  swap
  · apply chartZero _ id
    intro a b
    have hh : 2*(g-k.val)+Fintype.card R+1≤2 := by unfold stableType at hr; omega
    have hz (t : ℕ) : val (g-k.val) t (fun i : {i // ¬c i=false} => b i.val)=0 :=
      stable_unstable _ _ _ hh
    simp [splitFn,qCut,hz]
  have hsL : level k.val (Fintype.card L)<level g (Fintype.card I) := by
    unfold stableType at hl hr; unfold level; omega
  have hsR : level (g-k.val) (Fintype.card R)<level g (Fintype.card I) := by
    unfold stableType at hl hr; unfold level; omega
  let A (p : Bool) := Classical.choice (ih k.val L hsL p (fun i => v i.val))
  let B (q : Bool) := Classical.choice (ih (g-k.val) R hsR q (fun i => v i.val))
  let C (p q : Bool) := productChart P v (chartFintype _ _ (A p)) (chartFintype _ _ (B q))
  let Z := cutChart e v C
  have hd : degreeG k.val (Fintype.card L)+degreeG (g-k.val) (Fintype.card R)+2=degreeG g (Fintype.card I) := by
    unfold stableType at hl hr; unfold degreeG; omega
  apply chartChange (chartCastDeg Z hd) False.elim
  intro a b _ _
  rfl

private theorem charts_at (N : ℕ) : ∀ (g : ℕ) (I : Type) [Fintype I],level g (Fintype.card I)=N →
    ∀ e v,Nonempty (Chart I (degreeG g (Fintype.card I)) e v (val g)
      (stableType g (Fintype.card I) ∧ evenClass e v)) := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro g I fi hN e v
    have low : smaller (level g (Fintype.card I)) := by
      intro k J fj hJ
      exact ih _ (hJ.trans_eq hN) k J rfl
    let A := connPiece g e v low
    let B := chartSum (fun c : I → Bool => chartSum (fun k : Fin (g+1) => splitPiece g c k e v low))
    let C := chartSum (fun j : I => joinPiece g j e v low)
    let D := sourceChart g e v
    let Z := chartAdd (chartAdd (chartAdd A B) C) D
    refine ⟨⟨Z.recipe,Z.bound,?_,?_⟩⟩
    · intro ht
      obtain ⟨hs,he⟩ := ht
      apply Z.top
      by_cases hb : baseType g (Fintype.card I)
      · exact Or.inr ⟨hb,he⟩
      left
      rcases isEmpty_or_nonempty I with hn|hn
      · left; left
        have hm : Fintype.card I=0 := Fintype.card_of_isEmpty
        have hg : 2≤g := by
          unfold stableType at hs
          unfold baseType at hb
          rw [hm] at hs hb
          omega
        refine ⟨by omega,?_,he⟩
        change 3≤2*(g-1)+Fintype.card (Option I)+1
        rw [Fintype.card_option,hm]
        omega
      · right
        obtain ⟨j⟩ := hn
        refine ⟨j,?_,he⟩
        have hc := card_miss j
        have hpos := Fintype.card_pos_iff.mpr (show Nonempty I from ⟨j⟩)
        unfold stableType at hs ⊢
        unfold baseType at hb
        omega
    · intro a b ha hb
      by_cases hpos : 0<a
      swap
      · have hzero : a=0 := by omega
        simp [val,hzero,stable_zero]
      by_cases hall : ∀ i,0<b i
      swap
      · obtain ⟨i,hi⟩ := Classical.not_forall.mp hall
        have hz : b i=0 := by omega
        have hm : mass b=0 := prod_eq_zero (mem_univ i) (by rw [hz,Nat.cast_zero])
        rw [val,stable_tail_zero _ _ _ hz,coeff_zero,hm,mul_zero,zero_mul]
      rw [val_root g a b hpos hall]
      exact Z.spec a b ha hb

theorem stable_chart {I : Type} [Fintype I] (g : ℕ) (e : Bool) (v : I → Bool) :
    Nonempty (Chart I (degreeG g (Fintype.card I)) e v (val g) (stableType g (Fintype.card I) ∧ evenClass e v)) :=
  charts_at _ g I rfl e v

end
end X1Maps
namespace X1Maps
noncomputable section
open Finset Polynomial TensorProduct
open scoped Classical TensorProduct
open Ch

theorem H_stable {I : Type} [Fintype I] (g a : ℕ) (b : I → ℕ) (hs : stableType g (Fintype.card I)) :
    (H (prepend (E a) (incP b))).coeff g=val g a b := by
  simp only [val,stableCorr,rCorr,redLin_apply,coeff_sub,diskTerm]
  cases g with
  | zero =>
    unfold stableType at hs
    have hi : Nonempty I := Fintype.card_pos_iff.mp (by omega)
    rw [if_neg (not_isEmpty_of_nonempty (α := I)),ann_nonone (by omega),map_zero]
    simp
  | succ g => split_ifs <;> simp

def testAt (g : ℕ) (I : Type) [Fintype I] : MultilinearMap ℚ (fun _ : I => Poly) ℚ :=
  (Polynomial.lcoeff ℚ g).compMultilinearMap H

theorem test_apply {I : Type} [Fintype I] (g : ℕ) (b : I → Poly) : testAt g I b=(H b).coeff g := rfl

theorem uniform_site (I : Type) [Fintype I] (g j v : ℕ) (hc : Fintype.card I=j) (hj : 0<j) (hv : 0<v) :
    (OMA.S_arxiv_2505_01633.mapCount g v j:ℚ)=testAt g I (fun _ => X^(2*v)) := by
  rw [site_grade g v j hv hj,test_apply,H_pow]
  let e : I ≃ Fin j := Fintype.equivFinOfCardEq hc
  exact congrArg (fun p : Poly => p.coeff g) (genus_reindex e (fun _ => 2*v)).symm

theorem map_stable (g m : ℕ) (hs : stableType g m) :
    ∃ S : Polynomial ℚ,S.natDegree=3*(g+(m+1)-1) ∧ ∀ v : ℕ,0<v →
      (OMA.S_arxiv_2505_01633.mapCount g v (m+1):ℚ)=(catalan v:ℚ)^(m+1)*S.eval (v:ℚ) := by
  let I := Fin m
  have hc : Fintype.card I=m := Fintype.card_fin _
  have hj : Fintype.card (Option I)=m+1 := by rw [Fintype.card_option,hc]
  let A := Classical.choice (stable_chart (I := I) g false (fun _ => false))
  have hsI : stableType g (Fintype.card I) := by rw [hc]; exact hs
  have ht := A.top ⟨hsI,rfl,fun _ => rfl⟩
  refine ⟨A.recipe.diagonal,?_,?_⟩
  · rw [A.recipe.diagonal_deg _ A.bound ht,hc,hj]
    unfold degreeG
    unfold stableType at hs
    omega
  · intro v hv
    rw [uniform_site (Option I) g _ v hj (by omega) hv,← hj]
    apply transform_recipe
    intro b
    let a := 2*b none
    let x := fun i => 2*b (some i)
    have hB : (fun i => E (2*b i))=prepend (E a) (incP x) := by
      funext j; cases j <;> rfl
    have hN : (fun i => 2*b i)=prepend a x := by funext j; cases j <;> rfl
    have hA := A.spec a x (by dsimp [a]; simp) (fun i => by dsimp [x]; simp)
    rw [test_apply,hB,H_stable g _ _ hsI,hA,hN]
    have hm : (∏ i,((2*b i:ℕ):ℚ))=mass (prepend a x) := by
      change mass (fun i => 2*b i)=_
      rw [hN]
    rw [hm,mass_prepend]

theorem disk_E (n : ℕ) : disk (E n)=if n=0 then 1 else if n=2 then -1 else 0 := by
  cases n with
  | zero => simp [E,disk_one]
  | succ n =>
    rw [E,if_neg (Nat.succ_ne_zero _),disk_p,if_neg (Nat.succ_ne_zero _)]
    by_cases h : n=1 <;> simp [h]

theorem disk_uniform (v : ℕ) (hv : 0<v) : disk (X^(2*v))=(catalan v:ℚ) := by
  rw [even_as_fin,map_sum]
  simp only [map_smul,smul_eq_mul,disk_E]
  rw [Fin.sum_univ_eq_sum_range (fun k => bin (2*v) k*
    (if 2*(v-k)=0 then (1:ℚ) else if 2*(v-k)=2 then -1 else 0)) (v+1),sum_range_succ]
  rw [Finset.sum_eq_single (v-1)]
  · rw [show 2*(v-(v-1))=2 by omega]
    have h := center_difference v hv
    simp
    linarith
  · intro k hk hn
    have hk' := mem_range.mp hk
    simp [show 2*(v-k)≠0 by omega,show 2*(v-k)≠2 by omega]
  · intro hn
    exfalso
    exact hn (mem_range.mpr (by omega))

def annLin : Poly →ₗ[ℚ] Poly →ₗ[ℚ] ℚ :=
  TensorProduct.curry ((Polynomial.lcoeff ℚ 0).comp (TensorProduct.lift (twoHead H nilP)))

theorem annLin_apply (p q : Poly) : annLin p q=(H (prepend p (prepend q nilP))).coeff 0 := rfl

theorem annLin_E (a b : ℕ) : annLin (E a) (E b)=if a=b then (b:ℚ) else 0 := by
  let z := prepend b (fun e : Empty => e.elim)
  have h := stable_unstable 0 a z (by simp)
  simp only [stableCorr,rCorr,redLin_apply,diskTerm,not_isEmpty_of_nonempty,if_false,sub_zero,
    coeff_sub,coeff_C_zero,ann_unique] at h
  have hz : incP z=prepend (E b) nilP := by
    funext i; cases i with
    | none => rfl
    | some e => exact e.elim
  rw [hz] at h
  exact sub_eq_zero.mp h

theorem ann_uniform (v : ℕ) : annLin (X^(2*v)) (X^(2*v))=
    (v:ℚ)/2*(bin (2*v) v)^2 := by
  rw [even_as_fin]
  simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,annLin_E]
  trans ∑ k : Fin (v+1),(bin (2*v) k.val)^2 * ((2*(v-k.val):ℕ):ℚ)
  · apply sum_congr rfl
    intro k _
    rw [Finset.sum_eq_single k]
    · simp; ring
    · intro l _ hn
      have he : 2*(v-k.val)≠2*(v-l.val) := by
        have hk := k.isLt; have hl := l.isLt
        intro hh; exact hn (Fin.ext (by omega))
      have hn' : v-l.val≠v-k.val := fun hh => he (congrArg (2*·) hh.symm)
      simp [he,he.symm,hn',hn'.symm]
    · simp
  rw [Fin.sum_univ_eq_sum_range (fun k => (bin (2*v) k)^2*((2*(v-k):ℕ):ℚ)) (v+1),sum_range_succ]
  simp only [Nat.sub_self,mul_zero,Nat.cast_zero,mul_zero,add_zero]
  rw [← annular_bin v]
  apply sum_congr rfl
  intro k hk
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (mem_range.mp hk).le,mul_comm]

theorem map_disk (v : ℕ) (hv : 0<v) : (OMA.S_arxiv_2505_01633.mapCount 0 v 1:ℚ)=(catalan v:ℚ) := by
  rw [uniform_site (Option Empty) 0 _ v (by simp) (by decide) hv,test_apply]
  have he : (fun _ : Option Empty => (X:Poly)^(2*v))=prepend (X^(2*v)) nilP := by
    funext i; cases i with
    | none => rfl
    | some e => exact e.elim
  rw [he,H_single,← disk_eq,disk_uniform v hv]

def annPoly : Poly := Polynomial.C (1/2:ℚ)*X*(X+1)^2

theorem annPoly_degree : annPoly.natDegree=3 := by
  have hc : (Polynomial.C (1/2:ℚ) : Poly)≠0 := by simp
  have hx : (X+1:Poly)≠0 := X_add_C_ne_zero 1
  rw [annPoly,natDegree_mul (mul_ne_zero hc X_ne_zero) (pow_ne_zero _ hx),natDegree_mul hc X_ne_zero,
    natDegree_C,natDegree_X,natDegree_pow,show (X+1:Poly).natDegree=1 from natDegree_X_add_C 1]

theorem map_annulus (v : ℕ) (hv : 0<v) :
    (OMA.S_arxiv_2505_01633.mapCount 0 v 2:ℚ)=(catalan v:ℚ)^2*annPoly.eval (v:ℚ) := by
  rw [uniform_site (Marks Empty) 0 _ v (by simp [Marks]) (by decide) hv,test_apply]
  have he : (fun _ : Marks Empty => (X:Poly)^(2*v))=prepend (X^(2*v)) (prepend (X^(2*v)) nilP) := by
    funext i
    rcases i with _|(_|e)
    · rfl
    · rfl
    · exact e.elim
  rw [he,← annLin_apply,ann_uniform,central_catalan,annPoly]
  simp only [eval_mul,eval_pow,eval_C,eval_X,eval_add,eval_one]
  ring

theorem result : ∀ g j : ℕ,0<j →
    ∃ S : Polynomial ℚ,S.natDegree=3*(g+j-1) ∧ ∀ v : ℕ,0<v →
      (OMA.S_arxiv_2505_01633.mapCount g v j:ℚ)=(catalan v:ℚ)^j*S.eval (v:ℚ) := by
  intro g j hj
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  by_cases h : stableType g m
  · exact map_stable g m h
  unfold stableType at h
  have hg : g=0 := by omega
  subst g
  rcases (show m=0 ∨ m=1 by omega) with rfl|rfl
  · refine ⟨1,by simp,fun v hv => ?_⟩
    simpa using map_disk v hv
  · exact ⟨annPoly,annPoly_degree,map_annulus⟩

end
end X1Maps


theorem OMA.solution : type_of% @OMA.S_arxiv_2505_01633.main := by
  exact X1Maps.result
