import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Topology.Irreducible

namespace OMA.S_mo_383711

abbrev ProjSpace (n : ℕ) : Type :=
  Projectivization ℂ (Fin (n + 1) → ℂ)

def vanishesAt {n : ℕ} (P : MvPolynomial (Fin (n + 1)) ℂ) (p : ProjSpace n) : Prop :=
  MvPolynomial.eval p.rep P = 0

def IsProjClosed {n : ℕ} (Z : Set (ProjSpace n)) : Prop :=
  ∃ S : Set (ℕ × MvPolynomial (Fin (n + 1)) ℂ),
    (∀ q ∈ S, q.2.IsHomogeneous q.1) ∧ Z = { p | ∀ q ∈ S, vanishesAt q.2 p }

abbrev projZariski (n : ℕ) : TopologicalSpace (ProjSpace n) :=
  TopologicalSpace.generateFrom { U | IsProjClosed Uᶜ }

def stdChart (n : ℕ) (i : Fin (n + 1)) : Set (ProjSpace n) :=
  { p | p.rep i ≠ 0 }

noncomputable def toAffine (n : ℕ) (i : Fin (n + 1)) (p : ProjSpace n) : Fin n → ℂ :=
  fun j => p.rep (i.succAbove j) / p.rep i

structure CVarietySpace where
  Carrier : Type
  topo : TopologicalSpace Carrier
  isReg : Set Carrier → (Carrier → ℂ) → Prop
  isReg_const : ∀ (U : Set Carrier) (c : ℂ), isReg U (fun _ => c)
  isReg_add : ∀ (U : Set Carrier) (f g : Carrier → ℂ),
    isReg U f → isReg U g → isReg U (f + g)
  isReg_neg : ∀ (U : Set Carrier) (f : Carrier → ℂ),
    isReg U f → isReg U (-f)
  isReg_mul : ∀ (U : Set Carrier) (f g : Carrier → ℂ),
    isReg U f → isReg U g → isReg U (f * g)
  isReg_mono : ∀ (U V : Set Carrier) (f : Carrier → ℂ),
    V ⊆ U → isReg U f → isReg V f

def regSubring (S : CVarietySpace) (U : Set S.Carrier) : Subring (S.Carrier → ℂ) where
  carrier := { f | S.isReg U f }
  mul_mem' hf hg := S.isReg_mul U _ _ hf hg
  one_mem' := S.isReg_const U 1
  add_mem' hf hg := S.isReg_add U _ _ hf hg
  zero_mem' := S.isReg_const U 0
  neg_mem' hf := S.isReg_neg U _ hf

def evalRegHom (S : CVarietySpace) (U : Set S.Carrier) (p : S.Carrier) :
    regSubring S U →+* ℂ where
  toFun f := f.1 p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

abbrev GermAt (S : CVarietySpace) (p : S.Carrier) : Type :=
  Filter.Germ (@nhds S.Carrier S.topo p) ℂ

def germOf (S : CVarietySpace) (p : S.Carrier) (f : S.Carrier → ℂ) : GermAt S p :=
  (f : GermAt S p)

def evalGerm (S : CVarietySpace) (p : S.Carrier) (g : GermAt S p) : ℂ :=
  Quotient.liftOn g (fun f => f p) (fun _ _ h => @mem_of_mem_nhds S.Carrier S.topo p _ h)

def regStalk (S : CVarietySpace) (p : S.Carrier) : Subring (GermAt S p) where
  carrier := { g | ∃ W : Set S.Carrier, S.topo.IsOpen W ∧ p ∈ W ∧
    ∃ f : S.Carrier → ℂ, S.isReg W f ∧ g = germOf S p f }
  mul_mem' := fun ⟨W₁, hW₁, hp₁, f₁, hf₁, h₁⟩ ⟨W₂, hW₂, hp₂, f₂, hf₂, h₂⟩ =>
    ⟨W₁ ∩ W₂, S.topo.isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hp₁, hp₂⟩, f₁ * f₂,
      S.isReg_mul _ _ _ (S.isReg_mono W₁ _ f₁ Set.inter_subset_left hf₁)
        (S.isReg_mono W₂ _ f₂ Set.inter_subset_right hf₂),
      congrArg₂ (· * ·) h₁ h₂⟩
  one_mem' := ⟨Set.univ, S.topo.isOpen_univ, trivial, fun _ => 1, S.isReg_const _ 1, rfl⟩
  add_mem' := fun ⟨W₁, hW₁, hp₁, f₁, hf₁, h₁⟩ ⟨W₂, hW₂, hp₂, f₂, hf₂, h₂⟩ =>
    ⟨W₁ ∩ W₂, S.topo.isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hp₁, hp₂⟩, f₁ + f₂,
      S.isReg_add _ _ _ (S.isReg_mono W₁ _ f₁ Set.inter_subset_left hf₁)
        (S.isReg_mono W₂ _ f₂ Set.inter_subset_right hf₂),
      congrArg₂ (· + ·) h₁ h₂⟩
  zero_mem' := ⟨Set.univ, S.topo.isOpen_univ, trivial, fun _ => 0, S.isReg_const _ 0, rfl⟩
  neg_mem' := fun ⟨W, hW, hp, f, hf, h⟩ =>
    ⟨W, hW, hp, -f, S.isReg_neg W f hf, congrArg Neg.neg h⟩

def mkStalk (S : CVarietySpace) {W : Set S.Carrier} (hW : S.topo.IsOpen W)
    {p : S.Carrier} (hp : p ∈ W) (f : S.Carrier → ℂ) (hf : S.isReg W f) :
    regStalk S p :=
  ⟨germOf S p f, W, hW, hp, f, hf, rfl⟩

def stalkConst (S : CVarietySpace) (p : S.Carrier) (c : ℂ) : regStalk S p :=
  mkStalk S S.topo.isOpen_univ trivial (fun _ => c) (S.isReg_const Set.univ c)

def evalStalk (S : CVarietySpace) (p : S.Carrier) (a : regStalk S p) : ℂ :=
  evalGerm S p a.1

def idealStalk (S : CVarietySpace) (Z : Set S.Carrier) (p : S.Carrier) :
    Ideal (regStalk S p) where
  carrier := { a | ∃ W : Set S.Carrier, S.topo.IsOpen W ∧ p ∈ W ∧
    ∃ f : S.Carrier → ℂ, S.isReg W f ∧ (∀ q ∈ W ∩ Z, f q = 0) ∧ a.1 = germOf S p f }
  add_mem' := fun ⟨W₁, hW₁, hp₁, f₁, hf₁, hz₁, h₁⟩ ⟨W₂, hW₂, hp₂, f₂, hf₂, hz₂, h₂⟩ =>
    ⟨W₁ ∩ W₂, S.topo.isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hp₁, hp₂⟩, f₁ + f₂,
      S.isReg_add _ _ _ (S.isReg_mono W₁ _ f₁ Set.inter_subset_left hf₁)
        (S.isReg_mono W₂ _ f₂ Set.inter_subset_right hf₂),
      fun q hq => (congrArg₂ (· + ·) (hz₁ q ⟨hq.1.1, hq.2⟩) (hz₂ q ⟨hq.1.2, hq.2⟩)).trans
        (add_zero 0),
      congrArg₂ (· + ·) h₁ h₂⟩
  zero_mem' := ⟨Set.univ, S.topo.isOpen_univ, trivial, fun _ => 0, S.isReg_const _ 0,
    fun _ _ => rfl, rfl⟩
  smul_mem' := fun ⟨_, W₁, hW₁, hp₁, f₁, hf₁, h₁⟩ _ ⟨W₂, hW₂, hp₂, f₂, hf₂, hz₂, h₂⟩ =>
    ⟨W₁ ∩ W₂, S.topo.isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hp₁, hp₂⟩, f₁ * f₂,
      S.isReg_mul _ _ _ (S.isReg_mono W₁ _ f₁ Set.inter_subset_left hf₁)
        (S.isReg_mono W₂ _ f₂ Set.inter_subset_right hf₂),
      fun q hq => (congrArg (f₁ q * ·) (hz₂ q ⟨hq.1.2, hq.2⟩)).trans (mul_zero (f₁ q)),
      congrArg₂ (· * ·) h₁ h₂⟩

abbrev InfStalk (S : CVarietySpace) (Z : Set S.Carrier) (m : ℕ) (p : S.Carrier) : Type :=
  regStalk S p ⧸ (idealStalk S Z p) ^ m

abbrev subTopo (S : CVarietySpace) (Z : Set S.Carrier) : TopologicalSpace Z :=
  @instTopologicalSpaceSubtype S.Carrier (· ∈ Z) S.topo

def IsInfSection (S : CVarietySpace) (Z : Set S.Carrier) (m : ℕ) (U : Set Z)
    (s : ∀ q : U, InfStalk S Z m q.1.1) : Prop :=
  ∀ q : U, ∃ (W : Set S.Carrier) (hW : S.topo.IsOpen W), q.1.1 ∈ W ∧
    ∃ (f : S.Carrier → ℂ) (hf : S.isReg W f),
      ∀ (q' : U) (hq' : q'.1.1 ∈ W),
        s q' = Ideal.Quotient.mk _ (mkStalk S hW hq' f hf)

def InfSection (S : CVarietySpace) (Z : Set S.Carrier) (m : ℕ) (U : Set Z) : Type :=
  { s : ∀ q : U, InfStalk S Z m q.1.1 // IsInfSection S Z m U s }

def infAdd {S : CVarietySpace} {Z : Set S.Carrier} {m : ℕ} {U : Set Z}
    (a b : InfSection S Z m U) : InfSection S Z m U :=
  ⟨fun q => a.1 q + b.1 q, fun q =>
    let ⟨W₁, hW₁, hq₁, f₁, hf₁, he₁⟩ := a.2 q
    let ⟨W₂, hW₂, hq₂, f₂, hf₂, he₂⟩ := b.2 q
    ⟨W₁ ∩ W₂, S.topo.isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hq₁, hq₂⟩, f₁ + f₂,
      S.isReg_add _ _ _ (S.isReg_mono W₁ _ f₁ Set.inter_subset_left hf₁)
        (S.isReg_mono W₂ _ f₂ Set.inter_subset_right hf₂),
      fun q' hq' => congrArg₂ (· + ·) (he₁ q' hq'.1) (he₂ q' hq'.2)⟩⟩

def infMul {S : CVarietySpace} {Z : Set S.Carrier} {m : ℕ} {U : Set Z}
    (a b : InfSection S Z m U) : InfSection S Z m U :=
  ⟨fun q => a.1 q * b.1 q, fun q =>
    let ⟨W₁, hW₁, hq₁, f₁, hf₁, he₁⟩ := a.2 q
    let ⟨W₂, hW₂, hq₂, f₂, hf₂, he₂⟩ := b.2 q
    ⟨W₁ ∩ W₂, S.topo.isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hq₁, hq₂⟩, f₁ * f₂,
      S.isReg_mul _ _ _ (S.isReg_mono W₁ _ f₁ Set.inter_subset_left hf₁)
        (S.isReg_mono W₂ _ f₂ Set.inter_subset_right hf₂),
      fun q' hq' => congrArg₂ (· * ·) (he₁ q' hq'.1) (he₂ q' hq'.2)⟩⟩

def FormalSection (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z) : Type :=
  { s : ∀ k : ℕ, InfSection S Z (k + 1) U //
    ∀ (k : ℕ) (q : U),
      Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (k + 1)))
        ((s (k + 1)).1 q) = (s k).1 q }

def formalAdd {S : CVarietySpace} {Z : Set S.Carrier} {U : Set Z}
    (a b : FormalSection S Z U) : FormalSection S Z U :=
  ⟨fun k => infAdd (a.1 k) (b.1 k), fun k q =>
    (map_add (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (k + 1))))
      ((a.1 (k + 1)).1 q) ((b.1 (k + 1)).1 q)).trans
      (congrArg₂ (· + ·) (a.2 k q) (b.2 k q))⟩

def formalMul {S : CVarietySpace} {Z : Set S.Carrier} {U : Set Z}
    (a b : FormalSection S Z U) : FormalSection S Z U :=
  ⟨fun k => infMul (a.1 k) (b.1 k), fun k q =>
    (map_mul (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (k + 1))))
      ((a.1 (k + 1)).1 q) ((b.1 (k + 1)).1 q)).trans
      (congrArg₂ (· * ·) (a.2 k q) (b.2 k q))⟩

def formalConst (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z) (c : ℂ) :
    FormalSection S Z U :=
  ⟨fun _ => ⟨fun q => Ideal.Quotient.mk _ (stalkConst S q.1.1 c),
      fun _ => ⟨Set.univ, S.topo.isOpen_univ, trivial, fun _ => c,
        S.isReg_const _ c, fun _ _ => rfl⟩⟩,
    fun _ _ => rfl⟩

abbrev formalTopo (S : CVarietySpace) (Z : Set S.Carrier) (U : Set Z) :
    TopologicalSpace (FormalSection S Z U) :=
  TopologicalSpace.induced Subtype.val
    (@Pi.topologicalSpace ℕ (fun k => InfSection S Z (k + 1) U) (fun _ => ⊥))

structure FormalCompletionIso (S₁ : CVarietySpace) (Z₁ : Set S₁.Carrier)
    (S₂ : CVarietySpace) (Z₂ : Set S₂.Carrier) where
  toEquiv : Z₁ ≃ Z₂
  continuous_toFun : @Continuous Z₁ Z₂ (subTopo S₁ Z₁) (subTopo S₂ Z₂) toEquiv
  continuous_invFun : @Continuous Z₂ Z₁ (subTopo S₂ Z₂) (subTopo S₁ Z₁) toEquiv.symm
  pullback : ∀ U : Set Z₂, (subTopo S₂ Z₂).IsOpen U →
    (FormalSection S₂ Z₂ U ≃ FormalSection S₁ Z₁ (toEquiv ⁻¹' U))
  pullback_add : ∀ (U : Set Z₂) (hU : (subTopo S₂ Z₂).IsOpen U)
    (a b : FormalSection S₂ Z₂ U),
    pullback U hU (formalAdd a b) = formalAdd (pullback U hU a) (pullback U hU b)
  pullback_mul : ∀ (U : Set Z₂) (hU : (subTopo S₂ Z₂).IsOpen U)
    (a b : FormalSection S₂ Z₂ U),
    pullback U hU (formalMul a b) = formalMul (pullback U hU a) (pullback U hU b)
  pullback_const : ∀ (U : Set Z₂) (hU : (subTopo S₂ Z₂).IsOpen U) (c : ℂ),
    pullback U hU (formalConst S₂ Z₂ U c) = formalConst S₁ Z₁ (toEquiv ⁻¹' U) c
  continuous_pullback : ∀ (U : Set Z₂) (hU : (subTopo S₂ Z₂).IsOpen U),
    @Continuous _ _ (formalTopo S₂ Z₂ U) (formalTopo S₁ Z₁ (toEquiv ⁻¹' U)) (pullback U hU)
  continuous_pullback_symm : ∀ (U : Set Z₂) (hU : (subTopo S₂ Z₂).IsOpen U),
    @Continuous _ _ (formalTopo S₁ Z₁ (toEquiv ⁻¹' U)) (formalTopo S₂ Z₂ U)
      (pullback U hU).symm
  pullback_restrict : ∀ (U V : Set Z₂) (hU : (subTopo S₂ Z₂).IsOpen U)
    (hV : (subTopo S₂ Z₂).IsOpen V) (hVU : V ⊆ U)
    (s : FormalSection S₂ Z₂ U) (t : FormalSection S₂ Z₂ V),
    (∀ (k : ℕ) (r : V), (t.1 k).1 r = (s.1 k).1 ⟨r.1, hVU r.2⟩) →
    ∀ (k : ℕ) (q : toEquiv ⁻¹' V),
      ((pullback U hU s).1 k).1 ⟨q.1, hVU q.2⟩ = ((pullback V hV t).1 k).1 q

def isProjReg {n : ℕ} (X : Set (ProjSpace n)) (U : Set X) (f : X → ℂ) : Prop :=
  ∀ p ∈ U, ∃ (d : ℕ) (P Q : MvPolynomial (Fin (n + 1)) ℂ),
    P.IsHomogeneous d ∧ Q.IsHomogeneous d ∧
    ∃ W : Set (ProjSpace n), (projZariski n).IsOpen W ∧ p.1 ∈ W ∧
      ∀ q ∈ U, q.1 ∈ W →
        MvPolynomial.eval q.1.rep Q ≠ 0 ∧
        f q = MvPolynomial.eval q.1.rep P / MvPolynomial.eval q.1.rep Q

noncomputable def varietySpace (n : ℕ) (X : Set (ProjSpace n)) : CVarietySpace where
  Carrier := X
  topo := @instTopologicalSpaceSubtype (ProjSpace n) (· ∈ X) (projZariski n)
  isReg := isProjReg X
  isReg_const _ c _ _ :=
    ⟨0, MvPolynomial.C c, 1, MvPolynomial.isHomogeneous_C _ c,
      MvPolynomial.isHomogeneous_one _ _, Set.univ, (projZariski n).isOpen_univ, trivial,
      fun q _ _ =>
        have h1 : MvPolynomial.eval q.1.rep (1 : MvPolynomial (Fin (n + 1)) ℂ) = 1 :=
          map_one (MvPolynomial.eval q.1.rep)
        have hc : MvPolynomial.eval q.1.rep (MvPolynomial.C c) = c := MvPolynomial.eval_C c
        ⟨h1.symm ▸ one_ne_zero,
          ((div_one c).symm.trans (congrArg₂ (· / ·) hc.symm h1.symm))⟩⟩
  isReg_add _ _ _ hf hg p hp :=
    let ⟨d₁, P₁, Q₁, hP₁, hQ₁, W₁, hW₁, hp₁, he₁⟩ := hf p hp
    let ⟨d₂, P₂, Q₂, hP₂, hQ₂, W₂, hW₂, hp₂, he₂⟩ := hg p hp
    ⟨d₁ + d₂, P₁ * Q₂ + Q₁ * P₂, Q₁ * Q₂,
      (hP₁.mul hQ₂).add (hQ₁.mul hP₂), hQ₁.mul hQ₂,
      W₁ ∩ W₂, (projZariski n).isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hp₁, hp₂⟩,
      fun q hq hqW =>
        let ⟨hn₁, hv₁⟩ := he₁ q hq hqW.1
        let ⟨hn₂, hv₂⟩ := he₂ q hq hqW.2
        let ev := MvPolynomial.eval q.1.rep
        ⟨(map_mul ev Q₁ Q₂).symm ▸ mul_ne_zero hn₁ hn₂,
          (congrArg₂ (· + ·) hv₁ hv₂).trans
            ((div_add_div (ev P₁) (ev P₂) hn₁ hn₂).trans
              (congrArg₂ (· / ·)
                ((congrArg₂ (· + ·) (map_mul ev P₁ Q₂).symm (map_mul ev Q₁ P₂).symm).trans
                  (map_add ev (P₁ * Q₂) (Q₁ * P₂)).symm)
                (map_mul ev Q₁ Q₂).symm))⟩⟩
  isReg_neg _ _ hf p hp :=
    let ⟨d, P, Q, hP, hQ, W, hW, hpW, he⟩ := hf p hp
    ⟨d, -P, Q, hP.neg, hQ, W, hW, hpW, fun q hq hqW =>
      let ⟨hn, hv⟩ := he q hq hqW
      ⟨hn, (congrArg Neg.neg hv).trans
        ((neg_div _ _).symm.trans
          (congrArg (· / _) (map_neg (MvPolynomial.eval q.1.rep) P).symm))⟩⟩
  isReg_mul _ _ _ hf hg p hp :=
    let ⟨d₁, P₁, Q₁, hP₁, hQ₁, W₁, hW₁, hp₁, he₁⟩ := hf p hp
    let ⟨d₂, P₂, Q₂, hP₂, hQ₂, W₂, hW₂, hp₂, he₂⟩ := hg p hp
    ⟨d₁ + d₂, P₁ * P₂, Q₁ * Q₂, hP₁.mul hP₂, hQ₁.mul hQ₂,
      W₁ ∩ W₂, (projZariski n).isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hp₁, hp₂⟩,
      fun q hq hqW =>
        let ⟨hn₁, hv₁⟩ := he₁ q hq hqW.1
        let ⟨hn₂, hv₂⟩ := he₂ q hq hqW.2
        let ev := MvPolynomial.eval q.1.rep
        ⟨(map_mul ev Q₁ Q₂).symm ▸ mul_ne_zero hn₁ hn₂,
          (congrArg₂ (· * ·) hv₁ hv₂).trans
            ((div_mul_div_comm (ev P₁) (ev Q₁) (ev P₂) (ev Q₂)).trans
              (congrArg₂ (· / ·) (map_mul ev P₁ P₂).symm (map_mul ev Q₁ Q₂).symm))⟩⟩
  isReg_mono _ _ _ hVU hf p hp :=
    let ⟨d, P, Q, hP, hQ, W, hW, hpW, he⟩ := hf p (hVU hp)
    ⟨d, P, Q, hP, hQ, W, hW, hpW, fun q hq hqW => he q (hVU hq) hqW⟩

def subvarietySet {n : ℕ} (X Y : Set (ProjSpace n)) : Set X :=
  { p | p.1 ∈ Y }

def IsStalkDerivation (S : CVarietySpace) (p : S.Carrier) (D : regStalk S p → ℂ) : Prop :=
  (∀ a b : regStalk S p, D (a + b) = D a + D b) ∧
  (∀ (c : ℂ) (a : regStalk S p), D (stalkConst S p c * a) = c * D a) ∧
  (∀ a b : regStalk S p, D (a * b) = evalStalk S p a * D b + evalStalk S p b * D a)

def tangentModule (S : CVarietySpace) (p : S.Carrier) : Submodule ℂ (regStalk S p → ℂ) where
  carrier := { D | IsStalkDerivation S p D }
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨fun a b => (congrArg₂ (· + ·) (h₁.1 a b) (h₂.1 a b)).trans
        (add_add_add_comm (D₁ a) (D₁ b) (D₂ a) (D₂ b)),
      fun c a => (congrArg₂ (· + ·) (h₁.2.1 c a) (h₂.2.1 c a)).trans
        (mul_add c (D₁ a) (D₂ a)).symm,
      fun a b => (congrArg₂ (· + ·) (h₁.2.2 a b) (h₂.2.2 a b)).trans
        ((add_add_add_comm _ _ _ _).trans
          (congrArg₂ (· + ·) (mul_add _ _ _).symm (mul_add _ _ _).symm))⟩
  zero_mem' :=
    ⟨fun _ _ => (add_zero 0).symm,
      fun c _ => (mul_zero c).symm,
      fun a b => ((add_zero 0).symm.trans
        (congrArg₂ (· + ·) (mul_zero (evalStalk S p a)).symm
          (mul_zero (evalStalk S p b)).symm))⟩
  smul_mem' c {D} h :=
    ⟨fun a b => (congrArg (c * ·) (h.1 a b)).trans (mul_add c (D a) (D b)),
      fun c' a => (congrArg (c * ·) (h.2.1 c' a)).trans (mul_left_comm c c' (D a)),
      fun a b => (congrArg (c * ·) (h.2.2 a b)).trans
        ((mul_add c _ _).trans
          (congrArg₂ (· + ·) (mul_left_comm c _ _) (mul_left_comm c _ _)))⟩

def subTangentModule (S : CVarietySpace) (Z : Set S.Carrier) (p : S.Carrier) :
    Submodule ℂ (tangentModule S p) where
  carrier := { D | ∀ g ∈ idealStalk S Z p, D.1 g = 0 }
  add_mem' h₁ h₂ g hg := (congrArg₂ (· + ·) (h₁ g hg) (h₂ g hg)).trans (add_zero 0)
  zero_mem' _ _ := rfl
  smul_mem' c _ h g hg := (congrArg (c * ·) (h g hg)).trans (mul_zero c)

abbrev NormalFiber (n : ℕ) (X Y : Set (ProjSpace n)) (p : X) : Type :=
  tangentModule (varietySpace n X) p ⧸
    subTangentModule (varietySpace n X) (subvarietySet X Y) p

abbrev NormalBundle (n : ℕ) (X Y : Set (ProjSpace n)) : Type :=
  Σ p : subvarietySet X Y, NormalFiber n X Y p.1

def zeroSection (n : ℕ) (X Y : Set (ProjSpace n)) : Set (NormalBundle n X Y) :=
  { w | w.2 = 0 }

structure LocalGenerator (n : ℕ) (X Y : Set (ProjSpace n)) where
  dom : Set X
  isOpen_dom : (varietySpace n X).topo.IsOpen dom
  gen : X → ℂ
  isReg_gen : (varietySpace n X).isReg dom gen
  vanish : ∀ q ∈ dom ∩ subvarietySet X Y, gen q = 0
  span_eq : ∀ (q : X) (hq : q ∈ dom), q ∈ subvarietySet X Y →
    idealStalk (varietySpace n X) (subvarietySet X Y) q =
      Ideal.span {mkStalk (varietySpace n X) isOpen_dom hq gen isReg_gen}

noncomputable def fiberCoord {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) (w : NormalBundle n X Y) (hw : w.1.1 ∈ L.dom) : ℂ :=
  let g := mkStalk (varietySpace n X) L.isOpen_dom hw L.gen L.isReg_gen
  have hg : g ∈ idealStalk (varietySpace n X) (subvarietySet X Y) w.1.1 :=
    ⟨L.dom, L.isOpen_dom, hw, L.gen, L.isReg_gen, L.vanish, rfl⟩
  Quotient.liftOn' w.2 (fun D => D.1 g) (fun D₁ D₂ h =>
    have hsub : D₁ - D₂ ∈ subTangentModule (varietySpace n X) (subvarietySet X Y) w.1.1 :=
      (Submodule.quotientRel_def _).mp h
    sub_eq_zero.mp (hsub g hg))

noncomputable def evalNormalPoly {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) (V : Set X)
    (P : Polynomial (regSubring (varietySpace n X) V))
    (w : NormalBundle n X Y) (hw : w.1.1 ∈ L.dom) : ℂ :=
  Polynomial.eval₂ (evalRegHom (varietySpace n X) V w.1.1) (fiberCoord L w hw) P

def normalBasicOpen {n : ℕ} {X Y : Set (ProjSpace n)}
    (L : LocalGenerator n X Y) (V : Set X)
    (P : Polynomial (regSubring (varietySpace n X) V)) : Set (NormalBundle n X Y) :=
  { w | w.1.1 ∈ V ∧ ∃ hw : w.1.1 ∈ L.dom, evalNormalPoly L V P w hw ≠ 0 }

abbrev normalZariski (n : ℕ) (X Y : Set (ProjSpace n)) :
    TopologicalSpace (NormalBundle n X Y) :=
  TopologicalSpace.generateFrom
    { B | ∃ (L : LocalGenerator n X Y) (V : Set X),
      V ⊆ L.dom ∧ (varietySpace n X).topo.IsOpen V ∧
      ∃ P : Polynomial (regSubring (varietySpace n X) V), B = normalBasicOpen L V P }

noncomputable def polyRes {S : CVarietySpace} {V₁ V₂ : Set S.Carrier} (h : V₂ ⊆ V₁) :
    Polynomial (regSubring S V₁) →+* Polynomial (regSubring S V₂) :=
  Polynomial.mapRingHom
    { toFun := fun f => ⟨f.1, S.isReg_mono V₁ V₂ f.1 h f.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

def isNormalReg {n : ℕ} (X Y : Set (ProjSpace n))
    (W : Set (NormalBundle n X Y)) (F : NormalBundle n X Y → ℂ) : Prop :=
  ∀ w ∈ W, ∀ L : LocalGenerator n X Y, w.1.1 ∈ L.dom →
    ∃ (V : Set X) (hsub : V ⊆ L.dom), (varietySpace n X).topo.IsOpen V ∧ w.1.1 ∈ V ∧
      ∃ W' : Set (NormalBundle n X Y), (normalZariski n X Y).IsOpen W' ∧ w ∈ W' ∧
        ∃ P Q : Polynomial (regSubring (varietySpace n X) V),
          ∀ w' ∈ W ∩ W', ∀ hw' : w'.1.1 ∈ V,
            evalNormalPoly L V Q w' (hsub hw') ≠ 0 ∧
            F w' = evalNormalPoly L V P w' (hsub hw') / evalNormalPoly L V Q w' (hsub hw')

noncomputable def normalBundleSpace (n : ℕ) (X Y : Set (ProjSpace n)) : CVarietySpace where
  Carrier := NormalBundle n X Y
  topo := normalZariski n X Y
  isReg := isNormalReg X Y
  isReg_const _ c _ _ L hwL :=
    ⟨L.dom, Set.Subset.rfl, L.isOpen_dom, hwL,
      Set.univ, (normalZariski n X Y).isOpen_univ, trivial,
      Polynomial.C ⟨fun _ => c, (varietySpace n X).isReg_const L.dom c⟩, 1,
      fun w' _ hw' =>
        have h1 : evalNormalPoly L L.dom 1 w' hw' = 1 := Polynomial.eval₂_one _ _
        have hc : evalNormalPoly L L.dom
            (Polynomial.C ⟨fun _ => c, (varietySpace n X).isReg_const L.dom c⟩) w' hw' = c :=
          Polynomial.eval₂_C _ _
        ⟨h1.symm ▸ one_ne_zero,
          (div_one c).symm.trans (congrArg₂ (· / ·) hc.symm h1.symm)⟩⟩
  isReg_add _ _ _ hF hG w hw L hwL :=
    let ⟨V₁, hV₁, ho₁, hw₁, W₁, hW₁, hm₁, P₁, Q₁, he₁⟩ := hF w hw L hwL
    let ⟨V₂, _, ho₂, hw₂, W₂, hW₂, hm₂, P₂, Q₂, he₂⟩ := hG w hw L hwL
    let V := V₁ ∩ V₂
    let p₁ := polyRes (S := varietySpace n X) (Set.inter_subset_left : V ⊆ V₁) P₁
    let q₁ := polyRes (S := varietySpace n X) (Set.inter_subset_left : V ⊆ V₁) Q₁
    let p₂ := polyRes (S := varietySpace n X) (Set.inter_subset_right : V ⊆ V₂) P₂
    let q₂ := polyRes (S := varietySpace n X) (Set.inter_subset_right : V ⊆ V₂) Q₂
    ⟨V, Set.inter_subset_left.trans hV₁,
      (varietySpace n X).topo.isOpen_inter V₁ V₂ ho₁ ho₂, ⟨hw₁, hw₂⟩,
      W₁ ∩ W₂, (normalZariski n X Y).isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hm₁, hm₂⟩,
      p₁ * q₂ + q₁ * p₂, q₁ * q₂,
      fun w' hw' hV' =>
        let hL' : w'.1.1 ∈ L.dom := hV₁ hV'.1
        let ev := Polynomial.eval₂RingHom (evalRegHom (varietySpace n X) V w'.1.1)
          (fiberCoord L w' hL')
        have eqp₁ : ev p₁ = evalNormalPoly L V₁ P₁ w' hL' := Polynomial.eval₂_map _ _ _
        have eqq₁ : ev q₁ = evalNormalPoly L V₁ Q₁ w' hL' := Polynomial.eval₂_map _ _ _
        have eqp₂ : ev p₂ = evalNormalPoly L V₂ P₂ w' hL' := Polynomial.eval₂_map _ _ _
        have eqq₂ : ev q₂ = evalNormalPoly L V₂ Q₂ w' hL' := Polynomial.eval₂_map _ _ _
        let ⟨hn₁, hv₁⟩ := he₁ w' ⟨hw'.1, hw'.2.1⟩ hV'.1
        let ⟨hn₂, hv₂⟩ := he₂ w' ⟨hw'.1, hw'.2.2⟩ hV'.2
        let hn₁' : ev q₁ ≠ 0 := eqq₁.symm ▸ hn₁
        let hn₂' : ev q₂ ≠ 0 := eqq₂.symm ▸ hn₂
        ⟨fun h0 => mul_ne_zero hn₁' hn₂' ((map_mul ev q₁ q₂).symm.trans h0),
          (congrArg₂ (· + ·) (hv₁.trans (congrArg₂ (· / ·) eqp₁.symm eqq₁.symm))
              (hv₂.trans (congrArg₂ (· / ·) eqp₂.symm eqq₂.symm))).trans
            ((div_add_div (ev p₁) (ev p₂) hn₁' hn₂').trans
              (congrArg₂ (· / ·)
                ((congrArg₂ (· + ·) (map_mul ev p₁ q₂).symm (map_mul ev q₁ p₂).symm).trans
                    (map_add ev (p₁ * q₂) (q₁ * p₂)).symm)
                (map_mul ev q₁ q₂).symm))⟩⟩
  isReg_neg _ _ hF w hw L hwL :=
    let ⟨V, hV, ho, hwV, W', hW', hm, P, Q, he⟩ := hF w hw L hwL
    ⟨V, hV, ho, hwV, W', hW', hm, -P, Q, fun w' hw' hV' =>
      let ⟨hn, hv⟩ := he w' hw' hV'
      ⟨hn, (congrArg Neg.neg hv).trans
        ((neg_div _ _).symm.trans (congrArg (· / _)
          (Polynomial.eval₂_neg (evalRegHom (varietySpace n X) V w'.1.1)
            (x := fiberCoord L w' (hV hV')) (p := P)).symm))⟩⟩
  isReg_mul _ _ _ hF hG w hw L hwL :=
    let ⟨V₁, hV₁, ho₁, hw₁, W₁, hW₁, hm₁, P₁, Q₁, he₁⟩ := hF w hw L hwL
    let ⟨V₂, _, ho₂, hw₂, W₂, hW₂, hm₂, P₂, Q₂, he₂⟩ := hG w hw L hwL
    let V := V₁ ∩ V₂
    let p₁ := polyRes (S := varietySpace n X) (Set.inter_subset_left : V ⊆ V₁) P₁
    let q₁ := polyRes (S := varietySpace n X) (Set.inter_subset_left : V ⊆ V₁) Q₁
    let p₂ := polyRes (S := varietySpace n X) (Set.inter_subset_right : V ⊆ V₂) P₂
    let q₂ := polyRes (S := varietySpace n X) (Set.inter_subset_right : V ⊆ V₂) Q₂
    ⟨V, Set.inter_subset_left.trans hV₁,
      (varietySpace n X).topo.isOpen_inter V₁ V₂ ho₁ ho₂, ⟨hw₁, hw₂⟩,
      W₁ ∩ W₂, (normalZariski n X Y).isOpen_inter W₁ W₂ hW₁ hW₂, ⟨hm₁, hm₂⟩,
      p₁ * p₂, q₁ * q₂,
      fun w' hw' hV' =>
        let hL' : w'.1.1 ∈ L.dom := hV₁ hV'.1
        let ev := Polynomial.eval₂RingHom (evalRegHom (varietySpace n X) V w'.1.1)
          (fiberCoord L w' hL')
        have eqp₁ : ev p₁ = evalNormalPoly L V₁ P₁ w' hL' := Polynomial.eval₂_map _ _ _
        have eqq₁ : ev q₁ = evalNormalPoly L V₁ Q₁ w' hL' := Polynomial.eval₂_map _ _ _
        have eqp₂ : ev p₂ = evalNormalPoly L V₂ P₂ w' hL' := Polynomial.eval₂_map _ _ _
        have eqq₂ : ev q₂ = evalNormalPoly L V₂ Q₂ w' hL' := Polynomial.eval₂_map _ _ _
        let ⟨hn₁, hv₁⟩ := he₁ w' ⟨hw'.1, hw'.2.1⟩ hV'.1
        let ⟨hn₂, hv₂⟩ := he₂ w' ⟨hw'.1, hw'.2.2⟩ hV'.2
        ⟨fun h0 =>
          mul_ne_zero (eqq₁.symm ▸ hn₁) (eqq₂.symm ▸ hn₂) ((map_mul ev q₁ q₂).symm.trans h0),
          (congrArg₂ (· * ·) (hv₁.trans (congrArg₂ (· / ·) eqp₁.symm eqq₁.symm))
              (hv₂.trans (congrArg₂ (· / ·) eqp₂.symm eqq₂.symm))).trans
            ((div_mul_div_comm (ev p₁) (ev q₁) (ev p₂) (ev q₂)).trans
              (congrArg₂ (· / ·) (map_mul ev p₁ p₂).symm (map_mul ev q₁ q₂).symm))⟩⟩
  isReg_mono _ _ _ hsub hF w hw L hwL :=
    let ⟨V, hV, ho, hwV, W', hW', hm, P, Q, he⟩ := hF w (hsub hw) L hwL
    ⟨V, hV, ho, hwV, W', hW', hm, P, Q, fun w' hw' hV' => he w' ⟨hsub hw'.1, hw'.2⟩ hV'⟩

def IsSmoothProjVariety (n d : ℕ) (X : Set (ProjSpace n)) : Prop :=
  d ≤ n ∧
  @IsClosed (ProjSpace n) (projZariski n) X ∧
  @IsIrreducible (ProjSpace n) (projZariski n) X ∧
  ∀ p ∈ X, ∀ i : Fin (n + 1), p ∈ stdChart n i →
    let x := toAffine n i p
    let Xaff := toAffine n i '' (X ∩ stdChart n i)
    ∃ f : Fin (n - d) → MvPolynomial (Fin n) ℂ,
      (∀ k : Fin (n - d), ∀ y ∈ Xaff, MvPolynomial.eval y (f k) = 0) ∧
      (∀ P : MvPolynomial (Fin n) ℂ, (∀ y ∈ Xaff, MvPolynomial.eval y P = 0) →
        ∃ Q : MvPolynomial (Fin n) ℂ,
          MvPolynomial.eval x Q ≠ 0 ∧ Q * P ∈ Ideal.span (Set.range f)) ∧
      LinearIndependent ℂ (fun (k : Fin (n - d)) (j : Fin n) =>
        MvPolynomial.eval x (MvPolynomial.pderiv j (f k)))

def IsSmoothDivisor (n d : ℕ) (X Y : Set (ProjSpace n)) : Prop :=
  1 ≤ d ∧ d ≤ n ∧ Y ⊆ X ∧
  @IsClosed (ProjSpace n) (projZariski n) Y ∧
  Y.Nonempty ∧
  ∀ p ∈ Y, ∀ i : Fin (n + 1), p ∈ stdChart n i →
    let x := toAffine n i p
    let Xaff := toAffine n i '' (X ∩ stdChart n i)
    let Yaff := toAffine n i '' (Y ∩ stdChart n i)
    ∃ (f : Fin (n - d) → MvPolynomial (Fin n) ℂ) (g : MvPolynomial (Fin n) ℂ),
      (∀ k : Fin (n - d), ∀ y ∈ Xaff, MvPolynomial.eval y (f k) = 0) ∧
      (∀ P : MvPolynomial (Fin n) ℂ, (∀ y ∈ Xaff, MvPolynomial.eval y P = 0) →
        ∃ Q : MvPolynomial (Fin n) ℂ,
          MvPolynomial.eval x Q ≠ 0 ∧ Q * P ∈ Ideal.span (Set.range f)) ∧
      (∀ y ∈ Yaff, MvPolynomial.eval y g = 0) ∧
      (∀ P : MvPolynomial (Fin n) ℂ, (∀ y ∈ Yaff, MvPolynomial.eval y P = 0) →
        ∃ Q : MvPolynomial (Fin n) ℂ,
          MvPolynomial.eval x Q ≠ 0 ∧ Q * P ∈ Ideal.span (insert g (Set.range f))) ∧
      LinearIndependent ℂ (Fin.snoc
        (fun (k : Fin (n - d)) (j : Fin n) =>
          MvPolynomial.eval x (MvPolynomial.pderiv j (f k)))
        (fun j : Fin n => MvPolynomial.eval x (MvPolynomial.pderiv j g)))

structure GlobalSectionOMultiple (n : ℕ) (X Y : Set (ProjSpace n)) (m : ℕ) where
  toMap : ∀ p : X,
    ((idealStalk (varietySpace n X) (subvarietySet X Y) p) ^ m :
      Ideal (regStalk (varietySpace n X) p)) →ₗ[regStalk (varietySpace n X) p]
      regStalk (varietySpace n X) p
  isLocalReg : ∀ (p : X) (V : Set X) (hV : (varietySpace n X).topo.IsOpen V), p ∈ V →
    ∀ (g : X → ℂ) (hg : (varietySpace n X).isReg V g)
      (hgm : ∀ (q : X) (hq : q ∈ V),
        mkStalk (varietySpace n X) hV hq g hg ∈
          (idealStalk (varietySpace n X) (subvarietySet X Y) q) ^ m),
      ∃ (V' : Set X) (hV' : V' ⊆ V) (ho' : (varietySpace n X).topo.IsOpen V'), p ∈ V' ∧
        ∃ (h : X → ℂ) (hh : (varietySpace n X).isReg V' h),
          ∀ (q : X) (hq' : q ∈ V'),
            toMap q ⟨mkStalk (varietySpace n X) hV (hV' hq') g hg, hgm q (hV' hq')⟩ =
              mkStalk (varietySpace n X) ho' hq' h hh

def IsClosedImmersion {n N : ℕ} (X : Set (ProjSpace n)) (φ : X → ProjSpace N) : Prop :=
  let S := varietySpace n X
  let T := varietySpace N (Set.range φ)
  let φ' : X → Set.range φ := fun p => ⟨φ p, p, rfl⟩
  Function.Injective φ ∧
  @IsClosed (ProjSpace N) (projZariski N) (Set.range φ) ∧
  @Topology.IsInducing X (ProjSpace N) S.topo (projZariski N) φ ∧
  (∀ (W : Set (Set.range φ)), T.topo.IsOpen W →
    ∀ h : Set.range φ → ℂ, T.isReg W h → S.isReg (φ' ⁻¹' W) (h ∘ φ')) ∧
  (∀ (p : X) (a : regStalk S p),
    ∃ (W : Set (Set.range φ)), T.topo.IsOpen W ∧ φ' p ∈ W ∧
      ∃ h : Set.range φ → ℂ, T.isReg W h ∧ a.1 = germOf S p (h ∘ φ'))

def IsVeryAmpleMultiple (n : ℕ) (X Y : Set (ProjSpace n)) (m : ℕ) : Prop :=
  let S := varietySpace n X
  ∃ (N : ℕ) (s : Fin (N + 1) → GlobalSectionOMultiple n X Y m) (φ : X → ProjSpace N),
    IsClosedImmersion X φ ∧
    ∀ p : X, ∃ (V : Set X) (hV : S.topo.IsOpen V) (hp : p ∈ V)
      (t : X → ℂ) (ht : S.isReg V t),
      idealStalk S (subvarietySet X Y) p = Ideal.span {mkStalk S hV hp t ht} ∧
      ∃ (htm : mkStalk S hV hp t ht ∈ idealStalk S (subvarietySet X Y) p)
        (hne : (fun j : Fin (N + 1) =>
          evalStalk S p ((s j).toMap p
            ⟨(mkStalk S hV hp t ht) ^ m, Ideal.pow_mem_pow htm m⟩)) ≠ 0),
        φ p = Projectivization.mk ℂ _ hne

def IsAmpleDivisor (n : ℕ) (X Y : Set (ProjSpace n)) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ IsVeryAmpleMultiple n X Y m

theorem main :
    ∀ (n d : ℕ), 1 ≤ d →
      ∀ X : Set (ProjSpace n), IsSmoothProjVariety n d X →
        ∃ Y : Set (ProjSpace n),
          IsSmoothDivisor n d X Y ∧
          IsAmpleDivisor n X Y ∧
          Nonempty (FormalCompletionIso
            (varietySpace n X) (subvarietySet X Y)
            (normalBundleSpace n X Y) (zeroSection n X Y)) := by
  sorry

end OMA.S_mo_383711
