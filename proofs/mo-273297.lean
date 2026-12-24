import OMAStatements.S_mo_273297
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.Algebra.Monoid

open OMA.S_mo_273297

noncomputable section
namespace Words

open FreeGroup
variable {A : Type}

lemma normal [DecidableEq A] (l : List (A × Bool)) (h : IsReduced l) :
    (FreeGroup.mk l).toWord = l :=
  h.red_iff_eq.mp reduce.red

lemma reduced [DecidableEq A] (x : FreeGroup A) : IsReduced x.toWord := by
  apply isReduced_iff_not_step.mpr
  intro l s
  have e := s.length
  have t := reduce.min (L₁ := x.toWord) (L₂ := l) (by rw [reduce_toWord]; exact s.to_red)
  rw [reduce_toWord] at t
  rw [t] at e
  omega

abbrev W (P : List (A × Bool) → Prop) (n : ℕ) :=
  {l : List (A × Bool) // l.length = n ∧ P l}

def asList [DecidableEq A] (n : ℕ) : freeWordsOfLen A n ≃ W (A := A) IsReduced n where
  toFun x := ⟨x.val.toWord, x.property, reduced _⟩
  invFun l := ⟨FreeGroup.mk l.val, by
    change (FreeGroup.mk l.val).toWord.length = n
    rw [normal _ l.property.2, l.property.1]⟩
  left_inv x := Subtype.ext mk_toWord
  right_inv l := Subtype.ext (normal _ l.property.2)

def empty (P : List (A × Bool) → Prop) (h : P []) : W P 0 ≃ Fin 1 where
  toFun _ := 0
  invFun _ := ⟨[], rfl, h⟩
  left_inv l := Subtype.ext (List.length_eq_zero_iff.mp l.property.1).symm
  right_inv _ := Subsingleton.elim _ _

abbrev T (a : A × Bool) := W (fun l => IsReduced (a :: l))

def splitWord (P : List (A × Bool) → Prop) (q : A × Bool → Prop)
    (h : ∀ b l, P (b :: l) ↔ q b ∧ IsReduced (b :: l)) (n : ℕ) :
    W P (n+1) ≃ Σ b : {b // q b}, T b.val n := by
  let f : (Σ b : {b // q b}, T b.val n) → W P (n+1) :=
    fun ⟨b,l⟩ => ⟨b.val :: l.val, congrArg Nat.succ l.property.1,
      (h _ _).mpr ⟨b.property, l.property.2⟩⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).symm
  · rintro ⟨⟨b,hb⟩,⟨l,hl⟩⟩ ⟨⟨c,hc⟩,⟨r,hr⟩⟩ e
    obtain ⟨rfl,rfl⟩ := List.cons.inj (show b :: l = c :: r from congrArg Subtype.val e)
    rfl
  · rintro ⟨_ | ⟨b,l⟩, hl, hp⟩
    · simp at hl
    obtain ⟨hb,hr⟩ := (h _ _).mp hp
    exact ⟨⟨⟨b,hb⟩, ⟨l, Nat.succ.inj hl, hr⟩⟩, rfl⟩

def pack {B : Type} {C : B → Type} {m n : ℕ}
    (e : B ≃ Fin m) (d : ∀ b, C b ≃ Fin n) : (Σ b, C b) ≃ Fin (m*n) :=
  (Equiv.sigmaCongrRight d).trans ((Equiv.sigmaEquivProd B (Fin n)).trans
    ((Equiv.prodCongr e (Equiv.refl _)).trans finProdFinEquiv))

variable [Fintype A] [DecidableEq A]

def tails (n : ℕ) (a : A × Bool) : T a n ≃ Fin ((2 * Fintype.card A - 1)^n) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero]
    exact empty _ IsReduced.singleton
  | succ n ih =>
    rw [pow_succ']
    refine (splitWord _ (fun b => b ≠ (a.1, !a.2)) ?_ n).trans
      (pack (Fintype.equivFinOfCardEq ?_) (fun b => ih b.val))
    · intro b l
      rw [isReduced_cons_cons]
      rcases a with ⟨x,u⟩
      rcases b with ⟨y,v⟩
      cases u <;> cases v <;> simp [eq_comm]
    · rw [Fintype.card_subtype_compl (fun b : A × Bool => b = (a.1, !a.2))]
      simp [Nat.mul_comm]

def count (n : ℕ) : freeWordsOfLen A (n+1) ≃
    Fin (2 * Fintype.card A * (2 * Fintype.card A - 1)^n) := by
  refine (asList _).trans ((splitWord _ (fun _ => True) (by simp) n).trans
    (pack (Fintype.equivFinOfCardEq ?_) (fun b => tails n b.val)))
  simp [Nat.mul_comm]

end Words

namespace Products

open scoped Classical

variable {X : PointedSpace}
abbrev J (X : PointedSpace) := (JamesSpace X).carrier
abbrev F (X : PointedSpace) := (GraevGroup X).carrier
abbrev Gen (X : PointedSpace) := {x : X.carrier // x ≠ X.pt}

def word (X : PointedSpace) : J X → List X.carrier :=
  Quotient.lift (jamesReduce X) (fun _ _ h => h)

lemma winj (X : PointedSpace) : Function.Injective (word X) := by
  intro a b
  induction a, b using Quotient.inductionOn₂
  exact fun h => Quotient.sound h

lemma wmul (a b : J X) : word X (jamesMul X a b) = word X a ++ word X b := by
  induction a, b using Quotient.inductionOn₂ with
  | _ a b =>
    change jamesReduce X (jamesRawAppend a b) = jamesReduce X a ++ jamesReduce X b
    simp [jamesReduce, jamesRawAppend, List.ofFn_fin_append]

lemma wone (X : PointedSpace) : word X (jamesOne X) = [] := by
  change jamesReduce X ⟨0, Fin.elim0⟩ = []
  simp [jamesReduce]

lemma winc (x : X.carrier) : word X (jamesIncl X x) = if x = X.pt then [] else [x] := by
  change jamesReduce X ⟨1, fun _ => x⟩ = _
  by_cases e : x = X.pt <;> simp [jamesReduce, List.ofFn_succ, e]

lemma jpt (X : PointedSpace) : jamesIncl X X.pt = jamesOne X := by
  apply winj
  simp [winc, wone]

lemma jind (P : J X → Prop) (h0 : P (jamesOne X))
    (hs : ∀ x a, P a → P (jamesMul X (jamesIncl X x) a)) (a : J X) : P a := by
  induction a using Quotient.inductionOn with
  | _ p =>
    rcases p with ⟨n,v⟩
    induction n with
    | zero =>
      have e : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact h0
    | succ n ih =>
      let b := Quotient.mk (jamesSetoid X) ⟨n, fun i => v i.succ⟩
      have e : Quotient.mk (jamesSetoid X) ⟨n+1,v⟩ =
          jamesMul X (jamesIncl X (v 0)) b := by
        apply winj X
        refine Eq.trans ?_ (wmul (jamesIncl X (v 0)) b).symm
        change jamesReduce X ⟨n+1,v⟩ = jamesReduce X ⟨1, fun _ => v 0⟩ ++
          jamesReduce X ⟨n, fun i => v i.succ⟩
        simp [jamesReduce, List.ofFn_succ, List.filter_cons]
        split <;> rfl
      rw [e]
      exact hs _ _ (ih _)

lemma jeq {M : Type} [Monoid M] {f g : J X → M}
    (hi : ∀ x, f (jamesIncl X x) = g (jamesIncl X x))
    (ho : f (jamesOne X) = g (jamesOne X))
    (hf : ∀ a b, f (jamesMul X a b) = f a * f b)
    (hg : ∀ a b, g (jamesMul X a b) = g a * g b) (a : J X) : f a = g a := by
  induction a using jind with
  | h0 => exact ho
  | hs x a h => rw [hf, hg, hi, h]

lemma cprod {Y M : Type} [TopologicalSpace Y] [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] {n : ℕ} (f : Fin n → Y → M) (h : ∀ i, Continuous (f i)) :
    Continuous (fun y => (List.ofFn (fun i => f i y)).prod) := by
  induction n with
  | zero => simp only [List.ofFn_zero, List.prod_nil]; exact continuous_const
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (h 0).mul (ih (fun i => f i.succ) (fun _ => h _))

lemma dropPt {M : Type} [Monoid M] (f : X.carrier → M) (h : f X.pt = 1)
    (p : JamesRaw X) :
    ((jamesReduce X p).map f).prod = ((List.ofFn p.2).map f).prod := by
  unfold jamesReduce
  induction List.ofFn p.2 with
  | nil => simp
  | cons x l ih =>
    by_cases e : x = X.pt <;> simp [e, h] at ih ⊢ <;> rw [ih]

lemma jamesUP (X : PointedSpace) (M : Type) [TopologicalSpace M] [Monoid M]
    [ContinuousMul M] (f : C(X.carrier, M)) (h : f X.pt = 1) :
    ∃! g : C(J X, M), (∀ x, g (jamesIncl X x) = f x) ∧ g (jamesOne X) = 1 ∧
      ∀ a b, g (jamesMul X a b) = g a * g b := by
  let g : C(J X, M) := ⟨fun a => ((word X a).map f).prod, by
    apply (isQuotientMap_quotient_mk' (s := jamesSetoid X)).continuous_iff.mpr
    apply continuous_sigma_iff.mpr
    intro n
    change Continuous (fun v : Fin n → X.carrier => ((jamesReduce X ⟨n,v⟩).map f).prod)
    simp only [dropPt f h, List.map_ofFn, Function.comp_def]
    exact cprod (Y := Fin n → X.carrier) (n := n) (fun i v => f (v i)) (fun i => f.continuous.comp (continuous_apply i))⟩
  have ge (a) : g a = ((word X a).map f).prod := rfl
  have gi (x) : g (jamesIncl X x) = f x := by
    by_cases e : x = X.pt <;> simp [ge, winc, e, h]
  have go : g (jamesOne X) = 1 := by simp [ge, wone]
  have gm (a b) : g (jamesMul X a b) = g a * g b := by simp [ge, wmul]
  refine ⟨g, ⟨gi, go, gm⟩, ?_⟩
  rintro k ⟨ki,ko,km⟩
  exact ContinuousMap.ext (jeq (f := k) (g := g) (fun x => (ki x).trans (gi x).symm)
    (ko.trans go.symm) km gm)

lemma ginj (X : PointedSpace) : Function.Injective (graevToFreeGroup X) := by
  intro a b
  induction a, b using Quotient.inductionOn₂
  exact fun h => Quotient.sound h

lemma gmul (a b : F X) : graevToFreeGroup X (graevMul X a b) =
    graevToFreeGroup X a * graevToFreeGroup X b := by
  induction a, b using Quotient.inductionOn₂ with
  | _ a b =>
    change graevEvalFree X (graevRawAppend a b) = graevEvalFree X a * graevEvalFree X b
    have e (p : GraevRaw X) :
        graevEvalFree X p = ((List.ofFn p.2).map (graevLetterEval X)).prod := by
      rw [List.map_ofFn]
      rfl
    simp only [e, graevRawAppend, List.ofFn_fin_append, List.map_append, List.prod_append]

lemma gone (X : PointedSpace) : graevToFreeGroup X (graevOne X) = 1 := by
  change graevEvalFree X ⟨0, Fin.elim0⟩ = 1
  simp [graevEvalFree]

lemma ginc (x : X.carrier) :
    graevToFreeGroup X (graevIncl X x) = graevLetterEval X (x,true) := by
  change graevEvalFree X ⟨1, fun _ => (x,true)⟩ = _
  simp [graevEvalFree, List.ofFn_succ]

lemma gen (x : Gen X) :
    graevToFreeGroup X (graevIncl X x.val) = FreeGroup.of x := by
  rw [ginc]
  simp [graevLetterEval, x.property]
  rfl

lemma gpt (X : PointedSpace) : graevIncl X X.pt = graevOne X := by
  apply ginj
  simp [gone, ginc, graevLetterEval]

lemma revList {B : Type} {n : ℕ} (f : Fin n → B) :
    List.ofFn (fun i => f i.rev) = (List.ofFn f).reverse := by
  apply List.ext_getElem
  · simp
  intro i hi hj
  rw [List.getElem_reverse]
  simp [Fin.rev, Nat.sub_sub, Nat.add_comm]

lemma ginv (a : F X) :
    graevToFreeGroup X (graevInv X a) = (graevToFreeGroup X a)⁻¹ := by
  induction a using Quotient.inductionOn with
  | _ p =>
    change graevEvalFree X (graevRawInv p) = (graevEvalFree X p)⁻¹
    have e (l : X.carrier × Bool) :
        graevLetterEval X (l.1, !l.2) = (graevLetterEval X l)⁻¹ := by
      rcases l with ⟨x,b⟩
      by_cases h : x = X.pt
      · simp [graevLetterEval, h]
      · simp only [graevLetterEval, dif_neg h]
        cases b <;> rfl
    simp only [graevEvalFree, graevRawInv, e, List.prod_inv_reverse, List.map_ofFn]
    exact congrArg List.prod (revList (fun i => (graevLetterEval X (p.2 i))⁻¹))

lemma cinv (X : PointedSpace) : Continuous (graevInv X) := by
  apply (isQuotientMap_quotient_mk' (s := graevSetoid X)).continuous_iff.mpr
  apply continuous_sigma_iff.mpr
  intro n
  have hn : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
  have hc (i : Fin n) : Continuous (fun v : Fin n → X.carrier × Bool => v i.rev) :=
    continuous_apply _
  exact continuous_quotient_mk'.comp ((continuous_sigmaMk (i := n)).comp
    (continuous_pi fun i : Fin n => (hc i).fst.prodMk
      (hn.comp (hc i).snd)))

lemma generate (P : F X → Prop) (ho : P (graevOne X))
    (hi : ∀ x, P (graevIncl X x)) (hv : ∀ a, P a → P (graevInv X a))
    (hm : ∀ a b, P a → P b → P (graevMul X a b)) (w : FreeGroup (Gen X)) :
    ∃ a, graevToFreeGroup X a = w ∧ P a := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨_, gone X, ho⟩
  | of x => exact ⟨_, gen x, hi _⟩
  | inv_of x ih =>
    obtain ⟨a,ha,pa⟩ := ih
    exact ⟨_, (ginv a).trans (congrArg Inv.inv ha), hv _ pa⟩
  | mul x y hx hy =>
    obtain ⟨a,ha,pa⟩ := hx
    obtain ⟨b,hb,pb⟩ := hy
    exact ⟨_, (gmul a b).trans (congrArg₂ (· * ·) ha hb), hm _ _ pa pb⟩

lemma gbij (X : PointedSpace) : Function.Bijective (graevToFreeGroup X) := by
  refine ⟨ginj X, fun w => ?_⟩
  obtain ⟨a,ha,_⟩ := generate (X := X) (fun _ => True) trivial (fun _ => trivial)
    (fun _ _ => trivial) (fun _ _ _ _ => trivial) w
  exact ⟨a,ha⟩

lemma leftInv (a : F X) : graevMul X (graevInv X a) a = graevOne X := by
  apply ginj
  simp [gmul, ginv, gone]

lemma graevUP (X : PointedSpace) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (f : C(X.carrier, G)) (h : f X.pt = 1) :
    ∃! g : C(F X, G), (∀ x, g (graevIncl X x) = f x) ∧ g (graevOne X) = 1 ∧
      ∀ a b, g (graevMul X a b) = g a * g b := by
  let L := FreeGroup.lift (fun x : Gen X => f x.val)
  have he (x : X.carrier) (b : Bool) :
      L (graevLetterEval X (x,b)) = if b then f x else (f x)⁻¹ := by
    by_cases e : x = X.pt
    · simp [graevLetterEval, e, h]
    simp only [graevLetterEval, dif_neg e]
    cases b
    · change L (FreeGroup.of (⟨x,e⟩ : Gen X))⁻¹ = (f x)⁻¹
      rw [map_inv]
      simp [L]
    · change L (FreeGroup.of (⟨x,e⟩ : Gen X)) = f x
      simp [L]
  have hc : Continuous (fun l : X.carrier × Bool => L (graevLetterEval X l)) := by
    apply continuous_prod_of_discrete_right.mpr
    intro b
    cases b
    · simp only [he, Bool.false_eq_true, if_false]
      exact f.continuous.inv
    · simp only [he, if_true]
      exact f.continuous
  let g : C(F X, G) := ⟨fun a => L (graevToFreeGroup X a), by
    apply (isQuotientMap_quotient_mk' (s := graevSetoid X)).continuous_iff.mpr
    apply continuous_sigma_iff.mpr
    intro n
    change Continuous (fun v : Fin n → X.carrier × Bool => L (graevEvalFree X ⟨n,v⟩))
    simp only [graevEvalFree, map_list_prod, List.map_ofFn, Function.comp_def]
    exact cprod (Y := Fin n → X.carrier × Bool) (n := n)
      (fun i v => L (graevLetterEval X (v i))) (fun i => hc.comp (continuous_apply i))⟩
  have ge (a) : g a = L (graevToFreeGroup X a) := rfl
  have gi (x) : g (graevIncl X x) = f x := by simp [ge, ginc, he]
  have go : g (graevOne X) = 1 := by simp [ge, gone]
  have gm (a b) : g (graevMul X a b) = g a * g b := by simp [ge, gmul]
  refine ⟨g, ⟨gi, go, gm⟩, ?_⟩
  rintro k ⟨ki,ko,km⟩
  apply ContinuousMap.ext
  intro a
  obtain ⟨b,hb,pb⟩ := generate (X := X) (fun b => k b = g b) (ko.trans go.symm)
    (fun x => (ki x).trans (gi x).symm)
    (fun b hb => by
      apply mul_right_cancel (b := g b)
      rw [← gm, ← hb, ← km, leftInv, ko, go])
    (fun b c hb hc => by rw [km, gm, hb, hc]) (graevToFreeGroup X a)
  exact (ginj X hb) ▸ pb

lemma posEval (a : J X) : graevToFreeGroup X (jamesToGraev X a) =
    ((word X a).map (fun x => graevLetterEval X (x,true))).prod := by
  induction a using Quotient.inductionOn with
  | _ p =>
    change graevEvalFree X ⟨p.1, fun i => (p.2 i,true)⟩ =
      ((jamesReduce X p).map (fun x => graevLetterEval X (x,true))).prod
    rw [dropPt (X := X) _ (by simp [graevLetterEval]), List.map_ofFn]
    rfl

lemma posMul (a b : J X) :
    jamesToGraev X (jamesMul X a b) = graevMul X (jamesToGraev X a) (jamesToGraev X b) := by
  apply ginj
  simp only [gmul, posEval, wmul, List.map_append, List.prod_append]

def forget (X : PointedSpace) : FreeGroup (Gen X) →* FreeGroup X.carrier :=
  FreeGroup.lift (fun x => FreeGroup.of x.val)

lemma posWord (a : J X) : (forget X (graevToFreeGroup X (jamesToGraev X a))).toWord =
    (word X a).map (fun x => (x,true)) := by
  have e : forget X (graevToFreeGroup X (jamesToGraev X a)) =
      FreeGroup.mk ((word X a).map (fun x => (x,true))) := by
    induction a using jind with
    | h0 =>
      rw [wone, posEval, wone, List.map_nil, List.prod_nil, map_one]
      rfl
    | hs x a ih =>
      rw [posMul, gmul, map_mul, ih, wmul, List.map_append, ← FreeGroup.mul_mk]
      change forget X (graevToFreeGroup X (graevIncl X x)) * _ = _
      rw [winc]
      split
      · subst x
        rw [gpt, gone, map_one]
        rfl
      · rename_i h
        rw [gen (⟨x,h⟩ : Gen X)]
        simp only [forget, FreeGroup.lift_apply_of]
        rfl
  rw [e]
  apply Words.normal
  induction word X a with
  | nil => exact FreeGroup.IsReduced.nil
  | cons x l ih =>
    cases l with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons y l => exact FreeGroup.isReduced_cons_cons.mpr ⟨fun _ => rfl, ih⟩

lemma posInj (X : PointedSpace) : Function.Injective (jamesToGraev X) := by
  intro a b h
  have e := posWord a
  rw [h, posWord] at e
  apply winj
  simpa [List.map_map, Function.comp_def] using (congrArg (List.map Prod.fst) e).symm

lemma posOne (X : PointedSpace) : jamesToGraev X (jamesOne X) = graevOne X := by
  apply ginj
  simp [posEval, wone, gone]

lemma factor (X : PointedSpace) (G : Type) [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] (f : C(J X,G)) (h : f (jamesOne X) = 1)
    (m : ∀ a b, f (jamesMul X a b) = f a * f b) :
    ∃! g : C(F X,G), (∀ a, g (jamesToGraev X a) = f a) ∧ g (graevOne X) = 1 ∧
      ∀ a b, g (graevMul X a b) = g a * g b := by
  obtain ⟨g, ⟨gi, go, gm⟩, gu⟩ := graevUP X G (f.comp (jamesIncl X))
    (by change f (jamesIncl X X.pt) = 1; rw [jpt, h])
  refine ⟨g, ⟨?_, go, gm⟩, ?_⟩
  · exact jeq (f := fun a => g (jamesToGraev X a)) (g := f) gi
      (by rw [posOne, go, h])
      (fun a b => by rw [posMul, gm]) m
  · rintro k ⟨ki,ko,km⟩
    exact gu k ⟨fun x => ki (jamesIncl X x), ko, km⟩

lemma filtZero (X : PointedSpace) : graevFiltration X 0 = {graevOne X} := by
  ext a
  constructor
  · rintro ⟨n,v,hn,rfl⟩
    obtain rfl := Nat.eq_zero_of_le_zero hn
    have e : v = Fin.elim0 := Subsingleton.elim _ _
    subst v
    rfl
  · rintro (rfl : a = graevOne X)
    exact ⟨0, Fin.elim0, le_rfl, rfl⟩

lemma filtOne (X : PointedSpace) : graevFiltration X 1 =
    Set.range (graevIncl X) ∪ Set.range (fun x => graevInv X (graevIncl X x)) := by
  ext a
  constructor
  · rintro ⟨n,v,hn,rfl⟩
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · have e : v = Fin.elim0 := Subsingleton.elim _ _
      subst v
      exact Or.inl ⟨_, gpt X⟩
    · obtain ⟨x,b,h⟩ : ∃ x b, v = fun _ => (x,b) :=
        ⟨(v 0).1, (v 0).2, funext fun i => congrArg v (Subsingleton.elim i 0)⟩
      subst v
      cases b
      · exact Or.inr ⟨x, rfl⟩
      · exact Or.inl ⟨x, rfl⟩
  · rintro (⟨x,rfl⟩ | ⟨x,rfl⟩)
    · exact ⟨1, fun _ => (x,true), le_rfl, rfl⟩
    · exact ⟨1, fun _ => (x,false), le_rfl, rfl⟩

lemma filtAll (X : PointedSpace) : (⋃ m, graevFiltration X m) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro a
  induction a using Quotient.inductionOn with
  | _ p => exact Set.mem_iUnion.mpr ⟨p.1, p.1, p.2, le_rfl, rfl⟩

lemma boolWord (a : J sphere0) :
    word sphere0 a = List.replicate (word sphere0 a).length true := by
  apply List.eq_replicate_length.mpr
  induction a using Quotient.inductionOn with
  | _ p =>
    change ∀ x ∈ jamesReduce sphere0 p, x = true
    intro x hx
    have h : x ≠ sphere0.pt := of_decide_eq_true (List.mem_filter.mp hx).2
    change (x : Bool) ≠ false at h
    exact Bool.eq_true_of_not_eq_false h

def boolJ : J sphere0 ≃ ℕ := by
  refine Equiv.ofBijective (fun a => (word sphere0 a).length) ⟨?_, ?_⟩
  · intro a b h
    exact winj _ ((boolWord a).trans ((congrArg (fun n => List.replicate n true) h).trans
      (boolWord b).symm))
  · intro n
    change ∃ a : J sphere0, (word sphere0 a).length = n
    induction n with
    | zero => exact ⟨jamesOne sphere0, by rw [wone]; rfl⟩
    | succ n ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨jamesMul sphere0 (jamesIncl sphere0 true) a, ?_⟩
      have ne : (true : sphere0.carrier) ≠ sphere0.pt := (by change true ≠ false; decide)
      erw [wmul, winc, if_neg ne, List.length_append, ha, Nat.add_comm]
      rfl

def boolGen : Gen sphere0 ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨true, (by change true ≠ false; decide)⟩
  left_inv x := by
    apply Subtype.ext
    exact (Bool.eq_true_of_not_eq_false x.property).symm
  right_inv _ := rfl

def boolF : F sphere0 ≃ ℤ :=
  (Equiv.ofBijective _ (gbij sphere0)).trans
    ((FreeGroup.freeGroupCongr boolGen).toEquiv.trans FreeGroup.freeGroupUnitEquivInt)

lemma obstruction : graevInv sphere0 (graevIncl sphere0 true) ∉
    Set.range (jamesToGraev sphere0) := by
  rintro ⟨a,ha⟩
  have e := posWord a
  let t : Gen sphere0 := ⟨true, (by change true ≠ false; decide)⟩
  rw [ha, ginv] at e
  change (forget sphere0 (graevToFreeGroup sphere0 (graevIncl sphere0 t.val))⁻¹).toWord = _ at e
  rw [gen t, map_inv, forget, FreeGroup.lift_apply_of] at e
  have h : ((FreeGroup.of t.val)⁻¹).toWord = [(t.val,false)] := by
    exact Words.normal [(t.val,false)] FreeGroup.IsReduced.singleton
  rw [h] at e
  cases he : word sphere0 a <;> simp [he] at e

end Products

namespace Milnor

open scoped Classical
variable {K : PointedSimpSet} {G : SimpGroup}

def inc (K : PointedSimpSet) (n : ℕ) (x : K.obj n) : (milnorFK K).obj n :=
  if h : x = K.pt n then 1 else FreeGroup.of (⟨x,h⟩ : {x // x ≠ K.pt n})

lemma base (K : PointedSimpSet) (n : ℕ) : inc K n (K.pt n) = 1 := by
  simp [inc]

lemma nonbase {n : ℕ} (x : K.obj n) (e : x ≠ K.pt n) :
    inc K n x = FreeGroup.of (⟨x,e⟩ : {x // x ≠ K.pt n}) := by
  unfold inc
  exact dif_neg e

lemma natural (K : PointedSimpSet) {m n : ℕ}
    (f : Fin (m+1) →o Fin (n+1)) (x : K.obj n) :
    inc K m (K.map f x) = (milnorFK K).map f (inc K n x) := by
  by_cases e : x = K.pt n
  · rw [e, K.map_pt, base, base, map_one]
  rw [nonbase x e]
  change _ = FreeGroup.lift (fun y : {y // y ≠ K.pt n} => inc K m (K.map f y.val))
    (FreeGroup.of ⟨x,e⟩)
  rw [FreeGroup.lift_apply_of]

def liftAt (p : PointedSimpHom K G) (n : ℕ) : (milnorFK K).obj n →* G.obj n :=
  FreeGroup.lift (fun x : {x // x ≠ K.pt n} => p.app n x.val)

lemma beta (p : PointedSimpHom K G) (n : ℕ) (x : K.obj n) :
    liftAt p n (inc K n x) = p.app n x := by
  by_cases e : x = K.pt n
  · rw [e, base, map_one, p.map_pt]
  rw [nonbase x e]
  unfold liftAt
  erw [FreeGroup.lift_apply_of]

lemma uniq {n : ℕ} {B : Type} [Group B] (u v : (milnorFK K).obj n →* B)
    (h : ∀ x, u (inc K n x) = v (inc K n x)) : u = v := by
  apply MonoidHom.ext
  intro x
  change FreeGroup {x // x ≠ K.pt n} at x
  induction x using FreeGroup.induction_on with
  | C1 => erw [map_one, map_one]
  | of a =>
    have e := h a.val
    rw [nonbase _ a.property] at e
    exact e
  | inv_of a ih => erw [map_inv, map_inv, ih]
  | mul a b ha hb => erw [map_mul, map_mul, ha, hb]

def extend (p : PointedSimpHom K G) : SimpGroupHom (milnorFK K) G where
  app := liftAt p
  natural := by
    intro m n f x
    have e : (liftAt p m).comp ((milnorFK K).map f) = (G.map f).comp (liftAt p n) := by
      apply uniq
      intro y
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, ← natural, beta, beta, p.natural]
    exact DFunLike.congr_fun e x

def restrict (p : SimpGroupHom (milnorFK K) G) : PointedSimpHom K G where
  app n x := p.app n (inc K n x)
  map_pt n := by rw [base, map_one]
  natural f x := by rw [natural, p.natural]

def adj (K : PointedSimpSet) (G : SimpGroup) :
    PointedSimpHom K G ≃ SimpGroupHom (milnorFK K) G where
  toFun := extend
  invFun := restrict
  left_inv p := by
    have e : (restrict (extend p)).app = p.app := funext fun n => funext (beta p n)
    generalize restrict (extend p) = q at e ⊢
    cases p
    cases q
    simp only [PointedSimpHom.mk.injEq]
    exact e
  right_inv p := by
    have e : (extend (restrict p)).app = p.app := by
      funext n
      exact uniq _ _ (beta (restrict p) n)
    generalize extend (restrict p) = q at e ⊢
    cases p
    cases q
    simp only [SimpGroupHom.mk.injEq]
    exact e

end Milnor

open Products

theorem OMA.solution : type_of% @OMA.S_mo_273297.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ⟨⟨boolJ⟩, ⟨boolF⟩, obstruction⟩, fun K G => ⟨Milnor.adj K G⟩⟩
  · intro X
    refine ⟨?_, ?_, ?_, jamesUP X⟩
    · intro a b c
      apply winj
      simp [wmul]
    · intro a
      apply winj
      simp [wmul, wone]
    · intro a
      apply winj
      simp [wmul, wone]
  · intro X
    refine ⟨?_, ?_, ?_, leftInv, ?_, cinv X, gbij X, gmul, graevUP X⟩
    · intro a b c
      apply ginj
      simp [gmul, mul_assoc]
    · intro a
      apply ginj
      simp [gmul, gone]
    · intro a
      apply ginj
      simp [gmul, gone]
    · intro a
      apply ginj
      simp [gmul, ginv, gone]
  · intro X
    exact ⟨fun _ => rfl, posOne X, posMul, posInj X, factor X⟩
  · intro X
    refine ⟨?_, filtAll X, filtZero X, filtOne X, ?_, ?_⟩
    · rintro m n h a ⟨k,v,hk,rfl⟩
      exact ⟨k,v,hk.trans h,rfl⟩
    · rintro m a ⟨k,v,hk,rfl⟩
      exact ⟨k, (graevRawInv (X := X) ⟨k,v⟩).2, hk, rfl⟩
    · rintro m n a ⟨i,u,hi,rfl⟩ b ⟨j,v,hj,rfl⟩
      exact ⟨i+j, Fin.append u v, Nat.add_le_add hi hj, rfl⟩
  · intro A _ _
    refine ⟨⟨(Words.asList 0).trans (Words.empty _ FreeGroup.IsReduced.nil)⟩, ?_⟩
    rintro (_ | k) h
    · omega
    · exact ⟨Words.count k⟩

end
