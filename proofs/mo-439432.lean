import OMAStatements.S_mo_439432

/-! # Proof of `OMA.disproof` for MO 439432 -/

namespace MO439432Proof

open FirstOrder FirstOrder.Language OMA.S_mo_439432

/-! ## Section 1: Term and bounded-formula combinators in `L_in` -/

private abbrev lift1 {L : FirstOrder.Language} {α : Type*} {k : ℕ}
    (t : L.Term (α ⊕ Fin k)) : L.Term (α ⊕ Fin (k + 1)) :=
  t.liftAt 1 k

private abbrev bvar {L : FirstOrder.Language} {α : Type*} {k : ℕ}
    (i : Fin k) : L.Term (α ⊕ Fin k) :=
  Term.var (Sum.inr i)

private abbrev fvar {L : FirstOrder.Language} {α : Type*} {k : ℕ}
    (a : α) : L.Term (α ⊕ Fin k) :=
  Term.var (Sum.inl a)

private def memBF {α : Type*} {k : ℕ}
    (t₁ t₂ : L_in.Term (α ⊕ Fin k)) : L_in.BoundedFormula α k :=
  BoundedFormula.rel (L := L_in) (l := 2) () ![t₁, t₂]

private lemma realize_lift1 {L : FirstOrder.Language} {α : Type*} {k : ℕ}
    {C : Type*} [L.Structure C] (t : L.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) (a : C) :
    (lift1 t).realize (Sum.elim v (Fin.snoc xs a)) = t.realize (Sum.elim v xs) := by
  rw [lift1, Term.realize_liftAt]
  congr 1
  funext s
  cases s with
  | inl x => rfl
  | inr i =>
    simp only [Function.comp_apply, Sum.map_inr, i.isLt, ↓reduceIte, Sum.elim_inr]
    change Fin.snoc (α := fun _ => C) xs a i.castSucc = xs i
    exact Fin.snoc_castSucc (α := fun _ => C) a xs i

private lemma realize_bvar_last {L : FirstOrder.Language} {α : Type*} {k : ℕ}
    {C : Type*} [L.Structure C] (v : α → C) (xs : Fin k → C) (a : C) :
    (bvar (L := L) (Fin.last k)).realize (Sum.elim v (Fin.snoc xs a)) = a := by
  simp [bvar]

private lemma fin_snoc_0 {C : Type*} (xs : Fin 0 → C) (a : C) :
    Fin.snoc (α := fun _ => C) xs a 0 = a :=
  Fin.snoc_last (α := fun _ => C) a xs
private lemma fin_snoc_1 {C : Type*} (xs : Fin 1 → C) (a : C) :
    Fin.snoc (α := fun _ => C) xs a 1 = a :=
  Fin.snoc_last (α := fun _ => C) a xs
private lemma fin_snoc_2 {C : Type*} (xs : Fin 2 → C) (a : C) :
    Fin.snoc (α := fun _ => C) xs a 2 = a :=
  Fin.snoc_last (α := fun _ => C) a xs
private lemma fin_snoc_3 {C : Type*} (xs : Fin 3 → C) (a : C) :
    Fin.snoc (α := fun _ => C) xs a 3 = a :=
  Fin.snoc_last (α := fun _ => C) a xs
private lemma fin_snoc_4 {C : Type*} (xs : Fin 4 → C) (a : C) :
    Fin.snoc (α := fun _ => C) xs a 4 = a :=
  Fin.snoc_last (α := fun _ => C) a xs
private lemma fin_snoc_5 {C : Type*} (xs : Fin 5 → C) (a : C) :
    Fin.snoc (α := fun _ => C) xs a 5 = a :=
  Fin.snoc_last (α := fun _ => C) a xs

private lemma realize_memBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    {t₁ t₂ : L_in.Term (α ⊕ Fin k)} {v : α → C} {xs : Fin k → C} :
    (memBF t₁ t₂).Realize v xs ↔
      memRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [memBF, memRel, BoundedFormula.Realize]
  apply iff_of_eq
  congr 1
  funext i
  fin_cases i <;> rfl

private lemma realize_isSetBounded {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (t : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isSetBounded t).Realize v xs ↔ IsSet C (t.realize (Sum.elim v xs)) := by
  simp only [isSetBounded, BoundedFormula.realize_ex, IsSet]
  refine exists_congr fun Y => ?_
  have h := realize_memBF (C := C) (t₁ := lift1 t) (t₂ := bvar (Fin.last k))
    (v := v) (xs := Fin.snoc xs Y)
  rw [realize_lift1, realize_bvar_last] at h
  exact h

private lemma term_realize_setUniverse {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (t : L_in.Term (α ⊕ Fin k)) (v : α → SetUniverse C) (xs : Fin k → SetUniverse C) :
    t.realize (Sum.elim (fun a => (v a).1) (fun i => (xs i).1)) =
      (t.realize (Sum.elim v xs)).1 := by
  cases t with
  | var s =>
    cases s <;> rfl
  | func f _ => exact Empty.elim f

private lemma realize_relativizeToSets_bounded {α : Type*} {C : Type*} [L_in.Structure C] :
    ∀ {k : ℕ} (φ : L_in.BoundedFormula α k) (v : α → SetUniverse C) (xs : Fin k → SetUniverse C),
      (relativizeToSets φ).Realize (fun a => (v a).1) (fun i => (xs i).1) ↔ φ.Realize v xs
  | _, .falsum, _, _ => Iff.rfl
  | _, .equal t₁ t₂, v, xs => by
    simp only [relativizeToSets, BoundedFormula.Realize, term_realize_setUniverse]
    exact Subtype.ext_iff.symm
  | _, .rel R ts, v, xs => by
    rename_i l
    match l, R with
    | 2, () =>
      simp only [relativizeToSets, BoundedFormula.Realize]
      have h0 := term_realize_setUniverse (ts 0) v xs
      have h1 := term_realize_setUniverse (ts 1) v xs
      change Structure.RelMap (L := L_in) (n := 2) ()
          (fun i => (ts i).realize (Sum.elim (fun a => (v a).1) (fun i => (xs i).1))) ↔
        Structure.RelMap (L := L_in) (n := 2) ()
          ![(Term.realize (Sum.elim v xs) (ts 0)).1, (Term.realize (Sum.elim v xs) (ts 1)).1]
      apply iff_of_eq
      congr 1
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
  | _, .imp φ ψ, v, xs => by
    simp only [relativizeToSets, BoundedFormula.realize_imp,
      realize_relativizeToSets_bounded φ, realize_relativizeToSets_bounded ψ]
  | k, .all φ, v, xs => by
    simp only [relativizeToSets, BoundedFormula.realize_all, BoundedFormula.realize_imp,
      realize_isSetBounded]
    constructor
    · intro h a
      have ha : (relativizeToSets φ).Realize (fun x => (v x).1)
          (Fin.snoc (fun i => (xs i).1) a.1) := by
        apply h a.1
        simpa [Term.realize] using a.2
      have hsnoc : Fin.snoc (fun i => (xs i).1) a.1 =
          fun i => Subtype.val (Fin.snoc (α := fun _ => SetUniverse C) xs a i) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [Fin.snoc_last]
        · intro j; simp [Fin.snoc_castSucc]
      rw [hsnoc] at ha
      exact (realize_relativizeToSets_bounded φ v (Fin.snoc xs a)).mp ha
    · intro h a ha
      have hha : IsSet C a := by simpa [Term.realize] using ha
      let a' : SetUniverse C := ⟨a, hha⟩
      have hsnoc : Fin.snoc (fun i => (xs i).1) a =
          fun i => Subtype.val (Fin.snoc (α := fun _ => SetUniverse C) xs a' i) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [Fin.snoc_last (α := fun _ => C), Fin.snoc_last (α := fun _ => SetUniverse C)]
        · intro j; simp [Fin.snoc_castSucc]
      rw [hsnoc]
      exact (realize_relativizeToSets_bounded φ v (Fin.snoc xs a')).mpr (h a')

private lemma realize_relativizeToSets {C : Type*} [L_in.Structure C] {n : ℕ}
    (φ : L_in.Formula (Fin (n + 1))) (y : SetUniverse C) (params : Fin n → SetUniverse C) :
    Formula.Realize (relativizeToSets φ) (Fin.cons y.1 (fun i => (params i).1)) ↔
      φ.Realize (Fin.cons y params) := by
  have hcons : Fin.cons y.1 (fun i => (params i).1) =
      fun i => Subtype.val (Fin.cons (α := fun _ => SetUniverse C) y params i) := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  change (relativizeToSets φ).Realize (Fin.cons y.1 (fun i => (params i).1)) default ↔
    BoundedFormula.Realize φ (Fin.cons y params) default
  rw [hcons]
  have h0 : (default : Fin 0 → C) =
      fun i => Subtype.val ((default : Fin 0 → SetUniverse C) i) := by
    funext i; exact Fin.elim0 i
  rw [h0]
  exact realize_relativizeToSets_bounded φ (Fin.cons y params) default

/-! ## Section 2: First-order axiomatization of `ModelsNBG` -/

private def isEmptyBF {α : Type*} {k : ℕ} (t : L_in.Term (α ⊕ Fin k)) :
    L_in.BoundedFormula α k :=
  (memBF (bvar (Fin.last k)) (lift1 t)).not.all

private lemma realize_isEmptyBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (t : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isEmptyBF t).Realize v xs ↔ ∀ z : C, ¬ memRel z (t.realize (Sum.elim v xs)) := by
  simp [isEmptyBF, realize_memBF, realize_lift1]

private def isSingleBF {α : Type*} {k : ℕ}
    (s a : L_in.Term (α ⊕ Fin k)) : L_in.BoundedFormula α k :=
  ((memBF (bvar (Fin.last k)) (lift1 s)).iff
    (Term.bdEqual (bvar (Fin.last k)) (lift1 a))).all

private lemma realize_isSingleBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (s a : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isSingleBF s a).Realize v xs ↔
      ∀ z : C, memRel z (s.realize (Sum.elim v xs)) ↔ z = a.realize (Sum.elim v xs) := by
  simp [isSingleBF, realize_memBF, realize_lift1]

private def isUPairBF {α : Type*} {k : ℕ}
    (p a b : L_in.Term (α ⊕ Fin k)) : L_in.BoundedFormula α k :=
  ((memBF (bvar (Fin.last k)) (lift1 p)).iff
    ((Term.bdEqual (bvar (Fin.last k)) (lift1 a)) ⊔
     (Term.bdEqual (bvar (Fin.last k)) (lift1 b)))).all

private lemma realize_isUPairBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (p a b : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isUPairBF p a b).Realize v xs ↔
      ∀ z : C, memRel z (p.realize (Sum.elim v xs)) ↔
        z = a.realize (Sum.elim v xs) ∨ z = b.realize (Sum.elim v xs) := by
  simp [isUPairBF, realize_memBF, realize_lift1]

private def isSuccBF {α : Type*} {k : ℕ}
    (s x : L_in.Term (α ⊕ Fin k)) : L_in.BoundedFormula α k :=
  ((memBF (bvar (Fin.last k)) (lift1 s)).iff
    ((Term.bdEqual (bvar (Fin.last k)) (lift1 x)) ⊔
     (memBF (bvar (Fin.last k)) (lift1 x)))).all

private lemma realize_isSuccBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (s x : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isSuccBF s x).Realize v xs ↔
      ∀ z : C, memRel z (s.realize (Sum.elim v xs)) ↔
        z = x.realize (Sum.elim v xs) ∨ memRel z (x.realize (Sum.elim v xs)) := by
  simp [isSuccBF, realize_memBF, realize_lift1]

private def isKPairBF {α : Type*} {k : ℕ}
    (p a b : L_in.Term (α ⊕ Fin k)) : L_in.BoundedFormula α k :=
  isSetBounded a ⊓ isSetBounded b ⊓ isSetBounded p ⊓
    (((isSingleBF (lift1 (bvar (Fin.last k))) (lift1 (lift1 a))) ⊓
      (isUPairBF (bvar (Fin.last (k + 1))) (lift1 (lift1 a)) (lift1 (lift1 b))) ⊓
      (isUPairBF (lift1 (lift1 p)) (lift1 (bvar (Fin.last k))) (bvar (Fin.last (k + 1))))).ex).ex

private lemma realize_isKPairBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (p a b : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isKPairBF p a b).Realize v xs ↔
      IsKuratowskiPair C (p.realize (Sum.elim v xs))
        (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  simp [isKPairBF, IsKuratowskiPair, realize_isSetBounded, realize_isSingleBF,
    realize_isUPairBF, realize_lift1, and_assoc]

/-- Pure `{∈}`-formula for Kuratowski pair in a set universe (without `IsSet` guards). -/
private def isSetKPairBF {α : Type*} {k : ℕ}
    (p a b : L_in.Term (α ⊕ Fin k)) : L_in.BoundedFormula α k :=
  (((isSingleBF (lift1 (bvar (Fin.last k))) (lift1 (lift1 a))) ⊓
    (isUPairBF (bvar (Fin.last (k + 1))) (lift1 (lift1 a)) (lift1 (lift1 b))) ⊓
    (isUPairBF (lift1 (lift1 p)) (lift1 (bvar (Fin.last k))) (bvar (Fin.last (k + 1))))).ex).ex

private lemma realize_isSetKPairBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (p a b : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isSetKPairBF p a b).Realize v xs ↔
      ∃ s₁ s₂ : C,
        (∀ z : C, memRel z s₁ ↔ z = a.realize (Sum.elim v xs)) ∧
        (∀ z : C, memRel z s₂ ↔ z = a.realize (Sum.elim v xs) ∨ z = b.realize (Sum.elim v xs)) ∧
        (∀ z : C, memRel z (p.realize (Sum.elim v xs)) ↔ z = s₁ ∨ z = s₂) := by
  simp [isSetKPairBF, realize_isSingleBF, realize_isUPairBF, realize_lift1, and_assoc]

private def isClassFunctionBF {α : Type*} {k : ℕ}
    (F : L_in.Term (α ⊕ Fin k)) : L_in.BoundedFormula α k :=
  let part1 : L_in.BoundedFormula α k :=
    ((memBF (bvar (Fin.last k)) (lift1 F)).imp
      ((isKPairBF (lift1 (lift1 (bvar (Fin.last k))))
        (lift1 (bvar (Fin.last (k + 1)))) (bvar (Fin.last (k + 2)))).ex).ex).all
  let part2 : L_in.BoundedFormula α k :=
    ((((((memBF (lift1 (bvar (Fin.last (k + 3)))) (lift1 (lift1 (lift1 (lift1 (lift1 F)))))).imp
      ((memBF (bvar (Fin.last (k + 4))) (lift1 (lift1 (lift1 (lift1 (lift1 F)))))).imp
        ((isKPairBF (lift1 (bvar (Fin.last (k + 3))))
          (lift1 (lift1 (lift1 (lift1 (bvar (Fin.last k))))))
          (lift1 (lift1 (lift1 (bvar (Fin.last (k + 1))))))).imp
          ((isKPairBF (bvar (Fin.last (k + 4)))
            (lift1 (lift1 (lift1 (lift1 (bvar (Fin.last k))))))
            (lift1 (lift1 (bvar (Fin.last (k + 2)))))).imp
            (Term.bdEqual (lift1 (lift1 (lift1 (bvar (Fin.last (k + 1))))))
              (lift1 (lift1 (bvar (Fin.last (k + 2)))))))))).all).all).all).all).all
  part1 ⊓ part2

private lemma realize_isClassFunctionBF {α : Type*} {k : ℕ} {C : Type*} [L_in.Structure C]
    (F : L_in.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isClassFunctionBF F).Realize v xs ↔ IsClassFunction C (F.realize (Sum.elim v xs)) := by
  simp only [isClassFunctionBF, IsClassFunction, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    BoundedFormula.realize_bdEqual, realize_memBF, realize_isKPairBF, realize_lift1,
    realize_bvar_last]

/-! ### The 10 NBG axiom sentences -/

private def axExt : L_in.Sentence :=
  ((((((memBF (bvar (Fin.last 2)) (lift1 (lift1 (bvar (Fin.last 0))))).iff
      (memBF (bvar (Fin.last 2)) (lift1 (bvar (Fin.last 1))))).all).imp
    (Term.bdEqual (lift1 (bvar (Fin.last 0))) (bvar (Fin.last 1)))).all).all)

private def axEmpty : L_in.Sentence :=
  (isSetBounded (bvar (Fin.last 0)) ⊓ isEmptyBF (bvar (Fin.last 0))).ex

private def axPairing : L_in.Sentence :=
  (((isSetBounded (lift1 (bvar (Fin.last 0)))).imp
    ((isSetBounded (bvar (Fin.last 1))).imp
      (isSetBounded (bvar (Fin.last 2)) ⊓
        isUPairBF (bvar (Fin.last 2))
          (lift1 (lift1 (bvar (Fin.last 0))))
          (lift1 (bvar (Fin.last 1)))).ex)).all).all

private def axUnion : L_in.Sentence :=
  ((isSetBounded (bvar (Fin.last 0))).imp
    (isSetBounded (bvar (Fin.last 1)) ⊓
      ((memBF (bvar (Fin.last 2)) (lift1 (bvar (Fin.last 1)))).iff
        ((memBF (bvar (Fin.last 3)) (lift1 (lift1 (lift1 (bvar (Fin.last 0)))))) ⊓
         (memBF (lift1 (bvar (Fin.last 2))) (bvar (Fin.last 3)))).ex).all).ex).all

private def axPowerset : L_in.Sentence :=
  ((isSetBounded (bvar (Fin.last 0))).imp
    (isSetBounded (bvar (Fin.last 1)) ⊓
      ((memBF (bvar (Fin.last 2)) (lift1 (bvar (Fin.last 1)))).iff
        (isSetBounded (bvar (Fin.last 2)) ⊓
          ((memBF (bvar (Fin.last 3)) (lift1 (bvar (Fin.last 2)))).imp
            (memBF (bvar (Fin.last 3)) (lift1 (lift1 (lift1 (bvar (Fin.last 0))))))).all)).all
    ).ex).all

private def axInfinity : L_in.Sentence :=
  (isSetBounded (bvar (Fin.last 0)) ⊓
    (memBF (bvar (Fin.last 1)) (lift1 (bvar (Fin.last 0))) ⊓
      isEmptyBF (bvar (Fin.last 1))).ex ⊓
    ((memBF (bvar (Fin.last 1)) (lift1 (bvar (Fin.last 0)))).imp
      (memBF (bvar (Fin.last 2)) (lift1 (lift1 (bvar (Fin.last 0)))) ⊓
        isSuccBF (bvar (Fin.last 2)) (lift1 (bvar (Fin.last 1)))).ex).all).ex

private def axFoundation : L_in.Sentence :=
  (((memBF (bvar (Fin.last 1)) (lift1 (bvar (Fin.last 0)))).ex).imp
    (memBF (bvar (Fin.last 1)) (lift1 (bvar (Fin.last 0))) ⊓
      ((memBF (bvar (Fin.last 2)) (lift1 (bvar (Fin.last 1)))).imp
        (memBF (bvar (Fin.last 2)) (lift1 (lift1 (bvar (Fin.last 0))))).not).all).ex).all

private def axPredComp (n : ℕ) (φ : L_in.Formula (Fin (n + 1))) : L_in.Sentence :=
  let φ' : L_in.BoundedFormula Empty (n + 2) :=
    (relativizeToSets φ).relabel
      (fun j : Fin (n + 1) =>
        Sum.inr (Fin.cases (Fin.last (n + 1)) (fun i => i.castSucc.castSucc) j))
  let body : L_in.BoundedFormula Empty n :=
    (((memBF (bvar (Fin.last (n + 1))) (lift1 (bvar (Fin.last n)))).iff
      (isSetBounded (bvar (Fin.last (n + 1))) ⊓ φ')).all).ex
  body.alls

private def axReplacement : L_in.Sentence :=
  (((isClassFunctionBF (lift1 (bvar (Fin.last 0)))).imp
    ((isSetBounded (bvar (Fin.last 1))).imp
      (isSetBounded (bvar (Fin.last 2)) ⊓
        ((memBF (bvar (Fin.last 3)) (lift1 (bvar (Fin.last 2)))).iff
          (((memBF (lift1 (bvar (Fin.last 4)))
              (lift1 (lift1 (lift1 (lift1 (bvar (Fin.last 1))))))) ⊓
            (memBF (bvar (Fin.last 5))
              (lift1 (lift1 (lift1 (lift1 (lift1 (bvar (Fin.last 0)))))))) ⊓
            isKPairBF (bvar (Fin.last 5)) (lift1 (bvar (Fin.last 4)))
              (lift1 (lift1 (bvar (Fin.last 3))))).ex).ex).all).ex)).all).all

private def axGlobalChoice : L_in.Sentence :=
  (isClassFunctionBF (bvar (Fin.last 0)) ⊓
    ((isSetBounded (bvar (Fin.last 1))).imp
      (((memBF (bvar (Fin.last 2)) (lift1 (bvar (Fin.last 1)))).ex).imp
        (((memBF (lift1 (bvar (Fin.last 2))) (lift1 (lift1 (bvar (Fin.last 1))))) ⊓
          (memBF (bvar (Fin.last 3)) (lift1 (lift1 (lift1 (bvar (Fin.last 0)))))) ⊓
          isKPairBF (bvar (Fin.last 3)) (lift1 (lift1 (bvar (Fin.last 1))))
            (lift1 (bvar (Fin.last 2)))).ex).ex)).all).ex

private lemma realize_axPredComp {C : Type*} [L_in.Structure C]
    (n : ℕ) (φ : L_in.Formula (Fin (n + 1))) :
    C ⊨ axPredComp n φ ↔
      ∀ params : Fin n → C, ∃ Y : C, ∀ x : C,
        memRel x Y ↔ IsSet C x ∧ Formula.Realize (relativizeToSets φ) (Fin.cons x params) := by
  simp only [Sentence.Realize, axPredComp, BoundedFormula.realize_alls,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_iff,
    BoundedFormula.realize_inf, realize_memBF, realize_isSetBounded, realize_lift1,
    realize_bvar_last]
  refine forall_congr' fun params => exists_congr fun Y => forall_congr' fun x => ?_
  rw [BoundedFormula.realize_relabel]
  have hcomp :
      Sum.elim (default : Empty → C) (Fin.snoc (Fin.snoc params Y) x ∘ Fin.castAdd 0) ∘
        (fun j : Fin (n + 1) =>
          Sum.inr (Fin.cases (Fin.last (n + 1)) (fun i => i.castSucc.castSucc) j)) =
      Fin.cons x params := by
    funext j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i
      simp
  rw [hcomp]
  have h0 : (Fin.snoc (Fin.snoc params Y) x ∘ (Fin.natAdd (n + 2) : Fin 0 → Fin (n + 2))) =
      default := by
    funext i; exact Fin.elim0 i
  rw [h0]
  rfl

private lemma realize_axExt {C : Type*} [L_in.Structure C] :
    C ⊨ axExt ↔ ∀ X Y : C, (∀ z : C, memRel z X ↔ memRel z Y) → X = Y := by
  simp [Sentence.Realize, Formula.Realize, axExt, realize_memBF, realize_lift1,
    fin_snoc_0, fin_snoc_1, fin_snoc_2]

private lemma realize_axEmpty {C : Type*} [L_in.Structure C] :
    C ⊨ axEmpty ↔ ∃ e : C, IsSet C e ∧ ∀ x : C, ¬ memRel x e := by
  simp [Sentence.Realize, Formula.Realize, axEmpty, realize_isSetBounded, realize_isEmptyBF,
    fin_snoc_0]

private lemma realize_axPairing {C : Type*} [L_in.Structure C] :
    C ⊨ axPairing ↔ ∀ x y : C, IsSet C x → IsSet C y →
      ∃ p : C, IsSet C p ∧ ∀ z : C, memRel z p ↔ z = x ∨ z = y := by
  simp [Sentence.Realize, Formula.Realize, axPairing, realize_isSetBounded, realize_isUPairBF,
    realize_lift1, fin_snoc_0, fin_snoc_1, fin_snoc_2]

private lemma realize_axUnion {C : Type*} [L_in.Structure C] :
    C ⊨ axUnion ↔ ∀ x : C, IsSet C x →
      ∃ u : C, IsSet C u ∧ ∀ z : C, memRel z u ↔ ∃ y : C, memRel y x ∧ memRel z y := by
  simp [Sentence.Realize, Formula.Realize, axUnion, realize_isSetBounded, realize_memBF,
    realize_lift1, fin_snoc_0, fin_snoc_1, fin_snoc_2, fin_snoc_3]

private lemma realize_axPowerset {C : Type*} [L_in.Structure C] :
    C ⊨ axPowerset ↔ ∀ x : C, IsSet C x →
      ∃ p : C, IsSet C p ∧ ∀ z : C, memRel z p ↔ IsSet C z ∧ ∀ w : C, memRel w z → memRel w x := by
  simp [Sentence.Realize, Formula.Realize, axPowerset, realize_isSetBounded, realize_memBF,
    realize_lift1, fin_snoc_0, fin_snoc_1, fin_snoc_2, fin_snoc_3]

private lemma realize_axInfinity {C : Type*} [L_in.Structure C] :
    C ⊨ axInfinity ↔ ∃ ω : C, IsSet C ω ∧
      (∃ e : C, memRel e ω ∧ ∀ x : C, ¬ memRel x e) ∧
      (∀ x : C, memRel x ω → ∃ s : C, memRel s ω ∧ ∀ z : C, memRel z s ↔ z = x ∨ memRel z x) := by
  simp [Sentence.Realize, Formula.Realize, axInfinity, realize_isSetBounded, realize_memBF,
    realize_isEmptyBF, realize_isSuccBF, realize_lift1, fin_snoc_0, fin_snoc_1, fin_snoc_2,
    and_assoc]

private lemma realize_axFoundation {C : Type*} [L_in.Structure C] :
    C ⊨ axFoundation ↔ ∀ X : C, (∃ y : C, memRel y X) →
      ∃ y : C, memRel y X ∧ ∀ z : C, memRel z y → ¬ memRel z X := by
  simp [Sentence.Realize, Formula.Realize, axFoundation, realize_memBF, realize_lift1,
    fin_snoc_0, fin_snoc_1, fin_snoc_2]

private lemma realize_axReplacement {C : Type*} [L_in.Structure C] :
    C ⊨ axReplacement ↔ ∀ F x : C, IsClassFunction C F → IsSet C x →
      ∃ y : C, IsSet C y ∧ ∀ b : C, memRel b y ↔
        ∃ a p : C, memRel a x ∧ memRel p F ∧ IsKuratowskiPair C p a b := by
  simp [Sentence.Realize, Formula.Realize, axReplacement, realize_isClassFunctionBF,
    realize_isSetBounded, realize_memBF, realize_isKPairBF, realize_lift1,
    fin_snoc_0, fin_snoc_1, fin_snoc_2, fin_snoc_3, fin_snoc_4, fin_snoc_5, and_assoc]

private lemma realize_axGlobalChoice {C : Type*} [L_in.Structure C] :
    C ⊨ axGlobalChoice ↔ ∃ F : C, IsClassFunction C F ∧
      ∀ x : C, IsSet C x → (∃ y : C, memRel y x) →
        ∃ y p : C, memRel y x ∧ memRel p F ∧ IsKuratowskiPair C p x y := by
  simp [Sentence.Realize, Formula.Realize, axGlobalChoice, realize_isClassFunctionBF,
    realize_isSetBounded, realize_memBF, realize_isKPairBF, realize_lift1,
    fin_snoc_0, fin_snoc_1, fin_snoc_2, fin_snoc_3, and_assoc]

private lemma modelsNBG_of_completeTheory {C₁ : Type*} {C₂ : Type*}
    [L_in.Structure C₁] [L_in.Structure C₂]
    (h1 : ModelsNBG C₁) [C₂ ⊨ L_in.completeTheory C₁] : ModelsNBG C₂ := by
  have tr : ∀ s : L_in.Sentence, C₁ ⊨ s → C₂ ⊨ s := fun s hs =>
    (realize_iff_of_model_completeTheory C₁ C₂ s).mpr hs
  exact
    { extensionality := realize_axExt.mp (tr axExt (realize_axExt.mpr h1.extensionality))
      emptySet := realize_axEmpty.mp (tr axEmpty (realize_axEmpty.mpr h1.emptySet))
      pairing := realize_axPairing.mp (tr axPairing (realize_axPairing.mpr h1.pairing))
      union := realize_axUnion.mp (tr axUnion (realize_axUnion.mpr h1.union))
      powerset := realize_axPowerset.mp (tr axPowerset (realize_axPowerset.mpr h1.powerset))
      infinity := realize_axInfinity.mp (tr axInfinity (realize_axInfinity.mpr h1.infinity))
      foundation := realize_axFoundation.mp
        (tr axFoundation (realize_axFoundation.mpr h1.foundation))
      predicativeComprehension := fun n φ =>
        (realize_axPredComp n φ).mp
          (tr (axPredComp n φ) ((realize_axPredComp n φ).mpr (h1.predicativeComprehension n φ)))
      replacement := realize_axReplacement.mp
        (tr axReplacement (realize_axReplacement.mpr h1.replacement))
      globalChoice := realize_axGlobalChoice.mp
        (tr axGlobalChoice (realize_axGlobalChoice.mpr h1.globalChoice)) }

/-! ## Section 3: The full class model `C₀ = Set (ZFSet.{0})` over `ZFSet.{0}` -/

/-- The class model `C₀ = Set (ZFSet.{0})`, where each set `s : ZFSet.{0}` is identified with
its extension `{x : ZFSet.{0} | x ∈ s}`. -/
private abbrev C0 : Type 1 := Set ZFSet.{0}

private def setEmbed (s : ZFSet.{0}) : C0 := (s : Set ZFSet.{0})

private lemma setEmbed_injective : Function.Injective setEmbed := by
  intro s t h
  apply ZFSet.ext
  intro x
  have hx : x ∈ setEmbed s ↔ x ∈ setEmbed t := by rw [h]
  exact hx

private instance instStructureC0 : L_in.Structure C0 where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 2, () => ∃ s : ZFSet.{0}, xs 0 = setEmbed s ∧ s ∈ xs 1

private instance instStructureZFSet : L_in.Structure ZFSet.{0} where
  funMap {_} f := Empty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 2, () => xs 0 ∈ xs 1

private lemma memRel_C0_iff (A B : C0) :
    memRel A B ↔ ∃ s : ZFSet.{0}, A = setEmbed s ∧ s ∈ B := Iff.rfl

private lemma memRel_setEmbed_iff (s : ZFSet.{0}) (B : C0) :
    memRel (setEmbed s) B ↔ s ∈ B := by
  constructor
  · rintro ⟨t, ht, hB⟩
    rwa [setEmbed_injective ht]
  · intro hs
    exact ⟨s, rfl, hs⟩

private lemma memRel_setEmbed_setEmbed (s t : ZFSet.{0}) :
    memRel (setEmbed s) (setEmbed t) ↔ s ∈ t := by
  rw [memRel_setEmbed_iff]
  rfl

private lemma isSet_C0_iff (A : C0) :
    IsSet C0 A ↔ ∃ s : ZFSet.{0}, A = setEmbed s := by
  constructor
  · rintro ⟨B, s, hs, _⟩
    exact ⟨s, hs⟩
  · rintro ⟨s, rfl⟩
    exact ⟨{s}, s, rfl, Set.mem_singleton s⟩

private lemma memRel_ZFSet_iff (x y : ZFSet.{0}) :
    memRel x y ↔ x ∈ y := Iff.rfl

private lemma isKuratowskiPair_C0_iff (p a b : C0) :
    IsKuratowskiPair C0 p a b ↔
      ∃ x y : ZFSet.{0}, a = setEmbed x ∧ b = setEmbed y ∧ p = setEmbed (ZFSet.pair x y) := by
  constructor
  · rintro ⟨ha, hb, hp, s₁, s₂, hs₁, hs₂, hpair⟩
    obtain ⟨x, rfl⟩ := (isSet_C0_iff a).mp ha
    obtain ⟨y, rfl⟩ := (isSet_C0_iff b).mp hb
    obtain ⟨z, rfl⟩ := (isSet_C0_iff p).mp hp
    have hs₁_eq : s₁ = setEmbed ({x} : ZFSet.{0}) := by
      ext u
      have hu := hs₁ (setEmbed u)
      rw [memRel_setEmbed_iff, setEmbed_injective.eq_iff] at hu
      rw [hu]
      exact ZFSet.mem_singleton.symm
    have hs₂_eq : s₂ = setEmbed ({x, y} : ZFSet.{0}) := by
      ext u
      have hu := hs₂ (setEmbed u)
      rw [memRel_setEmbed_iff, setEmbed_injective.eq_iff, setEmbed_injective.eq_iff] at hu
      rw [hu]
      exact ZFSet.mem_pair.symm
    refine ⟨x, y, rfl, rfl, ?_⟩
    congr 1
    apply ZFSet.ext
    intro u
    have hu := hpair (setEmbed u)
    rw [memRel_setEmbed_setEmbed, hs₁_eq, hs₂_eq, setEmbed_injective.eq_iff,
      setEmbed_injective.eq_iff] at hu
    rw [hu, ZFSet.pair]
    exact ZFSet.mem_pair.symm
  · rintro ⟨x, y, rfl, rfl, rfl⟩
    refine ⟨(isSet_C0_iff _).mpr ⟨x, rfl⟩, (isSet_C0_iff _).mpr ⟨y, rfl⟩,
      (isSet_C0_iff _).mpr ⟨ZFSet.pair x y, rfl⟩,
      setEmbed {x}, setEmbed {x, y}, ?_, ?_, ?_⟩
    · intro z
      constructor
      · intro hz
        obtain ⟨u, rfl, hu⟩ := (memRel_C0_iff z (setEmbed {x})).mp hz
        have hux : u = x := ZFSet.mem_singleton.mp hu
        rw [hux]
      · rintro rfl
        exact (memRel_setEmbed_setEmbed x {x}).mpr (ZFSet.mem_singleton.mpr rfl)
    · intro z
      constructor
      · intro hz
        obtain ⟨u, rfl, hu⟩ := (memRel_C0_iff z (setEmbed {x, y})).mp hz
        rcases ZFSet.mem_pair.mp hu with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact (memRel_setEmbed_setEmbed x {x, y}).mpr (ZFSet.mem_pair.mpr (Or.inl rfl))
        · exact (memRel_setEmbed_setEmbed y {x, y}).mpr (ZFSet.mem_pair.mpr (Or.inr rfl))
    · intro z
      constructor
      · intro hz
        obtain ⟨u, rfl, hu⟩ := (memRel_C0_iff z (setEmbed (ZFSet.pair x y))).mp hz
        have hu' : u ∈ ({({x} : ZFSet.{0}), ({x, y} : ZFSet.{0})} : ZFSet.{0}) := hu
        rcases ZFSet.mem_pair.mp hu' with rfl | rfl <;> simp
      · rintro (rfl | rfl)
        · exact (memRel_setEmbed_setEmbed {x} (ZFSet.pair x y)).mpr
            (ZFSet.mem_pair.mpr (Or.inl rfl))
        · exact (memRel_setEmbed_setEmbed {x, y} (ZFSet.pair x y)).mpr
            (ZFSet.mem_pair.mpr (Or.inr rfl))

private lemma modelsNBG_C0 : ModelsNBG C0 := by
  refine
    { extensionality := ?_
      emptySet := ?_
      pairing := ?_
      union := ?_
      powerset := ?_
      infinity := ?_
      foundation := ?_
      predicativeComprehension := ?_
      replacement := ?_
      globalChoice := ?_ }
  · intro X Y h
    ext s
    simpa [memRel_setEmbed_iff] using h (setEmbed s)
  · refine ⟨setEmbed ∅, (isSet_C0_iff _).mpr ⟨∅, rfl⟩, ?_⟩
    rintro x ⟨s, _, hs⟩
    exact ZFSet.notMem_empty s hs
  · intro x y hx hy
    obtain ⟨a, rfl⟩ := (isSet_C0_iff x).mp hx
    obtain ⟨b, rfl⟩ := (isSet_C0_iff y).mp hy
    refine ⟨setEmbed {a, b}, (isSet_C0_iff _).mpr ⟨{a, b}, rfl⟩, ?_⟩
    intro z
    constructor
    · rintro ⟨u, rfl, hu⟩
      rcases ZFSet.mem_pair.mp hu with rfl | rfl <;> simp
    · rintro (rfl | rfl)
      · exact ⟨a, rfl, ZFSet.mem_pair.mpr (Or.inl rfl)⟩
      · exact ⟨b, rfl, ZFSet.mem_pair.mpr (Or.inr rfl)⟩
  · intro x hx
    obtain ⟨a, rfl⟩ := (isSet_C0_iff x).mp hx
    refine ⟨setEmbed a.sUnion, (isSet_C0_iff _).mpr ⟨a.sUnion, rfl⟩, ?_⟩
    intro z
    constructor
    · intro hz
      obtain ⟨u, rfl, hu⟩ := (memRel_C0_iff z (setEmbed a.sUnion)).mp hz
      obtain ⟨v, hva, huv⟩ := ZFSet.mem_sUnion.mp hu
      exact ⟨setEmbed v, (memRel_setEmbed_setEmbed v a).mpr hva,
        (memRel_setEmbed_setEmbed u v).mpr huv⟩
    · rintro ⟨y, hyx, hzy⟩
      obtain ⟨v, rfl, hva⟩ := (memRel_C0_iff y (setEmbed a)).mp hyx
      obtain ⟨u, rfl, huv⟩ := (memRel_C0_iff z (setEmbed v)).mp hzy
      exact (memRel_setEmbed_setEmbed u a.sUnion).mpr (ZFSet.mem_sUnion.mpr ⟨v, hva, huv⟩)
  · intro x hx
    obtain ⟨a, rfl⟩ := (isSet_C0_iff x).mp hx
    refine ⟨setEmbed a.powerset, (isSet_C0_iff _).mpr ⟨a.powerset, rfl⟩, ?_⟩
    intro z
    constructor
    · rintro ⟨u, rfl, hu⟩
      refine ⟨(isSet_C0_iff _).mpr ⟨u, rfl⟩, ?_⟩
      rintro w ⟨v, rfl, hvu⟩
      exact (memRel_setEmbed_setEmbed v a).mpr (ZFSet.mem_powerset.mp hu hvu)
    · rintro ⟨hz, hsub⟩
      obtain ⟨u, rfl⟩ := (isSet_C0_iff z).mp hz
      refine ⟨u, rfl, ZFSet.mem_powerset.mpr ?_⟩
      intro v hvu
      exact (memRel_setEmbed_setEmbed v a).mp
        (hsub (setEmbed v) ((memRel_setEmbed_setEmbed v u).mpr hvu))
  · refine ⟨setEmbed ZFSet.omega, (isSet_C0_iff _).mpr ⟨ZFSet.omega, rfl⟩, ?_, ?_⟩
    · refine ⟨setEmbed ∅, (memRel_setEmbed_setEmbed ∅ ZFSet.omega).mpr ZFSet.omega_zero, ?_⟩
      rintro x ⟨s, _, hs⟩
      exact ZFSet.notMem_empty s hs
    · rintro x ⟨u, rfl, hu⟩
      refine ⟨setEmbed (insert u u),
        (memRel_setEmbed_setEmbed _ _).mpr (ZFSet.omega_succ hu), ?_⟩
      intro z
      constructor
      · rintro ⟨v, rfl, hv⟩
        rcases ZFSet.mem_insert_iff.mp hv with rfl | hvu
        · exact Or.inl rfl
        · exact Or.inr ((memRel_setEmbed_setEmbed v u).mpr hvu)
      · rintro (rfl | ⟨v, rfl, hvu⟩)
        · exact ⟨u, rfl, ZFSet.mem_insert u u⟩
        · exact ⟨v, rfl, ZFSet.mem_insert_of_mem u hvu⟩
  · intro X ⟨y, hyX⟩
    obtain ⟨s, rfl, hsX⟩ := (memRel_C0_iff y X).mp hyX
    obtain ⟨m, hmX, hm_min⟩ := ZFSet.mem_wf.has_min X ⟨s, hsX⟩
    refine ⟨setEmbed m, (memRel_setEmbed_iff m X).mpr hmX, ?_⟩
    intro z hzm hzX
    obtain ⟨t, rfl, htm⟩ := (memRel_C0_iff z (setEmbed m)).mp hzm
    exact hm_min t ((memRel_setEmbed_iff t X).mp hzX) htm
  · intro n φ params
    refine ⟨{s : ZFSet.{0} | Formula.Realize (relativizeToSets φ) (Fin.cons (setEmbed s) params)},
      ?_⟩
    intro x
    constructor
    · rintro ⟨s, rfl, hs⟩
      exact ⟨(isSet_C0_iff _).mpr ⟨s, rfl⟩, hs⟩
    · rintro ⟨hx, hφ⟩
      obtain ⟨s, rfl⟩ := (isSet_C0_iff x).mp hx
      exact ⟨s, rfl, hφ⟩
  · intro F x hF hx
    obtain ⟨a, rfl⟩ := (isSet_C0_iff x).mp hx
    classical
    let a' : ZFSet.{0} := a.sep (fun u => ∃ v : ZFSet.{0}, ZFSet.pair u v ∈ F)
    let g : a' → ZFSet.{0} := fun u => Classical.choose (ZFSet.mem_sep.mp u.2).2
    refine ⟨setEmbed (ZFSet.range g), (isSet_C0_iff _).mpr ⟨ZFSet.range g, rfl⟩, ?_⟩
    intro b
    constructor
    · rintro ⟨v, rfl, hv⟩
      obtain ⟨u, rfl⟩ := ZFSet.mem_range.mp hv
      have hu_a : u.1 ∈ a := (ZFSet.mem_sep.mp u.2).1
      have hpair : ZFSet.pair u.1 (g u) ∈ F :=
        Classical.choose_spec (ZFSet.mem_sep.mp u.2).2
      exact ⟨setEmbed u.1, setEmbed (ZFSet.pair u.1 (g u)),
        (memRel_setEmbed_setEmbed _ _).mpr hu_a,
        (memRel_setEmbed_iff _ _).mpr hpair,
        (isKuratowskiPair_C0_iff _ _ _).mpr ⟨u.1, g u, rfl, rfl, rfl⟩⟩
    · rintro ⟨a₀, p, ⟨u, rfl, hua⟩, hpF, hkp⟩
      obtain ⟨u', v, hu', rfl, rfl⟩ := (isKuratowskiPair_C0_iff p (setEmbed u) b).mp hkp
      have hu_eq : u = u' := setEmbed_injective hu'
      subst hu_eq
      have hpF' : ZFSet.pair u v ∈ F := (memRel_setEmbed_iff _ _).mp hpF
      have hu_mem : u ∈ a' := ZFSet.mem_sep.mpr ⟨hua, v, hpF'⟩
      have hgu_mem : ZFSet.pair u (g ⟨u, hu_mem⟩) ∈ F :=
        Classical.choose_spec (ZFSet.mem_sep.mp hu_mem).2
      have hv_eq : g ⟨u, hu_mem⟩ = v := by
        have huniq := hF.2 (setEmbed u) (setEmbed (g ⟨u, hu_mem⟩)) (setEmbed v)
          (setEmbed (ZFSet.pair u (g ⟨u, hu_mem⟩))) (setEmbed (ZFSet.pair u v))
          ((memRel_setEmbed_iff _ _).mpr hgu_mem) hpF
          ((isKuratowskiPair_C0_iff _ _ _).mpr ⟨u, g ⟨u, hu_mem⟩, rfl, rfl, rfl⟩)
          ((isKuratowskiPair_C0_iff _ _ _).mpr ⟨u, v, rfl, rfl, rfl⟩)
        exact setEmbed_injective huniq
      exact ⟨v, rfl, ZFSet.mem_range.mpr ⟨⟨u, hu_mem⟩, hv_eq⟩⟩
  · classical
    let F : C0 := {p : ZFSet.{0} | ∃ (u : ZFSet.{0}) (h : u.Nonempty),
      p = ZFSet.pair u (Classical.choose h)}
    refine ⟨F, ⟨?_, ?_⟩, ?_⟩
    · rintro p ⟨q, rfl, u, h, rfl⟩
      exact ⟨setEmbed u, setEmbed (Classical.choose h),
        (isKuratowskiPair_C0_iff _ _ _).mpr ⟨u, Classical.choose h, rfl, rfl, rfl⟩⟩
    · intro a b b' p p' hpF hp'F hkp hkp'
      obtain ⟨x, y, rfl, rfl, rfl⟩ := (isKuratowskiPair_C0_iff p a b).mp hkp
      obtain ⟨x', y', hx', rfl, rfl⟩ := (isKuratowskiPair_C0_iff p' (setEmbed x) b').mp hkp'
      have hx_eq : x = x' := setEmbed_injective hx'
      subst hx_eq
      obtain ⟨u, hu, h1⟩ := (memRel_setEmbed_iff _ F).mp hpF
      obtain ⟨u', hu', h2⟩ := (memRel_setEmbed_iff _ F).mp hp'F
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h1
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp h2
      rfl
    · intro x hx ⟨y, hyx⟩
      obtain ⟨s, rfl, hsx⟩ := (memRel_C0_iff y x).mp hyx
      obtain ⟨u, rfl⟩ := (isSet_C0_iff x).mp hx
      have hu : u.Nonempty := ⟨s, hsx⟩
      refine ⟨setEmbed (Classical.choose hu), setEmbed (ZFSet.pair u (Classical.choose hu)),
        (memRel_setEmbed_setEmbed _ _).mpr (Classical.choose_spec hu),
        (memRel_setEmbed_iff _ F).mpr ⟨u, hu, rfl⟩,
        (isKuratowskiPair_C0_iff _ _ _).mpr ⟨u, Classical.choose hu, rfl, rfl, rfl⟩⟩

/-! ## Section 4: Finite-list diagonalization in `ZFSet.{0}` -/

private noncomputable def setUniverseC0Equiv : SetUniverse C0 ≃[L_in] ZFSet.{0} where
  toFun x := Classical.choose ((isSet_C0_iff x.1).mp x.2)
  invFun s := ⟨setEmbed s, (isSet_C0_iff _).mpr ⟨s, rfl⟩⟩
  left_inv x := by
    apply Subtype.ext
    exact (Classical.choose_spec ((isSet_C0_iff x.1).mp x.2)).symm
  right_inv s := by
    apply setEmbed_injective
    exact (Classical.choose_spec ((isSet_C0_iff (setEmbed s)).mp
      ((isSet_C0_iff _).mpr ⟨s, rfl⟩))).symm
  map_fun' {_} f _ := Empty.elim f
  map_rel' {n} r xs := by
    match n, r with
    | 2, () =>
      set s0 := Classical.choose ((isSet_C0_iff (xs 0).1).mp (xs 0).2)
      set s1 := Classical.choose ((isSet_C0_iff (xs 1).1).mp (xs 1).2)
      have h0 : (xs 0).1 = setEmbed s0 :=
        Classical.choose_spec ((isSet_C0_iff (xs 0).1).mp (xs 0).2)
      have h1 : (xs 1).1 = setEmbed s1 :=
        Classical.choose_spec ((isSet_C0_iff (xs 1).1).mp (xs 1).2)
      change (s0 ∈ s1) ↔ memRel (xs 0).1 (xs 1).1
      rw [h0, h1, memRel_setEmbed_setEmbed]

private def natToZF : ℕ → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natToZF n) (natToZF n)

private lemma natToZF_mem_of_lt : ∀ {m n : ℕ}, m < n → natToZF m ∈ natToZF n
  | m, n + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact ZFSet.mem_insert_of_mem _ (natToZF_mem_of_lt hlt)
    · exact ZFSet.mem_insert _ _

private lemma natToZF_injective : Function.Injective natToZF := by
  intro m n h
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : natToZF m ∈ natToZF n := natToZF_mem_of_lt hlt
    rw [h] at hmem
    exact (ZFSet.mem_wf.irrefl).irrefl (natToZF n) hmem
  · have hmem : natToZF n ∈ natToZF m := natToZF_mem_of_lt hgt
    rw [← h] at hmem
    exact (ZFSet.mem_wf.irrefl).irrefl (natToZF m) hmem

private def zfTuple : ∀ n : ℕ, (Fin n → ZFSet.{0}) → ZFSet.{0}
  | 0, _ => ∅
  | n + 1, f => ZFSet.pair (f 0) (zfTuple n (f ∘ Fin.succ))

private lemma zfTuple_injective : ∀ {n : ℕ}, Function.Injective (zfTuple n)
  | 0, f, g, _ => by
    funext i; exact Fin.elim0 i
  | n + 1, f, g, h => by
    obtain ⟨h0, htail⟩ := ZFSet.pair_inj.mp h
    have hsucc := zfTuple_injective htail
    funext i
    refine Fin.cases h0 ?_ i
    intro j
    exact congrFun hsucc j

private lemma realize_isEmptyBF_ZFSet {α : Type*} {k : ℕ}
    (t : L_in.Term (α ⊕ Fin k)) (v : α → ZFSet.{0}) (xs : Fin k → ZFSet.{0}) :
    (isEmptyBF t).Realize v xs ↔ t.realize (Sum.elim v xs) = ∅ := by
  rw [realize_isEmptyBF, ZFSet.eq_empty]
  rfl

private lemma realize_isSuccBF_ZFSet {α : Type*} {k : ℕ}
    (s x : L_in.Term (α ⊕ Fin k)) (v : α → ZFSet.{0}) (xs : Fin k → ZFSet.{0}) :
    (isSuccBF s x).Realize v xs ↔
      s.realize (Sum.elim v xs) =
        insert (x.realize (Sum.elim v xs)) (x.realize (Sum.elim v xs)) := by
  rw [realize_isSuccBF]
  constructor
  · intro h
    apply ZFSet.ext
    intro z
    rw [ZFSet.mem_insert_iff]
    exact h z
  · intro h z
    rw [h]
    exact ZFSet.mem_insert_iff

private lemma realize_isSetKPairBF_ZFSet {α : Type*} {k : ℕ}
    (p a b : L_in.Term (α ⊕ Fin k)) (v : α → ZFSet.{0}) (xs : Fin k → ZFSet.{0}) :
    (isSetKPairBF p a b).Realize v xs ↔
      p.realize (Sum.elim v xs) =
        ZFSet.pair (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  rw [realize_isSetKPairBF]
  simp only [memRel_ZFSet_iff]
  set av := a.realize (Sum.elim v xs)
  set bv := b.realize (Sum.elim v xs)
  set pv := p.realize (Sum.elim v xs)
  constructor
  · rintro ⟨s₁, s₂, hs₁, hs₂, hp⟩
    have h1 : s₁ = {av} := ZFSet.ext fun z => (hs₁ z).trans ZFSet.mem_singleton.symm
    have h2 : s₂ = {av, bv} := ZFSet.ext fun z => (hs₂ z).trans ZFSet.mem_pair.symm
    apply ZFSet.ext
    intro z
    rw [h1, h2] at hp
    rw [hp z, ZFSet.pair]
    exact ZFSet.mem_pair.symm
  · intro h
    refine ⟨{av}, {av, bv}, ?_, ?_, ?_⟩
    · intro z; exact ZFSet.mem_singleton
    · intro z; exact ZFSet.mem_pair
    · intro z; rw [h, ZFSet.pair]; exact ZFSet.mem_pair

private def isNatBF : ℕ → ∀ {α : Type*} {k : ℕ}, L_in.Term (α ⊕ Fin k) → L_in.BoundedFormula α k
  | 0, _, _, t => isEmptyBF t
  | m + 1, _, k, t =>
      (isNatBF m (bvar (Fin.last k)) ⊓ isSuccBF (lift1 t) (bvar (Fin.last k))).ex

private lemma realize_isNatBF_ZFSet :
    ∀ (m : ℕ) {α : Type*} {k : ℕ} (t : L_in.Term (α ⊕ Fin k))
      (v : α → ZFSet.{0}) (xs : Fin k → ZFSet.{0}),
      (isNatBF m t).Realize v xs ↔ t.realize (Sum.elim v xs) = natToZF m
  | 0, _, _, t, v, xs => realize_isEmptyBF_ZFSet t v xs
  | m + 1, _, k, t, v, xs => by
    simp only [isNatBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_isNatBF_ZFSet m, realize_isSuccBF_ZFSet, realize_bvar_last, realize_lift1, natToZF]
    constructor
    · rintro ⟨x, rfl, h⟩; exact h
    · intro h; exact ⟨natToZF m, rfl, h⟩

private def isTupleBF :
    ∀ (m : ℕ) {α : Type*} {k : ℕ},
      L_in.Term (α ⊕ Fin k) → (Fin m → L_in.Term (α ⊕ Fin k)) → L_in.BoundedFormula α k
  | 0, _, _, t, _ => isEmptyBF t
  | m + 1, _, k, t, f =>
      (isTupleBF m (bvar (Fin.last k)) (fun i => lift1 (f i.succ)) ⊓
        isSetKPairBF (lift1 t) (lift1 (f 0)) (bvar (Fin.last k))).ex

private lemma realize_isTupleBF_ZFSet :
    ∀ (m : ℕ) {α : Type*} {k : ℕ} (t : L_in.Term (α ⊕ Fin k))
      (f : Fin m → L_in.Term (α ⊕ Fin k)) (v : α → ZFSet.{0}) (xs : Fin k → ZFSet.{0}),
      (isTupleBF m t f).Realize v xs ↔
        t.realize (Sum.elim v xs) = zfTuple m (fun i => (f i).realize (Sum.elim v xs))
  | 0, _, _, t, _, v, xs => realize_isEmptyBF_ZFSet t v xs
  | m + 1, _, k, t, f, v, xs => by
    simp only [isTupleBF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
      realize_isTupleBF_ZFSet m, realize_isSetKPairBF_ZFSet, realize_bvar_last, realize_lift1,
      zfTuple, Function.comp_def]
    constructor
    · rintro ⟨u, rfl, h⟩; exact h
    · intro h; exact ⟨zfTuple m (fun i => (f i.succ).realize (Sum.elim v xs)), rfl, h⟩

private abbrev FormulaSpec := Σ n : ℕ, L_in.Formula (Fin (n + 1))

private def diagEntryFormula (idx : ℕ) (spec : FormulaSpec) : L_in.Formula (Fin 1) :=
  let n := spec.1
  let isPoint : L_in.BoundedFormula (Fin 1) n :=
    (((isNatBF idx (lift1 (bvar (Fin.last n))) ⊓
       isTupleBF n (bvar (Fin.last (n + 1))) (fun i => lift1 (lift1 (bvar i))) ⊓
       isSetKPairBF (lift1 (lift1 (fvar 0)))
         (lift1 (bvar (Fin.last n))) (bvar (Fin.last (n + 1)))).ex).ex)
  let φRel : L_in.BoundedFormula (Fin 1) n :=
    BoundedFormula.relabel (Fin.cases (Sum.inl (0 : Fin 1)) Sum.inr) spec.2
  (isPoint ⊓ φRel.not).exs

private lemma realize_diagEntryFormula_ZFSet (idx : ℕ) (spec : FormulaSpec) (y : ZFSet.{0}) :
    (diagEntryFormula idx spec).Realize ![y] ↔
      ∃ params : Fin spec.1 → ZFSet.{0},
        y = ZFSet.pair (natToZF idx) (zfTuple spec.1 params) ∧
        ¬ spec.2.Realize (Fin.cons y params) := by
  simp only [diagEntryFormula, BoundedFormula.realize_exs, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_not, realize_isNatBF_ZFSet,
    realize_isTupleBF_ZFSet, realize_isSetKPairBF_ZFSet, realize_lift1, realize_bvar_last]
  refine exists_congr fun params => ?_
  have hrel :
      (BoundedFormula.relabel (Fin.cases (Sum.inl (0 : Fin 1)) Sum.inr) spec.2).Realize
          ![y] params ↔
        spec.2.Realize (Fin.cons y params) := by
    rw [BoundedFormula.realize_relabel]
    have h1 :
        Sum.elim ![y] (params ∘ Fin.castAdd 0) ∘
          (Fin.cases (Sum.inl (0 : Fin 1)) Sum.inr : Fin (spec.1 + 1) → Fin 1 ⊕ Fin spec.1) =
        Fin.cons y params := by
      funext j
      refine Fin.cases ?_ ?_ j <;> simp
    have h2 : params ∘ (Fin.natAdd spec.1 : Fin 0 → Fin spec.1) = default := by
      funext i; exact Fin.elim0 i
    rw [h1, h2]
    simp only [Formula.Realize]
    exact iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  rw [hrel]
  simp only [Term.realize, Sum.elim_inl, Sum.elim_inr, Matrix.cons_val_zero]
  constructor
  · rintro ⟨⟨i, p, ⟨rfl, rfl⟩, hy⟩, hnot⟩
    exact ⟨hy, hnot⟩
  · rintro ⟨hy, hnot⟩
    exact ⟨⟨natToZF idx, zfTuple spec.1 params, ⟨rfl, rfl⟩, hy⟩, hnot⟩

private def diagListFormula : List (ℕ × FormulaSpec) → L_in.Formula (Fin 1)
  | [] => ⊥
  | e :: rest => diagEntryFormula e.1 e.2 ⊔ diagListFormula rest

private lemma realize_diagListFormula_ZFSet :
    ∀ (L : List (ℕ × FormulaSpec)) (y : ZFSet.{0}),
      (diagListFormula L).Realize ![y] ↔
        ∃ e ∈ L, ∃ params : Fin e.2.1 → ZFSet.{0},
          y = ZFSet.pair (natToZF e.1) (zfTuple e.2.1 params) ∧
          ¬ e.2.2.Realize (Fin.cons y params)
  | [], y => by simp [diagListFormula]
  | e :: rest, y => by
    simp only [diagListFormula, Formula.realize_sup, realize_diagEntryFormula_ZFSet,
      realize_diagListFormula_ZFSet rest, List.mem_cons, exists_eq_or_imp]

private lemma nodup_fst_eq {α β : Type*} :
    ∀ {L : List (α × β)}, (L.map Prod.fst).Nodup →
      ∀ {a b : α × β}, a ∈ L → b ∈ L → a.1 = b.1 → a = b
  | [], _, _, _, ha, _, _ => absurd ha (List.not_mem_nil)
  | x :: rest, hnd, a, b, ha, hb, heq => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;>
      rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact absurd (heq ▸ List.mem_map_of_mem (f := Prod.fst) hb') hnd.1
    · exact absurd (heq.symm ▸ List.mem_map_of_mem (f := Prod.fst) ha') hnd.1
    · exact nodup_fst_eq hnd.2 ha' hb' heq

private lemma diagListFormula_disagrees_ZFSet
    (L : List (ℕ × FormulaSpec)) (hnodup : (L.map Prod.fst).Nodup)
    (e : ℕ × FormulaSpec) (he : e ∈ L) (params : Fin e.2.1 → ZFSet.{0}) :
    ∃ y : ZFSet.{0},
      ¬ ((diagListFormula L).Realize ![y] ↔ e.2.2.Realize (Fin.cons y params)) := by
  let y := ZFSet.pair (natToZF e.1) (zfTuple e.2.1 params)
  refine ⟨y, ?_⟩
  rw [realize_diagListFormula_ZFSet]
  have hiff :
      (∃ e' ∈ L, ∃ params' : Fin e'.2.1 → ZFSet.{0},
          y = ZFSet.pair (natToZF e'.1) (zfTuple e'.2.1 params') ∧
          ¬ e'.2.2.Realize (Fin.cons y params')) ↔
        ¬ e.2.2.Realize (Fin.cons y params) := by
    constructor
    · rintro ⟨e', he', params', hy, hnot⟩
      obtain ⟨hidx_zf, htuple⟩ := ZFSet.pair_inj.mp hy
      have hidx : e.1 = e'.1 := natToZF_injective hidx_zf
      have he_eq : e' = e := nodup_fst_eq hnodup he' he hidx.symm
      subst he_eq
      have hp_eq : params = params' := zfTuple_injective htuple
      subst hp_eq
      exact hnot
    · intro hnot
      exact ⟨e, he, params, rfl, hnot⟩
  rw [hiff]
  exact not_iff_self

private def allSetsBF {L : FirstOrder.Language} (isSetF : ∀ {k : ℕ}, L.Term (Empty ⊕ Fin k) →
    L.BoundedFormula Empty k) : ∀ n : ℕ, L.BoundedFormula Empty n
  | 0 => ⊤
  | n + 1 => (allSetsBF isSetF n).liftAt 1 n ⊓ isSetF (bvar (Fin.last n))

private lemma realize_allSetsBF {L : FirstOrder.Language} {C : Type*} [L.Structure C]
    {isSetF : ∀ {k : ℕ}, L.Term (Empty ⊕ Fin k) → L.BoundedFormula Empty k}
    {P : C → Prop}
    (his : ∀ {k : ℕ} (t : L.Term (Empty ⊕ Fin k)) (v : Empty → C) (xs : Fin k → C),
      (isSetF t).Realize v xs ↔ P (t.realize (Sum.elim v xs))) :
    ∀ {n : ℕ} (v : Empty → C) (xs : Fin n → C),
      (allSetsBF isSetF n).Realize v xs ↔ ∀ i : Fin n, P (xs i)
  | 0, _, xs => by simp [allSetsBF]
  | n + 1, v, xs => by
    rw [allSetsBF, BoundedFormula.realize_inf, BoundedFormula.realize_liftAt_one_self,
      realize_allSetsBF his, his]
    simp only [Term.realize, Sum.elim_inr]
    constructor
    · rintro ⟨hinit, hlast⟩ i
      refine Fin.lastCases hlast ?_ i
      intro j
      exact hinit j
    · intro h
      exact ⟨fun j => h j.castSucc, h (Fin.last n)⟩

/-- First-order `L_in`-sentence asserting that `δ : L_in.Formula (Fin 1)` disagrees with
`spec` on `SetUniverse C` for every tuple of set parameters. -/
private def disagreeSentence (δ : L_in.Formula (Fin 1)) (spec : FormulaSpec) : L_in.Sentence :=
  let n := spec.1
  let δRel : L_in.BoundedFormula Empty (n + 1) :=
    (relativizeToSets δ).relabel (fun _ : Fin 1 => Sum.inr (Fin.last n))
  let φRel : L_in.BoundedFormula Empty (n + 1) :=
    (relativizeToSets spec.2).relabel
      (fun j : Fin (n + 1) => Sum.inr (Fin.cases (Fin.last n) Fin.castSucc j))
  let body : L_in.BoundedFormula Empty n :=
    (allSetsBF (fun t => isSetBounded t) n).imp
      ((isSetBounded (bvar (Fin.last n)) ⊓ (δRel.iff φRel).not).ex)
  body.alls

private lemma realize_disagreeSentence {C : Type*} [L_in.Structure C]
    (δ : L_in.Formula (Fin 1)) (spec : FormulaSpec) :
    C ⊨ disagreeSentence δ spec ↔
      ∀ params : Fin spec.1 → SetUniverse C, ∃ y : SetUniverse C,
        ¬ (δ.Realize ![y] ↔ spec.2.Realize (Fin.cons y params)) := by
  simp only [Sentence.Realize, disagreeSentence, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, realize_allSetsBF (P := IsSet C) realize_isSetBounded,
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_iff, realize_isSetBounded, realize_bvar_last]
  have hrel_step : ∀ (params : Fin spec.1 → SetUniverse C) (y : SetUniverse C),
      (((relativizeToSets δ).relabel (fun _ : Fin 1 => Sum.inr (Fin.last spec.1))).Realize
          (default : Empty → C) (Fin.snoc (fun i => (params i).1) y.1) ↔ δ.Realize ![y]) ∧
      (((relativizeToSets spec.2).relabel
          (fun j : Fin (spec.1 + 1) =>
            Sum.inr (Fin.cases (Fin.last spec.1) Fin.castSucc j))).Realize
          (default : Empty → C) (Fin.snoc (fun i => (params i).1) y.1) ↔
        spec.2.Realize (Fin.cons y params)) := by
    intro params y
    constructor
    · rw [BoundedFormula.realize_relabel]
      have h1 :
          Sum.elim (default : Empty → C)
            (Fin.snoc (fun i => (params i).1) y.1 ∘ Fin.castAdd 0) ∘
            (fun _ : Fin 1 => Sum.inr (Fin.last spec.1)) =
          Fin.cons y.1 (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → SetUniverse C) i).1) := by
        funext j; fin_cases j; simp
      have h2 : Fin.snoc (fun i => (params i).1) y.1 ∘
          (Fin.natAdd (spec.1 + 1) : Fin 0 → Fin (spec.1 + 1)) = default := by
        funext i; exact Fin.elim0 i
      rw [h1, h2]
      have h3 := realize_relativizeToSets δ y Fin.elim0
      have h4 : Fin.cons y (Fin.elim0 : Fin 0 → SetUniverse C) = ![y] := by
        funext j; fin_cases j; rfl
      rw [h4] at h3
      exact h3
    · rw [BoundedFormula.realize_relabel]
      have h1 :
          Sum.elim (default : Empty → C)
            (Fin.snoc (fun i => (params i).1) y.1 ∘ Fin.castAdd 0) ∘
            (fun j : Fin (spec.1 + 1) => Sum.inr (Fin.cases (Fin.last spec.1) Fin.castSucc j)) =
          Fin.cons y.1 (fun i => (params i).1) := by
        funext j
        refine Fin.cases ?_ ?_ j <;> simp
      have h2 : Fin.snoc (fun i => (params i).1) y.1 ∘
          (Fin.natAdd (spec.1 + 1) : Fin 0 → Fin (spec.1 + 1)) = default := by
        funext i; exact Fin.elim0 i
      rw [h1, h2]
      exact realize_relativizeToSets spec.2 y params
  constructor
  · intro h params
    obtain ⟨y, hy, hnot⟩ := h (fun i => (params i).1) (fun i => (params i).2)
    refine ⟨⟨y, hy⟩, ?_⟩
    obtain ⟨hδ, hφ⟩ := hrel_step params ⟨y, hy⟩
    rwa [hδ, hφ] at hnot
  · intro h xs hxs
    let params : Fin spec.1 → SetUniverse C := fun i => ⟨xs i, hxs i⟩
    obtain ⟨y, hnot⟩ := h params
    refine ⟨y.1, y.2, ?_⟩
    obtain ⟨hδ, hφ⟩ := hrel_step params y
    rwa [hδ, hφ]

private lemma C0_models_disagreeSentence
    (L : List (ℕ × FormulaSpec)) (hnodup : (L.map Prod.fst).Nodup)
    (e : ℕ × FormulaSpec) (he : e ∈ L) :
    C0 ⊨ disagreeSentence (diagListFormula L) e.2 := by
  rw [realize_disagreeSentence]
  intro params
  let zParams : Fin e.2.1 → ZFSet.{0} := fun i => setUniverseC0Equiv (params i)
  obtain ⟨z, hnot⟩ := diagListFormula_disagrees_ZFSet L hnodup e he zParams
  refine ⟨setUniverseC0Equiv.symm z, ?_⟩
  have h1 : (diagListFormula L).Realize ![setUniverseC0Equiv.symm z] ↔
      (diagListFormula L).Realize ![z] := by
    have heq := StrongHomClass.realize_formula setUniverseC0Equiv (diagListFormula L)
      (v := ![setUniverseC0Equiv.symm z])
    have hcomp : setUniverseC0Equiv ∘ ![setUniverseC0Equiv.symm z] = ![z] := by
      funext i; fin_cases i; simp
    rw [hcomp] at heq
    exact heq.symm
  have h2 : e.2.2.Realize (Fin.cons (setUniverseC0Equiv.symm z) params) ↔
      e.2.2.Realize (Fin.cons z zParams) := by
    have heq := StrongHomClass.realize_formula setUniverseC0Equiv e.2.2
      (v := Fin.cons (setUniverseC0Equiv.symm z) params)
    have hcomp : setUniverseC0Equiv ∘ Fin.cons (setUniverseC0Equiv.symm z) params =
        Fin.cons z zParams := by
      funext j
      refine Fin.cases ?_ ?_ j <;> simp [zParams]
    rw [hcomp] at heq
    exact heq.symm
  rwa [h1, h2]

/-! ## Section 5: Compactness in `L_in[[Unit]]` and proof of `OMA.disproof` -/

private abbrev L_ext : FirstOrder.Language.{0, 0} := L_in[[Unit]]

private abbrev lhomExt : L_in →ᴸ L_ext := L_in.lhomWithConstants Unit

private def cSym : L_ext.Functions 0 := Sum.inr ()

private def cTerm {α : Type*} {k : ℕ} : L_ext.Term (α ⊕ Fin k) :=
  Term.func (L := L_ext) (l := 0) cSym Fin.elim0

private def memExtBF {α : Type*} {k : ℕ}
    (t₁ t₂ : L_ext.Term (α ⊕ Fin k)) : L_ext.BoundedFormula α k :=
  BoundedFormula.rel (L := L_ext) (l := 2) (Sum.inl ()) ![t₁, t₂]

private def isSetExtBF' {α : Type*} {k : ℕ} (t : L_ext.Term (α ⊕ Fin k)) :
    L_ext.BoundedFormula α k :=
  (memExtBF (lift1 t) (bvar (Fin.last k))).ex

private lemma realize_cTerm {α : Type*} {k : ℕ} {C : Type*} [L_ext.Structure C]
    (v : α → C) (xs : Fin k → C) :
    (cTerm (α := α) (k := k)).realize (Sum.elim v xs) =
      Structure.funMap (L := L_ext) (n := 0) cSym Fin.elim0 := by
  simp only [cTerm, Term.realize]
  congr 1
  funext i; exact Fin.elim0 i

private lemma realize_memExtBF {α : Type*} {k : ℕ} {C : Type*}
    [L_in.Structure C] [L_ext.Structure C] [lhomExt.IsExpansionOn C]
    {t₁ t₂ : L_ext.Term (α ⊕ Fin k)} {v : α → C} {xs : Fin k → C} :
    (memExtBF t₁ t₂).Realize v xs ↔
      memRel (t₁.realize (Sum.elim v xs)) (t₂.realize (Sum.elim v xs)) := by
  simp only [memExtBF, memRel, BoundedFormula.Realize]
  have h := LHom.map_onRelation (ϕ := lhomExt) (M := C) (n := 2) (R := (() : L_in.Relations 2))
    (x := ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)])
  have hvec : (fun i => Term.realize (Sum.elim v xs) (![t₁, t₂] i)) =
      ![t₁.realize (Sum.elim v xs), t₂.realize (Sum.elim v xs)] := by
    funext i; fin_cases i <;> rfl
  rw [hvec]
  exact iff_of_eq h

private lemma realize_isSetExtBF' {α : Type*} {k : ℕ} {C : Type*}
    [L_in.Structure C] [L_ext.Structure C] [lhomExt.IsExpansionOn C]
    (t : L_ext.Term (α ⊕ Fin k)) (v : α → C) (xs : Fin k → C) :
    (isSetExtBF' t).Realize v xs ↔ IsSet C (t.realize (Sum.elim v xs)) := by
  simp [isSetExtBF', IsSet, realize_memExtBF, realize_lift1]

/-- `L_ext`-sentence asserting `ψ(c)`. -/
private def psiOnC (ψ : L_in.Formula (Fin 1)) : L_ext.Sentence :=
  (lhomExt.onFormula ψ).subst (fun _ : Fin 1 => Term.func (L := L_ext) (l := 0) cSym Fin.elim0)

private lemma realize_psiOnC {C : Type*} [L_in.Structure C] [L_ext.Structure C]
    [lhomExt.IsExpansionOn C] (ψ : L_in.Formula (Fin 1)) :
    C ⊨ psiOnC ψ ↔
      ψ.Realize ![Structure.funMap (L := L_ext) (M := C) (n := 0) cSym Fin.elim0] := by
  rw [Sentence.Realize, psiOnC, Formula.Realize, BoundedFormula.realize_subst]
  have h0 :
      BoundedFormula.Realize (lhomExt.onFormula ψ)
        (fun _ : Fin 1 =>
          (Term.func (L := L_ext) (l := 0) cSym Fin.elim0).realize (default : Empty → C))
        default ↔
      Formula.Realize (lhomExt.onFormula ψ)
        (fun _ : Fin 1 =>
          (Term.func (L := L_ext) (l := 0) cSym Fin.elim0).realize (default : Empty → C)) := by
    simp only [Formula.Realize]
  rw [h0, LHom.realize_onFormula]
  have h1 : (fun _ : Fin 1 =>
      (Term.func (L := L_ext) (l := 0) cSym Fin.elim0).realize (default : Empty → C)) =
      ![Structure.funMap (L := L_ext) (M := C) (n := 0) cSym Fin.elim0] := by
    funext i; fin_cases i
    simp only [Term.realize]
    congr 1; funext j; exact Fin.elim0 j
  rw [h1]

/-- `L_ext`-sentence asserting that `c` is not defined over `SetUniverse` by `spec`. -/
private def notDefBySentence (spec : FormulaSpec) : L_ext.Sentence :=
  let m := spec.1
  let φRel : L_ext.BoundedFormula Empty (m + 1) :=
    BoundedFormula.relabel (β := Empty) (n := m + 1) (k := 0)
      (fun j : Fin (m + 1) => Sum.inr (Fin.cases (Fin.last m) Fin.castSucc j))
      (lhomExt.onFormula (relativizeToSets spec.2))
  let body : L_ext.BoundedFormula Empty m :=
    (allSetsBF (fun t => isSetExtBF' t) m).imp
      ((isSetExtBF' (bvar (Fin.last m)) ⊓
        ((memExtBF (bvar (Fin.last m)) cTerm).iff φRel).not).ex)
  body.alls

private lemma realize_notDefBySentence {C : Type*} [L_in.Structure C] [L_ext.Structure C]
    [lhomExt.IsExpansionOn C] (spec : FormulaSpec) :
    C ⊨ notDefBySentence spec ↔
      ∀ params : Fin spec.1 → SetUniverse C, ∃ y : SetUniverse C,
        ¬ (memRel y.1 (Structure.funMap (L := L_ext) (M := C) (n := 0) cSym Fin.elim0) ↔
            spec.2.Realize (Fin.cons y params)) := by
  simp only [Sentence.Realize, notDefBySentence, BoundedFormula.realize_alls,
    BoundedFormula.realize_imp, realize_allSetsBF (P := IsSet C) realize_isSetExtBF',
    BoundedFormula.realize_ex, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    BoundedFormula.realize_iff, realize_isSetExtBF', realize_memExtBF, realize_cTerm,
    realize_bvar_last]
  have hrel : ∀ (params : Fin spec.1 → SetUniverse C) (y : SetUniverse C),
      (BoundedFormula.relabel (β := Empty) (n := spec.1 + 1) (k := 0)
          (fun j : Fin (spec.1 + 1) => Sum.inr (Fin.cases (Fin.last spec.1) Fin.castSucc j))
          (lhomExt.onFormula (relativizeToSets spec.2))).Realize
          (default : Empty → C) (Fin.snoc (fun i => (params i).1) y.1) ↔
        spec.2.Realize (Fin.cons y params) := by
    intro params y
    rw [BoundedFormula.realize_relabel]
    have h1 :
        Sum.elim (default : Empty → C)
          (Fin.snoc (fun i => (params i).1) y.1 ∘ Fin.castAdd 0) ∘
          (fun j : Fin (spec.1 + 1) => Sum.inr (Fin.cases (Fin.last spec.1) Fin.castSucc j)) =
        Fin.cons y.1 (fun i => (params i).1) := by
      funext j
      refine Fin.cases ?_ ?_ j <;> simp
    have h2 : Fin.snoc (fun i => (params i).1) y.1 ∘
        (Fin.natAdd (spec.1 + 1) : Fin 0 → Fin (spec.1 + 1)) = default := by
      funext i; exact Fin.elim0 i
    rw [h1, h2]
    have h0 :
        BoundedFormula.Realize (lhomExt.onFormula (relativizeToSets spec.2))
          (Fin.cons y.1 (fun i => (params i).1)) default ↔
        Formula.Realize (lhomExt.onFormula (relativizeToSets spec.2))
          (Fin.cons y.1 (fun i => (params i).1)) := by
      simp only [Formula.Realize]
    rw [h0, LHom.realize_onFormula]
    exact realize_relativizeToSets spec.2 y params
  constructor
  · intro h params
    obtain ⟨y, hy, hnot⟩ := h (fun i => (params i).1) (fun i => (params i).2)
    refine ⟨⟨y, hy⟩, ?_⟩
    rwa [hrel params ⟨y, hy⟩] at hnot
  · intro h xs hxs
    let params : Fin spec.1 → SetUniverse C := fun i => ⟨xs i, hxs i⟩
    obtain ⟨y, hnot⟩ := h params
    refine ⟨y.1, y.2, ?_⟩
    rwa [hrel params y]

private lemma disproof_main :
    ¬ (∃ ψ : L_in.Formula (Fin 1),
        ∀ (C : Type) [L_in.Structure C], ModelsNBG C →
          ∀ X : C, ψ.Realize ![X] ↔ IsSetDefinable C X) := by
  intro hmain
  obtain ⟨ψ, hψ⟩ := hmain
  -- Step 1: obtain a `Type 0` model `M0` of `L_in.completeTheory C0`.
  have : Nonempty C0 := ⟨∅⟩
  have hC0_sat : (L_in.completeTheory C0).IsSatisfiable :=
    Theory.Model.isSatisfiable C0
  obtain ⟨M0⟩ := hC0_sat
  have : M0 ⊨ L_in.completeTheory C0 := M0.is_model
  have hNBG_M0 : ModelsNBG M0 := modelsNBG_of_completeTheory modelsNBG_C0
  -- Step 2: form the extended theory `T` in `L_ext = L_in[[Unit]]`.
  let T : L_ext.Theory :=
    lhomExt.onTheory (L_in.completeTheory C0) ∪
      {psiOnC ψ} ∪
      Set.range notDefBySentence
  -- Step 3: prove `T` is finitely satisfiable using `M0` and diagonalization.
  have hT_fin : T.IsFinitelySatisfiable := by
    intro T0 hT0
    classical
    -- Collect the finite list of `FormulaSpec`s whose `notDefBySentence` lies in `T0`.
    let notDefFin := T0.filter (fun s => ∃ spec : FormulaSpec, notDefBySentence spec = s)
    let specs : List FormulaSpec :=
      notDefFin.toList.map (fun s =>
        if h : ∃ spec : FormulaSpec, notDefBySentence spec = s then Classical.choose h
        else ⟨0, ⊥⟩)
    let indexed : List (ℕ × FormulaSpec) := specs.zipIdx.map (fun p => (p.2, p.1))
    have hnodup : (indexed.map Prod.fst).Nodup := by
      have hmap : indexed.map Prod.fst = List.range' 0 specs.length := by
        simp [indexed, List.map_map, Function.comp_def]
      rw [hmap]
      exact List.nodup_range'
    let δ : L_in.Formula (Fin 1) := diagListFormula indexed
    -- Build the class `D : M0` defined by `δ` via predicative class comprehension.
    obtain ⟨D, hD⟩ := hNBG_M0.predicativeComprehension 0 δ Fin.elim0
    have hD_set : ∀ y : SetUniverse M0, memRel y.1 D ↔ δ.Realize ![y] := by
      intro y
      rw [hD y.1]
      have hcons : Fin.cons (α := fun _ => M0) y.1 (Fin.elim0 : Fin 0 → M0) =
          Fin.cons (α := fun _ => M0) y.1
            (fun i : Fin 0 => ((Fin.elim0 : Fin 0 → SetUniverse M0) i).1) := by
        funext j; fin_cases j; rfl
      have hcons' : Fin.cons (α := fun _ => SetUniverse M0) y
          (Fin.elim0 : Fin 0 → SetUniverse M0) = ![y] := by
        funext j; fin_cases j; rfl
      rw [hcons, realize_relativizeToSets, hcons']
      exact ⟨fun h => h.2, fun h => ⟨y.2, h⟩⟩
    -- Since `D` is set-definable in `M0 : Type 0`, `hψ` yields `ψ.Realize ![D]`.
    have hD_def : IsSetDefinable M0 D := ⟨0, δ, Fin.elim0, fun y => by
      have hcons' : Fin.cons (α := fun _ => SetUniverse M0) y
          (Fin.elim0 : Fin 0 → SetUniverse M0) = ![y] := by
        funext j; fin_cases j; rfl
      rw [hcons']
      exact hD_set y⟩
    have hψD : ψ.Realize ![D] := (hψ M0 hNBG_M0 D).mpr hD_def
    -- Expand `M0` to `L_ext` by interpreting the constant `()` as `D`.
    let : (constantsOn Unit).Structure M0 := constantsOn.structure (fun _ => D)
    have : Nonempty M0 := ⟨D⟩
    have hM0_T0 : M0 ⊨ (T0 : L_ext.Theory) := by
      refine ⟨fun s hs => ?_⟩
      have hsT : s ∈ T := hT0 hs
      rcases hsT with (hs1 | hs2) | hs3
      · rcases hs1 with ⟨s₀, hs₀, rfl⟩
        rw [LHom.realize_onSentence]
        exact (realize_iff_of_model_completeTheory C0 M0 s₀).mpr hs₀
      · rw [Set.mem_singleton_iff] at hs2
        subst hs2
        rw [realize_psiOnC]
        exact hψD
      · rcases hs3 with ⟨spec₀, rfl⟩
        have hmem_filt : notDefBySentence spec₀ ∈ notDefFin :=
          Finset.mem_filter.mpr ⟨hs, spec₀, rfl⟩
        have hmem_list : notDefBySentence spec₀ ∈ notDefFin.toList :=
          Finset.mem_toList.mpr hmem_filt
        have hex : ∃ spec : FormulaSpec, notDefBySentence spec = notDefBySentence spec₀ :=
          ⟨spec₀, rfl⟩
        let spec₁ := Classical.choose hex
        have hspec₁_eq : notDefBySentence spec₁ = notDefBySentence spec₀ :=
          Classical.choose_spec hex
        rw [← hspec₁_eq]
        have hspec₁_mem : spec₁ ∈ specs := by
          refine List.mem_map.mpr ⟨notDefBySentence spec₀, hmem_list, ?_⟩
          simp [spec₁, hex]
        obtain ⟨idx, hidx⟩ : ∃ idx : ℕ, (idx, spec₁) ∈ indexed := by
          obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hspec₁_mem
          refine ⟨i, List.mem_map.mpr ⟨(spec₁, i), ?_, rfl⟩⟩
          have hzi : specs.zipIdx[i]'(by simpa using hi) = (spec₁, i) := by
            simp [hget]
          rw [← hzi]
          exact List.getElem_mem _
        have hC0_dis : C0 ⊨ disagreeSentence δ spec₁ :=
          C0_models_disagreeSentence indexed hnodup (idx, spec₁) hidx
        have hM0_dis : M0 ⊨ disagreeSentence δ spec₁ :=
          (realize_iff_of_model_completeTheory C0 M0 _).mpr hC0_dis
        rw [realize_disagreeSentence] at hM0_dis
        rw [realize_notDefBySentence]
        intro params
        obtain ⟨y, hnot⟩ := hM0_dis params
        refine ⟨y, ?_⟩
        change ¬ (memRel y.1 D ↔ spec₁.2.Realize (Fin.cons y params))
        rwa [hD_set y]
    exact Theory.Model.isSatisfiable M0
  -- Step 4: apply Compactness to obtain a `Type 0` model `M1` of `T`.
  obtain ⟨M1⟩ := Theory.isSatisfiable_iff_isFinitelySatisfiable.mpr hT_fin
  have : M1 ⊨ T := M1.is_model
  let : L_in.Structure M1 := lhomExt.reduct M1
  have : lhomExt.IsExpansionOn M1 := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hM1_C0 : M1 ⊨ L_in.completeTheory C0 := by
    refine ⟨fun s hs => ?_⟩
    have hmem : lhomExt.onSentence s ∈ T :=
      Or.inl (Or.inl ⟨s, hs, rfl⟩)
    have hsat : M1 ⊨ lhomExt.onSentence s := Theory.realize_sentence_of_mem T hmem
    rwa [LHom.realize_onSentence] at hsat
  have hNBG_M1 : ModelsNBG M1 := modelsNBG_of_completeTheory modelsNBG_C0
  -- Step 5: derive contradiction for `c^{M1}`.
  let cVal : M1 := Structure.funMap (L := L_ext) (n := 0) cSym Fin.elim0
  have hM1_psi : M1 ⊨ psiOnC ψ :=
    Theory.realize_sentence_of_mem T (Or.inl (Or.inr (Set.mem_singleton _)))
  have hψ_c : ψ.Realize ![cVal] := (realize_psiOnC ψ).mp hM1_psi
  have hc_def : IsSetDefinable M1 cVal := (hψ M1 hNBG_M1 cVal).mp hψ_c
  obtain ⟨n, φ, params, hparams⟩ := hc_def
  have hM1_notDef : M1 ⊨ notDefBySentence ⟨n, φ⟩ :=
    Theory.realize_sentence_of_mem T (Or.inr ⟨⟨n, φ⟩, rfl⟩)
  obtain ⟨y, hnot⟩ := (realize_notDefBySentence ⟨n, φ⟩).mp hM1_notDef params
  exact hnot (hparams y)

end MO439432Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_439432.main) :=
  MO439432Proof.disproof_main
