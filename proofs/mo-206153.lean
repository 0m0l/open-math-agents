import OMAStatements.S_mo_206153

namespace OMA.P_mo_206153

open OMA.S_mo_206153

universe u v w

/-! ### Section 1: Basic order lemmas, non-dependent snoc, and formula connectives -/

private def snoc {α : Type u} {k : ℕ} (f : Fin k → α) (a : α) : Fin (k + 1) → α :=
  Fin.lastCases a f

private lemma snoc_last {α : Type u} {k : ℕ} (f : Fin k → α) (a : α) :
    snoc f a (Fin.last k) = a :=
  Fin.lastCases_last

private lemma snoc_castSucc {α : Type u} {k : ℕ} (f : Fin k → α) (a : α) (i : Fin k) :
    snoc f a i.castSucc = f i :=
  Fin.lastCases_castSucc i

private lemma finMax_const_one : ∀ k : ℕ, finMax (fun _ : Fin k => 1) = 1
  | 0 => rfl
  | k + 1 => by
      simp [finMax, finMax_const_one k]

private lemma order_ind_le_two : ((HType.ind).order : ℕ∞) ≤ 2 := by
  simp [HType.order]

private lemma order_rel_ind_le_two (k : ℕ) :
    ((HType.rel k (fun _ => HType.ind)).order : ℕ∞) ≤ 2 := by
  have h : (HType.rel k (fun _ => HType.ind)).order = 2 := by
    simp [HType.order, finMax_const_one]
  rw [h]
  simp

private def fNot {n : ℕ∞} {L : FirstOrder.Language.{u, v}} {Γ : List HType}
    (φ : Formula n L Γ) : Formula n L Γ :=
  Formula.imp φ Formula.falsum

private def fTop {n : ℕ∞} {L : FirstOrder.Language.{u, v}} {Γ : List HType} :
    Formula n L Γ :=
  Formula.imp Formula.falsum Formula.falsum

private def fAnd {n : ℕ∞} {L : FirstOrder.Language.{u, v}} {Γ : List HType}
    (φ ψ : Formula n L Γ) : Formula n L Γ :=
  Formula.imp (Formula.imp φ (Formula.imp ψ Formula.falsum)) Formula.falsum

private def fIff {n : ℕ∞} {L : FirstOrder.Language.{u, v}} {Γ : List HType}
    (φ ψ : Formula n L Γ) : Formula n L Γ :=
  fAnd (Formula.imp φ ψ) (Formula.imp ψ φ)

private def fEx {n : ℕ∞} {L : FirstOrder.Language.{u, v}} {Γ : List HType}
    (t : HType) (ht : (t.order : ℕ∞) ≤ n) (φ : Formula n L (t :: Γ)) : Formula n L Γ :=
  fNot (Formula.all t ht (fNot φ))

private def fAllList {n : ℕ∞} {L : FirstOrder.Language.{u, v}} {Γ : List HType} :
    List (Formula n L Γ) → Formula n L Γ
  | [] => fTop
  | φ :: φs => fAnd φ (fAllList φs)

private lemma fTop_realize {n : ℕ∞} {L : FirstOrder.Language.{u, v}}
    {M : Type w} [L.Structure M] {Γ : List HType} {ρ : Env M Γ} :
    (fTop (n := n) (L := L) (Γ := Γ)).Realize ρ ↔ True := by
  simp [fTop, Formula.Realize]

private lemma fAnd_realize {n : ℕ∞} {L : FirstOrder.Language.{u, v}}
    {M : Type w} [L.Structure M] {Γ : List HType} {ρ : Env M Γ} {φ ψ : Formula n L Γ} :
    (fAnd φ ψ).Realize ρ ↔ φ.Realize ρ ∧ ψ.Realize ρ := by
  simp only [fAnd, Formula.Realize]
  tauto

private lemma fIff_realize {n : ℕ∞} {L : FirstOrder.Language.{u, v}}
    {M : Type w} [L.Structure M] {Γ : List HType} {ρ : Env M Γ} {φ ψ : Formula n L Γ} :
    (fIff φ ψ).Realize ρ ↔ (φ.Realize ρ ↔ ψ.Realize ρ) := by
  simp only [fIff, fAnd_realize, Formula.Realize]
  tauto

private lemma fEx_realize {n : ℕ∞} {L : FirstOrder.Language.{u, v}}
    {M : Type w} [L.Structure M] {Γ : List HType} {ρ : Env M Γ}
    {t : HType} {ht : (t.order : ℕ∞) ≤ n} {φ : Formula n L (t :: Γ)} :
    (fEx t ht φ).Realize ρ ↔ ∃ a : HType.Denote M t, φ.Realize (Env.cons a ρ) := by
  simp only [fEx, fNot, Formula.Realize]
  constructor
  · intro h
    by_contra hne
    apply h
    intro a ha
    exact hne ⟨a, ha⟩
  · rintro ⟨a, ha⟩ hall
    exact hall a ha

private lemma fAllList_realize {n : ℕ∞} {L : FirstOrder.Language.{u, v}}
    {M : Type w} [L.Structure M] {Γ : List HType} {ρ : Env M Γ}
    {φs : List (Formula n L Γ)} :
    (fAllList φs).Realize ρ ↔ ∀ φ ∈ φs, φ.Realize ρ := by
  induction φs with
  | nil => simp [fAllList, fTop_realize]
  | cons φ φs ih =>
      simp only [fAllList, fAnd_realize, ih, List.mem_cons, forall_eq_or_imp]

private lemma var_mem {Γ : List HType} {t : HType} (v : Var Γ t) : t ∈ Γ := by
  induction v with
  | here => simp
  | there _ ih => exact List.mem_cons_of_mem _ ih

/-! ### Section 2: Emulation language, translation, and structural axioms -/

/-- Relations of the expanded first-order vocabulary used to emulate higher-order logic inside
second-order logic: original relations, sort predicates, and membership relations. -/
private inductive EmulRel (L : FirstOrder.Language.{u, u}) : ℕ → Type u
  | orig {k : ℕ} : L.Relations k → EmulRel L k
  | sort : HType → EmulRel L 1
  | mem (k : ℕ) (ts : Fin k → HType) : EmulRel L (k + 1)

private def emulLang (L : FirstOrder.Language.{u, u}) : FirstOrder.Language.{u, u} where
  Functions := L.Functions
  Relations := EmulRel L

private def sortPred (L : FirstOrder.Language.{u, u}) (D : Type u) [(emulLang L).Structure D]
    (t : HType) (d : D) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := emulLang L) (EmulRel.sort t) (fun _ => d)

private def memPred (L : FirstOrder.Language.{u, u}) (D : Type u) [(emulLang L).Structure D]
    {k : ℕ} (ts : Fin k → HType) (xs : Fin (k + 1) → D) : Prop :=
  FirstOrder.Language.Structure.RelMap (L := emulLang L) (EmulRel.mem k ts) xs

/-- Map a first-order term across a function-symbol map and a variable map. -/
private def mapTerm {L₁ : FirstOrder.Language.{u, u}} {L₂ : FirstOrder.Language.{v, v}}
    {α β : Type} (ff : ∀ {k : ℕ}, L₁.Functions k → L₂.Functions k) (fv : α → β) :
    L₁.Term α → L₂.Term β
  | .var a => .var (fv a)
  | .func f args => .func (ff f) (fun i => mapTerm ff fv (args i))

private def trVar : {Γ : List HType} → {t : HType} →
    Var Γ t → Var (List.replicate Γ.length HType.ind) HType.ind
  | _ :: _, _, .here => .here
  | _ :: _, _, .there v => .there (trVar v)

private def trTerm {L : FirstOrder.Language.{u, u}} {Γ : List HType} :
    L.Term (Var Γ HType.ind) →
      (emulLang L).Term (Var (List.replicate Γ.length HType.ind) HType.ind) :=
  mapTerm (L₁ := L) (L₂ := emulLang L) (fun f => f) trVar

private def trHTerm {L : FirstOrder.Language.{u, u}} {Γ : List HType} :
    {t : HType} → HTerm L Γ t →
      (emulLang L).Term (Var (List.replicate Γ.length HType.ind) HType.ind)
  | .ind, .ind tm => trTerm tm
  | .rel _ _, .rel v => FirstOrder.Language.Term.var (trVar v)

/-- Translate any formula of `n`-th order logic into a (first-order) formula of second-order logic
over `emulLang L`. -/
private def trFormula {n : ℕ∞} {L : FirstOrder.Language.{u, u}} :
    {Γ : List HType} → Formula n L Γ →
      Formula 2 (emulLang L) (List.replicate Γ.length HType.ind)
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (trFormula φ) (trFormula ψ)
  | _, .equal t₁ t₂ => .equal (HTerm.ind (trHTerm t₁)) (HTerm.ind (trHTerm t₂))
  | _, .rel r args => .rel (EmulRel.orig r) (fun i => trTerm (args i))
  | _, .app (k := k) (ts := ts) r args =>
      .rel (EmulRel.mem k ts)
        (snoc (fun i => trHTerm (args i)) (FirstOrder.Language.Term.var (trVar r)))
  | _, .all t _ φ =>
      .all HType.ind order_ind_le_two
        (.imp
          (.rel (EmulRel.sort t) (fun _ => FirstOrder.Language.Term.var .here))
          (trFormula φ))

private def indVar : (k : ℕ) → (Γ : List HType) →
    Fin k → Var (List.replicate k HType.ind ++ Γ) HType.ind
  | 0, _, i => Fin.elim0 i
  | k + 1, Γ, i => Fin.lastCases .here (fun j => .there (indVar k Γ j)) i

private def varShift : (k : ℕ) → (Γ : List HType) → {t : HType} →
    Var Γ t → Var (List.replicate k HType.ind ++ Γ) t
  | 0, _, _, v => v
  | k + 1, Γ, _, v => .there (varShift k Γ v)

private def envSnocInd {D : Type u} : {k : ℕ} → {Γ : List HType} →
    (Fin k → D) → Env D Γ → Env D (List.replicate k HType.ind ++ Γ)
  | 0, _, _, ρ => ρ
  | k + 1, _, xs, ρ =>
      Env.cons (t := HType.ind) (xs (Fin.last k)) (envSnocInd (fun i => xs i.castSucc) ρ)

private lemma envSnocInd_indVar {D : Type u} :
    ∀ (k : ℕ) (Γ : List HType) (xs : Fin k → D) (ρ : Env D Γ) (i : Fin k),
      (envSnocInd xs ρ (indVar k Γ i) : D) = xs i
  | 0, _, _, _, i => Fin.elim0 i
  | k + 1, Γ, xs, ρ, i => by
      refine Fin.lastCases ?_ ?_ i
      · simp only [indVar, Fin.lastCases_last, envSnocInd]
        rfl
      · intro j
        simp only [indVar, Fin.lastCases_castSucc, envSnocInd, Env.cons]
        exact envSnocInd_indVar k Γ (fun m => xs m.castSucc) ρ j

private lemma envSnocInd_varShift {D : Type u} :
    ∀ (k : ℕ) (Γ : List HType) {t : HType} (xs : Fin k → D) (ρ : Env D Γ) (v : Var Γ t),
      envSnocInd xs ρ (varShift k Γ v) = ρ v
  | 0, _, _, _, _, _ => rfl
  | k + 1, Γ, _, xs, ρ, v => by
      simp only [varShift, envSnocInd, Env.cons]
      exact envSnocInd_varShift k Γ (fun m => xs m.castSucc) ρ v

private lemma envSnocInd_snoc {D : Type u} {k : ℕ} {Γ : List HType}
    (xs' : Fin k → D) (x : D) (ρ : Env D Γ) :
    @envSnocInd D (k + 1) Γ (snoc xs' x) ρ =
      @Env.cons D (List.replicate k HType.ind ++ Γ) HType.ind x (envSnocInd xs' ρ) := by
  funext t v
  simp only [envSnocInd, snoc_last, snoc_castSucc]

private def allSorted {L : FirstOrder.Language.{u, u}} :
    {k : ℕ} → (ts : Fin k → HType) → {Γ : List HType} →
    Formula 2 (emulLang L) (List.replicate k HType.ind ++ Γ) →
    Formula 2 (emulLang L) Γ
  | 0, _, _, φ => φ
  | k + 1, ts, Γ, φ =>
      allSorted (fun i : Fin k => ts i.castSucc) (Γ := Γ)
        (Formula.all HType.ind order_ind_le_two
          (Formula.imp
            (Formula.rel (EmulRel.sort (ts (Fin.last k)))
              (fun _ => FirstOrder.Language.Term.var .here))
            φ))

private lemma allSorted_realize {L : FirstOrder.Language.{u, u}}
    {D : Type u} [(emulLang L).Structure D] :
    ∀ {k : ℕ} (ts : Fin k → HType) {Γ : List HType} (ρ : Env D Γ)
      (φ : Formula 2 (emulLang L) (List.replicate k HType.ind ++ Γ)),
      (allSorted ts φ).Realize ρ ↔
        ∀ xs : Fin k → D, (∀ i : Fin k, sortPred L D (ts i) (xs i)) →
          φ.Realize (envSnocInd xs ρ)
  | 0, _, _, ρ, φ => by
      constructor
      · intro h _ _
        exact h
      · intro h
        exact h Fin.elim0 (fun i => Fin.elim0 i)
  | k + 1, ts, Γ, ρ, φ => by
      rw [allSorted, allSorted_realize (fun i : Fin k => ts i.castSucc) ρ]
      constructor
      · intro h xs hxs
        have h1 := h (fun i => xs i.castSucc) (fun i => hxs i.castSucc)
        exact h1 (xs (Fin.last k)) (hxs (Fin.last k))
      · intro h xs' hxs' (x : D) hx
        have hsnoc : ∀ i : Fin (k + 1), sortPred L D (ts i) (snoc xs' x i) := by
          intro i
          refine Fin.lastCases ?_ ?_ i
          · rw [snoc_last]
            exact hx
          · intro j
            rw [snoc_castSucc]
            exact hxs' j
        have hres := h (snoc xs' x) hsnoc
        rw [envSnocInd_snoc] at hres
        exact hres

/-- Base domain nonemptiness axiom: `∃ x, U_ind(x)`. -/
private def baseNonemptyAxiom {L : FirstOrder.Language.{u, u}} : Sentence 2 (emulLang L) :=
  fEx HType.ind order_ind_le_two
    (Formula.rel (EmulRel.sort HType.ind) (fun _ => FirstOrder.Language.Term.var .here))

private lemma baseNonemptyAxiom_realize {L : FirstOrder.Language.{u, u}}
    {D : Type u} [(emulLang L).Structure D] :
    (baseNonemptyAxiom (L := L)).Realize (M := D) Env.nil ↔
      ∃ d : D, sortPred L D HType.ind d := by
  simp only [baseNonemptyAxiom, fEx_realize, Formula.Realize, sortPred,
    FirstOrder.Language.Term.realize, Env.cons]
  exact Iff.rfl

/-- Closure of `U_ind` under a function symbol `f` of `L`. -/
private def funClosedAxiom {L : FirstOrder.Language.{u, u}} {k : ℕ} (f : L.Functions k) :
    Sentence 2 (emulLang L) :=
  allSorted (fun _ : Fin k => HType.ind) (Γ := [])
    (Formula.rel (EmulRel.sort HType.ind)
      (fun _ => FirstOrder.Language.Term.func f
        (fun i => FirstOrder.Language.Term.var (indVar k [] i))))

private lemma funClosedAxiom_realize {L : FirstOrder.Language.{u, u}}
    {D : Type u} [(emulLang L).Structure D] {k : ℕ} (f : L.Functions k) :
    (funClosedAxiom f).Realize (M := D) Env.nil ↔
      ∀ xs : Fin k → D, (∀ i : Fin k, sortPred L D HType.ind (xs i)) →
        sortPred L D HType.ind
          (FirstOrder.Language.Structure.funMap (L := emulLang L) f xs) := by
  rw [funClosedAxiom, allSorted_realize]
  constructor <;> intro h xs hxs
  · have h1 := h xs hxs
    simpa [Formula.Realize, sortPred, FirstOrder.Language.Term.realize, envSnocInd_indVar] using h1
  · have h1 := h xs hxs
    simpa [Formula.Realize, sortPred, FirstOrder.Language.Term.realize, envSnocInd_indVar] using h1

/-- Extensionality predicate for a relation type `HType.rel k ts` in a model `D`. -/
private def ExtHolds (L : FirstOrder.Language.{u, u}) (D : Type u) [(emulLang L).Structure D]
    {k : ℕ} (ts : Fin k → HType) : Prop :=
  ∀ y₁ : D, sortPred L D (.rel k ts) y₁ →
    ∀ y₂ : D, sortPred L D (.rel k ts) y₂ →
      (∀ xs : Fin k → D, (∀ i : Fin k, sortPred L D (ts i) (xs i)) →
        (memPred L D ts (snoc xs y₁) ↔ memPred L D ts (snoc xs y₂))) →
      y₁ = y₂

private def extAxiom {L : FirstOrder.Language.{u, u}} {k : ℕ} (ts : Fin k → HType) :
    Sentence 2 (emulLang L) :=
  Formula.all HType.ind order_ind_le_two
    (Formula.imp
      (Formula.rel (EmulRel.sort (.rel k ts)) (fun _ => FirstOrder.Language.Term.var .here))
      (Formula.all HType.ind order_ind_le_two
        (Formula.imp
          (Formula.rel (EmulRel.sort (.rel k ts)) (fun _ => FirstOrder.Language.Term.var .here))
          (Formula.imp
            (allSorted ts (Γ := [HType.ind, HType.ind])
              (fIff
                (Formula.rel (EmulRel.mem k ts)
                  (snoc
                    (fun i => FirstOrder.Language.Term.var (indVar k [HType.ind, HType.ind] i))
                    (FirstOrder.Language.Term.var
                      (varShift k [HType.ind, HType.ind] (.there .here)))))
                (Formula.rel (EmulRel.mem k ts)
                  (snoc
                    (fun i => FirstOrder.Language.Term.var (indVar k [HType.ind, HType.ind] i))
                    (FirstOrder.Language.Term.var
                      (varShift k [HType.ind, HType.ind] .here))))))
            (Formula.equal
              (HTerm.ind (FirstOrder.Language.Term.var (.there .here)))
              (HTerm.ind (FirstOrder.Language.Term.var .here)))))))

private lemma extAxiom_realize {L : FirstOrder.Language.{u, u}}
    {D : Type u} [(emulLang L).Structure D] {k : ℕ} (ts : Fin k → HType) :
    (extAxiom (L := L) ts).Realize (M := D) Env.nil ↔ ExtHolds L D ts := by
  simp only [extAxiom, ExtHolds, Formula.Realize, allSorted_realize, fIff_realize]
  refine forall_congr' fun (y₁ : D) => imp_congr_right fun _ => forall_congr' fun (y₂ : D) =>
    imp_congr_right fun _ => imp_congr ?_ ?_
  · refine forall_congr' fun xs => imp_congr_right fun _ => ?_
    have h1 :
        (fun i : Fin (k + 1) =>
          FirstOrder.Language.Term.realize (L := emulLang L) (M := D)
            (fun v : Var _ HType.ind =>
              envSnocInd xs
                (Env.cons (t := HType.ind) y₂ (Env.cons (t := HType.ind) y₁ Env.nil)) v)
            (snoc
              (fun j : Fin k => FirstOrder.Language.Term.var (indVar k [HType.ind, HType.ind] j))
              (FirstOrder.Language.Term.var
                (varShift k [HType.ind, HType.ind] (.there .here))) i)) =
        snoc xs y₁ := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [snoc_last, FirstOrder.Language.Term.realize, envSnocInd_varShift]
        rfl
      · intro j
        simp only [snoc_castSucc, FirstOrder.Language.Term.realize]
        exact envSnocInd_indVar k [HType.ind, HType.ind] xs _ j
    have h2 :
        (fun i : Fin (k + 1) =>
          FirstOrder.Language.Term.realize (L := emulLang L) (M := D)
            (fun v : Var _ HType.ind =>
              envSnocInd xs
                (Env.cons (t := HType.ind) y₂ (Env.cons (t := HType.ind) y₁ Env.nil)) v)
            (snoc
              (fun j : Fin k => FirstOrder.Language.Term.var (indVar k [HType.ind, HType.ind] j))
              (FirstOrder.Language.Term.var
                (varShift k [HType.ind, HType.ind] .here)) i)) =
        snoc xs y₂ := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [snoc_last, FirstOrder.Language.Term.realize, envSnocInd_varShift]
        rfl
      · intro j
        simp only [snoc_castSucc, FirstOrder.Language.Term.realize]
        exact envSnocInd_indVar k [HType.ind, HType.ind] xs _ j
    simp only [memPred, h1, h2]
  · exact Iff.rfl

/-- Second-order comprehension predicate for a relation type `HType.rel k ts` in a model `D`. -/
private def CompHolds (L : FirstOrder.Language.{u, u}) (D : Type u) [(emulLang L).Structure D]
    {k : ℕ} (ts : Fin k → HType) : Prop :=
  ∀ R : (Fin k → D) → Prop,
    ∃ y : D, sortPred L D (.rel k ts) y ∧
      ∀ xs : Fin k → D, (∀ i : Fin k, sortPred L D (ts i) (xs i)) →
        (memPred L D ts (snoc xs y) ↔ R xs)

private def compAxiom {L : FirstOrder.Language.{u, u}} {k : ℕ} (ts : Fin k → HType) :
    Sentence 2 (emulLang L) :=
  Formula.all (.rel k (fun _ => HType.ind)) (order_rel_ind_le_two k)
    (fEx HType.ind order_ind_le_two
      (fAnd
        (Formula.rel (EmulRel.sort (.rel k ts)) (fun _ => FirstOrder.Language.Term.var .here))
        (allSorted ts (Γ := [HType.ind, .rel k (fun _ => HType.ind)])
          (fIff
            (Formula.rel (EmulRel.mem k ts)
              (snoc
                (fun i => FirstOrder.Language.Term.var
                  (indVar k [HType.ind, .rel k (fun _ => HType.ind)] i))
                (FirstOrder.Language.Term.var
                  (varShift k [HType.ind, .rel k (fun _ => HType.ind)] .here))))
            (Formula.app
              (varShift k [HType.ind, .rel k (fun _ => HType.ind)] (.there .here))
              (fun i => HTerm.ind (FirstOrder.Language.Term.var
                (indVar k [HType.ind, .rel k (fun _ => HType.ind)] i))))))))

private lemma compAxiom_realize {L : FirstOrder.Language.{u, u}}
    {D : Type u} [(emulLang L).Structure D] {k : ℕ} (ts : Fin k → HType) :
    (compAxiom (L := L) ts).Realize (M := D) Env.nil ↔ CompHolds L D ts := by
  simp only [compAxiom, CompHolds, Formula.Realize, fEx_realize, fAnd_realize,
    allSorted_realize, fIff_realize]
  refine forall_congr' fun R => exists_congr fun (y : D) => and_congr ?_ ?_
  · exact Iff.rfl
  · refine forall_congr' fun xs => imp_congr_right fun _ => ?_
    have h1 :
        (fun i : Fin (k + 1) =>
          FirstOrder.Language.Term.realize (L := emulLang L) (M := D)
            (fun v : Var _ HType.ind =>
              envSnocInd xs
                (Env.cons (t := HType.ind) y
                  (Env.cons (t := .rel k (fun _ => HType.ind)) R Env.nil)) v)
            (snoc
              (fun j : Fin k => FirstOrder.Language.Term.var
                (indVar k [HType.ind, .rel k (fun _ => HType.ind)] j))
              (FirstOrder.Language.Term.var
                (varShift k [HType.ind, .rel k (fun _ => HType.ind)] .here)) i)) =
        snoc xs y := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [snoc_last, FirstOrder.Language.Term.realize, envSnocInd_varShift]
        rfl
      · intro j
        simp only [snoc_castSucc, FirstOrder.Language.Term.realize]
        exact envSnocInd_indVar k [HType.ind, .rel k (fun _ => HType.ind)] xs _ j
    have h2 :
        envSnocInd xs
          (Env.cons (t := HType.ind) y
            (Env.cons (t := .rel k (fun _ => HType.ind)) R Env.nil))
          (varShift k [HType.ind, .rel k (fun _ => HType.ind)] (.there .here))
          (fun i =>
            (HTerm.ind (L := emulLang L)
              (FirstOrder.Language.Term.var
                (indVar k [HType.ind, .rel k (fun _ => HType.ind)] i))).realize
              (envSnocInd xs
                (Env.cons (t := HType.ind) y
                  (Env.cons (t := .rel k (fun _ => HType.ind)) R Env.nil)))) =
        R xs := by
      rw [envSnocInd_varShift]
      have harg :
          (fun i : Fin k =>
            (HTerm.ind (L := emulLang L)
              (FirstOrder.Language.Term.var
                (indVar k [HType.ind, .rel k (fun _ => HType.ind)] i))).realize
              (envSnocInd xs
                (Env.cons (t := HType.ind) y
                  (Env.cons (t := .rel k (fun _ => HType.ind)) R Env.nil)))) = xs := by
        funext i
        exact envSnocInd_indVar k [HType.ind, .rel k (fun _ => HType.ind)] xs
          (Env.cons (t := HType.ind) y (Env.cons (t := .rel k (fun _ => HType.ind)) R Env.nil)) i
      rw [harg]
      rfl
    simp only [memPred, h1, h2]

/-! ### Section 3: Finite support of formulas and the single emulated sentence -/

private def TypeClosed (S : List HType) : Prop :=
  ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ∀ i : Fin k, ts i ∈ S

private def typeClosure : HType → List HType
  | .ind => [.ind]
  | .rel k ts => .rel k ts :: (List.finRange k).flatMap (fun i => typeClosure (ts i))

private lemma mem_typeClosure_self : ∀ t : HType, t ∈ typeClosure t
  | .ind => by simp [typeClosure]
  | .rel _ _ => by simp [typeClosure]

private lemma typeClosure_closed : ∀ t : HType, TypeClosed (typeClosure t)
  | .ind => fun h _ => by
      simp [typeClosure] at h
  | .rel k ts => fun hmem i => by
      simp only [typeClosure, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hmem
      rcases hmem with heq | ⟨j, hj⟩
      · cases heq
        exact List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, mem_typeClosure_self _⟩)
      · exact List.mem_cons_of_mem _
          (List.mem_flatMap.mpr ⟨j, List.mem_finRange j, typeClosure_closed (ts j) hj i⟩)

private lemma typeClosed_append {S₁ S₂ : List HType}
    (h₁ : TypeClosed S₁) (h₂ : TypeClosed S₂) : TypeClosed (S₁ ++ S₂) :=
  fun h i => by
    rcases List.mem_append.mp h with h' | h'
    · exact List.mem_append_left _ (h₁ h' i)
    · exact List.mem_append_right _ (h₂ h' i)

private def formulaTypes {n : ℕ∞} {L : FirstOrder.Language.{u, v}} :
    {Γ : List HType} → Formula n L Γ → List HType
  | _, .falsum => []
  | _, .imp φ ψ => formulaTypes φ ++ formulaTypes ψ
  | _, .equal (t := t) _ _ => typeClosure t
  | _, .rel _ _ => [.ind]
  | _, .app (k := k) (ts := ts) _ _ => typeClosure (.rel k ts)
  | _, .all t _ φ => typeClosure t ++ formulaTypes φ

private lemma formulaTypes_closed {n : ℕ∞} {L : FirstOrder.Language.{u, v}} :
    ∀ {Γ : List HType} (φ : Formula n L Γ), TypeClosed (formulaTypes φ)
  | _, .falsum => fun h => by cases h
  | _, .imp φ ψ => typeClosed_append (formulaTypes_closed φ) (formulaTypes_closed ψ)
  | _, .equal (t := t) _ _ => typeClosure_closed t
  | _, .rel _ _ => fun h _ => by
      simp [formulaTypes] at h
  | _, .app (k := k) (ts := ts) _ _ => typeClosure_closed (.rel k ts)
  | _, .all t _ φ => typeClosed_append (typeClosure_closed t) (formulaTypes_closed φ)

private def termFuns {L : FirstOrder.Language.{u, v}} {α : Type} :
    L.Term α → List (Σ k : ℕ, L.Functions k)
  | .var _ => []
  | .func f args => ⟨_, f⟩ :: (List.finRange _).flatMap (fun i => termFuns (args i))

private def htermFuns {L : FirstOrder.Language.{u, v}} {Γ : List HType} :
    {t : HType} → HTerm L Γ t → List (Σ k : ℕ, L.Functions k)
  | .ind, .ind tm => termFuns tm
  | .rel _ _, .rel _ => []

private def formulaFuns {n : ℕ∞} {L : FirstOrder.Language.{u, v}} :
    {Γ : List HType} → Formula n L Γ → List (Σ k : ℕ, L.Functions k)
  | _, .falsum => []
  | _, .imp φ ψ => formulaFuns φ ++ formulaFuns ψ
  | _, .equal t₁ t₂ => htermFuns t₁ ++ htermFuns t₂
  | _, .rel _ args => (List.finRange _).flatMap (fun i => termFuns (args i))
  | _, .app _ args => (List.finRange _).flatMap (fun i => htermFuns (args i))
  | _, .all _ _ φ => formulaFuns φ

private def formulaRels {n : ℕ∞} {L : FirstOrder.Language.{u, v}} :
    {Γ : List HType} → Formula n L Γ → List (Σ k : ℕ, L.Relations k)
  | _, .falsum => []
  | _, .imp φ ψ => formulaRels φ ++ formulaRels ψ
  | _, .equal _ _ => []
  | _, .rel r _ => [⟨_, r⟩]
  | _, .app _ _ => []
  | _, .all _ _ φ => formulaRels φ

private def typeAxioms {L : FirstOrder.Language.{u, u}} :
    List HType → List (Sentence 2 (emulLang L))
  | [] => []
  | .ind :: ts => typeAxioms ts
  | .rel _ us :: ts => extAxiom us :: compAxiom us :: typeAxioms ts

private lemma mem_typeAxioms_ext {L : FirstOrder.Language.{u, u}} {S : List HType}
    {k : ℕ} {us : Fin k → HType} (h : HType.rel k us ∈ S) :
    extAxiom (L := L) us ∈ typeAxioms (L := L) S := by
  induction S with
  | nil => cases h
  | cons t ts ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · simp [typeAxioms]
      · cases t with
        | ind => exact ih h'
        | rel _ _ =>
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h'))

private lemma mem_typeAxioms_comp {L : FirstOrder.Language.{u, u}} {S : List HType}
    {k : ℕ} {us : Fin k → HType} (h : HType.rel k us ∈ S) :
    compAxiom (L := L) us ∈ typeAxioms (L := L) S := by
  induction S with
  | nil => cases h
  | cons t ts ih =>
      rcases List.mem_cons.mp h with rfl | h'
      · simp [typeAxioms]
      · cases t with
        | ind => exact ih h'
        | rel _ _ =>
            exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (ih h'))

private lemma forall_typeAxioms {L : FirstOrder.Language.{u, u}}
    {S : List HType} {P : Sentence 2 (emulLang L) → Prop}
    (hext : ∀ {k : ℕ} (us : Fin k → HType), P (extAxiom us))
    (hcomp : ∀ {k : ℕ} (us : Fin k → HType), P (compAxiom us)) :
    ∀ φ ∈ typeAxioms (L := L) S, P φ := by
  induction S with
  | nil => intro φ h; cases h
  | cons t ts ih =>
      cases t with
      | ind => exact ih
      | rel _ us =>
          intro φ h
          simp only [typeAxioms, List.mem_cons] at h
          rcases h with rfl | rfl | h'
          · exact hext us
          · exact hcomp us
          · exact ih φ h'

private def emulSentence {n : ℕ∞} {L : FirstOrder.Language.{u, u}} (φ : Sentence n L) :
    Sentence 2 (emulLang L) :=
  fAnd baseNonemptyAxiom
    (fAnd (fAllList (typeAxioms (HType.ind :: formulaTypes φ)))
      (fAnd (fAllList ((formulaFuns φ).map (fun p => funClosedAxiom p.2)))
        (trFormula φ)))

/-! ### Section 4: Forward model (from an `n`-th order model to a 2nd-order model) -/

private abbrev ForwardDom (M : Type u) : Type u :=
  Σ t : HType, HType.Denote M t

open Classical in
private noncomputable def forwardStruct {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M] :
    (emulLang L).Structure (ForwardDom M) where
  funMap {k} f xs :=
    if h : ∃ a : Fin k → M, xs = fun i => ⟨HType.ind, a i⟩ then
      ⟨HType.ind, FirstOrder.Language.Structure.funMap (L := L) (M := M) f h.choose⟩
    else
      ⟨HType.ind, Classical.arbitrary M⟩
  RelMap {k} r xs :=
    match r with
    | .orig r₀ =>
        ∃ a : Fin k → M, xs = (fun i => ⟨HType.ind, a i⟩) ∧
          FirstOrder.Language.Structure.RelMap (L := L) (M := M) r₀ a
    | .sort t => (xs 0).1 = t
    | .mem m ts =>
        ∃ (R : HType.Denote M (.rel m ts)) (a : (i : Fin m) → HType.Denote M (ts i)),
          xs = snoc (fun i => (⟨ts i, a i⟩ : ForwardDom M)) ⟨.rel m ts, R⟩ ∧ R a

private lemma forward_funMap_ind {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M]
    {k : ℕ} (f : L.Functions k) (a : Fin k → M) :
    @FirstOrder.Language.Structure.funMap (emulLang L) (ForwardDom M) (forwardStruct M) k f
      (fun i => ⟨HType.ind, a i⟩) =
    ⟨HType.ind, FirstOrder.Language.Structure.funMap (L := L) (M := M) f a⟩ := by
  classical
  have hex : ∃ b : Fin k → M, (fun i => (⟨HType.ind, a i⟩ : ForwardDom M)) =
      fun i => ⟨HType.ind, b i⟩ := ⟨a, rfl⟩
  change (if h : ∃ b : Fin k → M, _ then _ else _) = _
  rw [dif_pos hex]
  have hchoose : hex.choose = a := by
    funext i
    have hi := congrFun hex.choose_spec i
    exact (Sigma.mk.inj_iff.mp hi).2 |> eq_of_heq |>.symm
  rw [hchoose]

private lemma forward_orig_iff {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M]
    {k : ℕ} (r : L.Relations k) (a : Fin k → M) :
    @FirstOrder.Language.Structure.RelMap (emulLang L) (ForwardDom M) (forwardStruct M) k
      (EmulRel.orig r) (fun i => ⟨HType.ind, a i⟩) ↔
    FirstOrder.Language.Structure.RelMap (L := L) (M := M) r a := by
  constructor
  · rintro ⟨b, heq, hr⟩
    have hba : b = a := by
      funext i
      have hi := congrFun heq i
      exact (Sigma.mk.inj_iff.mp hi).2 |> eq_of_heq |>.symm
    rwa [hba] at hr
  · intro hr
    exact ⟨a, rfl, hr⟩

private lemma forward_memPred_snoc {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M]
    {k : ℕ} (ts : Fin k → HType) (a : (i : Fin k) → HType.Denote M (ts i))
    (R : HType.Denote M (.rel k ts)) :
    @memPred L (ForwardDom M) (forwardStruct M) k ts
      (snoc (fun i => (⟨ts i, a i⟩ : ForwardDom M)) ⟨.rel k ts, R⟩) ↔ R a := by
  constructor
  · rintro ⟨R', a', heq, hR'⟩
    have hR_eq : R' = R := by
      have hlast := congrFun heq (Fin.last k)
      simp only [snoc_last] at hlast
      exact (Sigma.mk.inj_iff.mp hlast).2 |> eq_of_heq |>.symm
    have ha_eq : a' = a := by
      funext i
      have hi := congrFun heq i.castSucc
      simp only [snoc_castSucc] at hi
      exact (Sigma.mk.inj_iff.mp hi).2 |> eq_of_heq |>.symm
    rw [hR_eq, ha_eq] at hR'
    exact hR'
  · intro hR
    exact ⟨R, a, rfl, hR⟩

private lemma forward_baseNonempty {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M] :
    @Formula.Realize 2 (emulLang L) (ForwardDom M) (forwardStruct M) []
      Env.nil baseNonemptyAxiom := by
  let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
  rw [baseNonemptyAxiom_realize]
  exact ⟨⟨HType.ind, Classical.arbitrary M⟩, rfl⟩

private lemma forward_funClosed {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M] {k : ℕ} (f : L.Functions k) :
    @Formula.Realize 2 (emulLang L) (ForwardDom M) (forwardStruct M) []
      Env.nil (funClosedAxiom f) := by
  classical
  let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
  rw [funClosedAxiom_realize]
  intro xs _
  show (@FirstOrder.Language.Structure.funMap (emulLang L) (ForwardDom M) (forwardStruct M) k f xs).1 =
    HType.ind
  by_cases h : ∃ a : Fin k → M, xs = fun i => (⟨HType.ind, a i⟩ : ForwardDom M)
  · exact congrArg Sigma.fst (dif_pos h)
  · exact congrArg Sigma.fst (dif_neg h)

private lemma forward_ext {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M] {k : ℕ} (ts : Fin k → HType) :
    @Formula.Realize 2 (emulLang L) (ForwardDom M) (forwardStruct M) []
      Env.nil (extAxiom ts) := by
  let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
  rw [extAxiom_realize]
  rintro ⟨t₁, R₁⟩ ht₁ ⟨t₂, R₂⟩ ht₂ heq
  change t₁ = HType.rel k ts at ht₁
  change t₂ = HType.rel k ts at ht₂
  subst ht₁
  subst ht₂
  congr 1
  funext a
  have h := heq (fun i => ⟨ts i, a i⟩) (fun _ => rfl)
  apply propext
  exact (forward_memPred_snoc M ts a R₁).symm.trans (h.trans (forward_memPred_snoc M ts a R₂))

private lemma forward_comp {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M] {k : ℕ} (ts : Fin k → HType) :
    @Formula.Realize 2 (emulLang L) (ForwardDom M) (forwardStruct M) []
      Env.nil (compAxiom ts) := by
  let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
  rw [compAxiom_realize]
  intro R
  let RM : HType.Denote M (.rel k ts) := fun a => R (fun i => ⟨ts i, a i⟩)
  refine ⟨⟨.rel k ts, RM⟩, rfl, ?_⟩
  intro xs hxs
  have hex : ∀ i : Fin k, ∃ v : HType.Denote M (ts i), xs i = ⟨ts i, v⟩ := by
    intro i
    rcases h : xs i with ⟨ti, vi⟩
    have hti : ti = ts i := by
      have h1 : (xs i).1 = ts i := hxs i
      simpa [h] using h1
    subst hti
    exact ⟨vi, rfl⟩
  let a : (i : Fin k) → HType.Denote M (ts i) := fun i => (hex i).choose
  have hxs_eq : xs = fun i => ⟨ts i, a i⟩ := by
    funext i
    exact (hex i).choose_spec
  rw [hxs_eq]
  exact forward_memPred_snoc M ts a RM

private def forwardEnv {M : Type u} :
    {Γ : List HType} → Env M Γ → Env (ForwardDom M) (List.replicate Γ.length HType.ind)
  | [], _ => Env.nil
  | t :: _, ρ =>
      Env.cons (t := HType.ind) (⟨t, ρ .here⟩ : ForwardDom M)
        (forwardEnv (fun v => ρ (.there v)))

private lemma forwardEnv_trVar {M : Type u} :
    ∀ {Γ : List HType} {t : HType} (ρ : Env M Γ) (v : Var Γ t),
      (forwardEnv ρ (trVar v) : ForwardDom M) = ⟨t, ρ v⟩
  | _ :: _, _, _, .here => rfl
  | _ :: _, _, ρ, .there v => forwardEnv_trVar (fun w => ρ (.there w)) v

private lemma forwardEnv_cons {M : Type u} {Γ : List HType} {t : HType}
    (a : HType.Denote M t) (ρ : Env M Γ) :
    @forwardEnv M (t :: Γ) (Env.cons a ρ) =
      @Env.cons (ForwardDom M) (List.replicate Γ.length HType.ind) HType.ind
        ⟨t, a⟩ (forwardEnv ρ) :=
  rfl

private lemma forward_trTerm {L : FirstOrder.Language.{u, u}}
    {M : Type u} [Nonempty M] [L.Structure M] {Γ : List HType} (ρ : Env M Γ)
    (tm : L.Term (Var Γ HType.ind)) :
    @FirstOrder.Language.Term.realize (emulLang L) (ForwardDom M) (forwardStruct M) _
      (fun v : Var _ HType.ind => (forwardEnv ρ v : ForwardDom M)) (trTerm tm) =
    ⟨HType.ind, tm.realize (M := M) (fun v : Var Γ HType.ind => (ρ v : M))⟩ := by
  let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
  induction tm with
  | var v =>
      exact forwardEnv_trVar ρ v
  | func f args ih =>
      simp only [trTerm, mapTerm, FirstOrder.Language.Term.realize]
      have hargs :
          (fun i =>
            FirstOrder.Language.Term.realize (L := emulLang L) (M := ForwardDom M)
              (fun v : Var _ HType.ind => (forwardEnv ρ v : ForwardDom M))
              (mapTerm (L₁ := L) (L₂ := emulLang L) (fun g => g) trVar (args i))) =
          (fun i => ⟨HType.ind, (args i).realize (M := M) (fun v : Var Γ HType.ind => (ρ v : M))⟩) := by
        funext i
        exact ih i
      rw [hargs]
      exact forward_funMap_ind M f _

private lemma forward_trHTerm {L : FirstOrder.Language.{u, u}}
    {M : Type u} [Nonempty M] [L.Structure M] {Γ : List HType} (ρ : Env M Γ) :
    ∀ {t : HType} (a : HTerm L Γ t),
      @FirstOrder.Language.Term.realize (emulLang L) (ForwardDom M) (forwardStruct M) _
        (fun v : Var _ HType.ind => (forwardEnv ρ v : ForwardDom M)) (trHTerm a) =
      ⟨t, a.realize ρ⟩
  | .ind, .ind tm => forward_trTerm ρ tm
  | .rel _ _, .rel v => forwardEnv_trVar ρ v

private lemma forward_trFormula {n : ℕ∞} {L : FirstOrder.Language.{u, u}}
    {M : Type u} [Nonempty M] [L.Structure M] :
    ∀ {Γ : List HType} (ρ : Env M Γ) (φ : Formula n L Γ),
      φ.Realize ρ ↔
        @Formula.Realize 2 (emulLang L) (ForwardDom M) (forwardStruct M) _
          (forwardEnv ρ) (trFormula φ)
  | _, _, .falsum => Iff.rfl
  | _, ρ, .imp φ ψ => imp_congr (forward_trFormula ρ φ) (forward_trFormula ρ ψ)
  | _, ρ, .equal t₁ t₂ => by
      let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
      change t₁.realize ρ = t₂.realize ρ ↔
        (trHTerm t₁).realize (M := ForwardDom M)
            (fun v : Var _ HType.ind => (forwardEnv ρ v : ForwardDom M)) =
          (trHTerm t₂).realize (M := ForwardDom M)
            (fun v : Var _ HType.ind => (forwardEnv ρ v : ForwardDom M))
      rw [forward_trHTerm ρ t₁, forward_trHTerm ρ t₂]
      simp
  | _, ρ, .rel r args => by
      let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
      simp only [trFormula, Formula.Realize]
      have hargs :
          (fun i =>
            (trTerm (args i)).realize (M := ForwardDom M)
              (fun v : Var _ HType.ind => (forwardEnv ρ v : ForwardDom M))) =
          (fun i => ⟨HType.ind, (args i).realize (M := M) (fun v : Var _ HType.ind => (ρ v : M))⟩) := by
        funext i
        exact forward_trTerm ρ (args i)
      rw [hargs]
      exact (forward_orig_iff M r _).symm
  | _, ρ, .app (k := k) (ts := ts) r args => by
      let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
      simp only [trFormula, Formula.Realize]
      have hsnoc :
          (fun i : Fin (k + 1) =>
            FirstOrder.Language.Term.realize (L := emulLang L) (M := ForwardDom M)
              (fun v : Var _ HType.ind => (forwardEnv ρ v : ForwardDom M))
              (snoc (fun j => trHTerm (args j)) (FirstOrder.Language.Term.var (trVar r)) i)) =
          snoc (fun j => (⟨ts j, (args j).realize ρ⟩ : ForwardDom M)) ⟨.rel k ts, ρ r⟩ := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [snoc_last, FirstOrder.Language.Term.realize, forwardEnv_trVar]
        · intro j
          simp [snoc_castSucc, forward_trHTerm]
      change ρ r (fun i => (args i).realize ρ) ↔ memPred L (ForwardDom M) ts _
      rw [hsnoc]
      exact (forward_memPred_snoc M ts (fun i => (args i).realize ρ) (ρ r)).symm
  | _, ρ, .all t _ φ => by
      let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
      simp only [trFormula, Formula.Realize]
      constructor
      · intro h d hd
        cases d with
        | mk t' a =>
            change t' = t at hd
            subst t'
            have h1 := (forward_trFormula (Env.cons a ρ) φ).mp (h a)
            rw [← forwardEnv_cons]
            exact h1
      · intro h a
        have h1 := h ⟨t, a⟩ rfl
        rw [← forwardEnv_cons] at h1
        exact (forward_trFormula (Env.cons a ρ) φ).mpr h1

private lemma forward_emulSentence {n : ℕ∞} {L : FirstOrder.Language.{u, u}}
    {M : Type u} [Nonempty M] [L.Structure M] (φ : Sentence n L)
    (hφ : φ.Realize (M := M) Env.nil) :
    @Formula.Realize 2 (emulLang L) (ForwardDom M) (forwardStruct M) []
      Env.nil (emulSentence φ) := by
  let _ : (emulLang L).Structure (ForwardDom M) := forwardStruct M
  simp only [emulSentence, fAnd_realize, fAllList_realize]
  refine ⟨forward_baseNonempty M, ?_, ?_, ?_⟩
  · exact forall_typeAxioms (fun us => forward_ext M us) (fun us => forward_comp M us)
  · intro ψ hψ
    rcases List.mem_map.mp hψ with ⟨⟨_, f⟩, _, rfl⟩
    exact forward_funClosed M f
  · exact (forward_trFormula Env.nil φ).mp hφ

/-! ### Section 5: Backward model (from a 2nd-order model of `emulSentence φ` to an `n`-th order model) -/

private abbrev BackDom (L : FirstOrder.Language.{u, u}) (D : Type u) [(emulLang L).Structure D] :
    Type u :=
  { d : D // sortPred L D HType.ind d }

open Classical in
private noncomputable def backStruct {L : FirstOrder.Language.{u, u}}
    (D : Type u) [(emulLang L).Structure D]
    (hNe : Nonempty (BackDom L D))
    (F : List (Σ k : ℕ, L.Functions k))
    (hFun : ∀ p ∈ F, ∀ xs : Fin p.1 → D, (∀ i, sortPred L D HType.ind (xs i)) →
      sortPred L D HType.ind (FirstOrder.Language.Structure.funMap (L := emulLang L) p.2 xs)) :
    L.Structure (BackDom L D) where
  funMap {k} f xs :=
    if hf : ⟨k, f⟩ ∈ F then
      ⟨FirstOrder.Language.Structure.funMap (L := emulLang L) f (fun i => (xs i).val),
        hFun ⟨k, f⟩ hf (fun i => (xs i).val) (fun i => (xs i).property)⟩
    else
      @Classical.arbitrary (BackDom L D) hNe
  RelMap {_k} r xs :=
    FirstOrder.Language.Structure.RelMap (L := emulLang L) (EmulRel.orig r) (fun i => (xs i).val)

private noncomputable def backIso {L : FirstOrder.Language.{u, u}}
    (D : Type u) [(emulLang L).Structure D]
    {S : List HType} (hS : TypeClosed S)
    (hExt : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ExtHolds L D ts)
    (hComp : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → CompHolds L D ts) :
    (t : HType) → (ht : t ∈ S) →
      { d : D // sortPred L D t d } ≃ HType.Denote (BackDom L D) t
  | .ind, _ => Equiv.refl (BackDom L D)
  | .rel k ts, ht =>
      let f : { d : D // sortPred L D (.rel k ts) d } → HType.Denote (BackDom L D) (.rel k ts) :=
        fun y a =>
          memPred L D ts
            (snoc
              (fun i => ((backIso D hS hExt hComp (ts i) (hS ht i)).symm (a i)).val)
              y.val)
      have hinj : Function.Injective f := by
        intro y₁ y₂ hEq
        apply Subtype.ext
        apply hExt ht y₁.val y₁.property y₂.val y₂.property
        intro xs hxs
        let a : (i : Fin k) → HType.Denote (BackDom L D) (ts i) :=
          fun i => backIso D hS hExt hComp (ts i) (hS ht i) ⟨xs i, hxs i⟩
        have hfx : f y₁ a = f y₂ a := congrFun hEq a
        have hxs_eq :
            (fun i => ((backIso D hS hExt hComp (ts i) (hS ht i)).symm (a i)).val) = xs := by
          funext i
          simp [a]
        have hfx' :
            memPred L D ts (snoc xs y₁.val) = memPred L D ts (snoc xs y₂.val) := by
          simpa [f, hxs_eq] using hfx
        exact eq_iff_iff.mp hfx'
      have hsurj : Function.Surjective f := by
        intro R
        let RD : (Fin k → D) → Prop := fun xs =>
          ∃ hxs : ∀ i, sortPred L D (ts i) (xs i),
            R (fun i => backIso D hS hExt hComp (ts i) (hS ht i) ⟨xs i, hxs i⟩)
        rcases hComp ht RD with ⟨y, hy, hmem⟩
        refine ⟨⟨y, hy⟩, ?_⟩
        funext a
        apply propext
        let xs : Fin k → D :=
          fun i => ((backIso D hS hExt hComp (ts i) (hS ht i)).symm (a i)).val
        have hxs : ∀ i, sortPred L D (ts i) (xs i) :=
          fun i => ((backIso D hS hExt hComp (ts i) (hS ht i)).symm (a i)).property
        have h1 : f ⟨y, hy⟩ a ↔ RD xs := hmem xs hxs
        have h2 : RD xs ↔ R a := by
          constructor
          · rintro ⟨hxs', hR⟩
            convert hR using 1
            funext i
            have hsub : (⟨xs i, hxs' i⟩ : { d : D // sortPred L D (ts i) d }) =
                (backIso D hS hExt hComp (ts i) (hS ht i)).symm (a i) := by
              apply Subtype.ext; rfl
            rw [hsub, Equiv.apply_symm_apply]
          · intro hR
            refine ⟨hxs, ?_⟩
            convert hR using 1
            funext i
            have hsub : (⟨xs i, hxs i⟩ : { d : D // sortPred L D (ts i) d }) =
                (backIso D hS hExt hComp (ts i) (hS ht i)).symm (a i) := by
              apply Subtype.ext; rfl
            rw [hsub, Equiv.apply_symm_apply]
        exact h1.trans h2
      Equiv.ofBijective f ⟨hinj, hsurj⟩

private lemma backIso_rel_apply {L : FirstOrder.Language.{u, u}}
    (D : Type u) [(emulLang L).Structure D]
    {S : List HType} (hS : TypeClosed S)
    (hExt : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ExtHolds L D ts)
    (hComp : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → CompHolds L D ts)
    {k : ℕ} {ts : Fin k → HType} (ht : HType.rel k ts ∈ S)
    (y : { d : D // sortPred L D (.rel k ts) d })
    (a : (i : Fin k) → HType.Denote (BackDom L D) (ts i)) :
    backIso D hS hExt hComp (.rel k ts) ht y a =
      memPred L D ts
        (snoc
          (fun i => ((backIso D hS hExt hComp (ts i) (hS ht i)).symm (a i)).val)
          y.val) :=
  rfl

private def RelEnv {L : FirstOrder.Language.{u, u}}
    (D : Type u) [(emulLang L).Structure D]
    {S : List HType} (hS : TypeClosed S)
    (hExt : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ExtHolds L D ts)
    (hComp : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → CompHolds L D ts)
    {Γ : List HType} (hΓ : ∀ t ∈ Γ, t ∈ S)
    (ρN : Env (BackDom L D) Γ)
    (ρD : Env D (List.replicate Γ.length HType.ind)) : Prop :=
  ∀ {t : HType} (v : Var Γ t),
    ∃ hd : sortPred L D t (ρD (trVar v)),
      backIso D hS hExt hComp t (hΓ t (var_mem v)) ⟨ρD (trVar v), hd⟩ = ρN v

private lemma back_trTerm {L : FirstOrder.Language.{u, u}}
    (D : Type u) [(emulLang L).Structure D]
    (hNe : Nonempty (BackDom L D))
    {S : List HType} (hS : TypeClosed S)
    (hExt : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ExtHolds L D ts)
    (hComp : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → CompHolds L D ts)
    {F : List (Σ k : ℕ, L.Functions k)}
    (hFun : ∀ p ∈ F, ∀ xs : Fin p.1 → D, (∀ i, sortPred L D HType.ind (xs i)) →
      sortPred L D HType.ind (FirstOrder.Language.Structure.funMap (L := emulLang L) p.2 xs))
    {Γ : List HType} (hΓ : ∀ t ∈ Γ, t ∈ S)
    {ρN : Env (BackDom L D) Γ} {ρD : Env D (List.replicate Γ.length HType.ind)}
    (hEnv : RelEnv D hS hExt hComp hΓ ρN ρD)
    (tm : L.Term (Var Γ HType.ind))
    (htm : ∀ p ∈ termFuns tm, p ∈ F) :
    (trTerm tm).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D)) =
      (@FirstOrder.Language.Term.realize L (BackDom L D) (backStruct D hNe F hFun) _
        (fun v : Var Γ HType.ind => (ρN v : BackDom L D)) tm).val := by
  classical
  let _ : L.Structure (BackDom L D) := backStruct D hNe F hFun
  induction tm with
  | var v =>
      rcases hEnv v with ⟨hd, hv⟩
      have h1 : (⟨ρD (trVar v), hd⟩ : BackDom L D) = ρN v := hv
      exact congrArg Subtype.val h1
  | func f args ih =>
      have hf : ⟨_, f⟩ ∈ F := htm ⟨_, f⟩ (by simp [termFuns])
      have hargs : ∀ i,
          (trTerm (args i)).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D)) =
            ((args i).realize (M := BackDom L D)
              (fun v : Var Γ HType.ind => (ρN v : BackDom L D))).val := by
        intro i
        apply ih i
        intro p hp
        exact htm p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
      simp only [trTerm, mapTerm, FirstOrder.Language.Term.realize]
      have hval :
          (@FirstOrder.Language.Structure.funMap L (BackDom L D) (backStruct D hNe F hFun) _ f
            (fun i => (args i).realize (M := BackDom L D)
              (fun v : Var Γ HType.ind => (ρN v : BackDom L D)))).val =
          FirstOrder.Language.Structure.funMap (L := emulLang L) f
            (fun i => ((args i).realize (M := BackDom L D)
              (fun v : Var Γ HType.ind => (ρN v : BackDom L D))).val) :=
        congrArg Subtype.val (dif_pos hf)
      rw [hval]
      congr 1
      funext i
      exact hargs i

private lemma back_trHTerm {L : FirstOrder.Language.{u, u}}
    (D : Type u) [(emulLang L).Structure D]
    (hNe : Nonempty (BackDom L D))
    {S : List HType} (hS : TypeClosed S)
    (hExt : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ExtHolds L D ts)
    (hComp : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → CompHolds L D ts)
    {F : List (Σ k : ℕ, L.Functions k)}
    (hFun : ∀ p ∈ F, ∀ xs : Fin p.1 → D, (∀ i, sortPred L D HType.ind (xs i)) →
      sortPred L D HType.ind (FirstOrder.Language.Structure.funMap (L := emulLang L) p.2 xs))
    {Γ : List HType} (hΓ : ∀ t ∈ Γ, t ∈ S)
    {ρN : Env (BackDom L D) Γ} {ρD : Env D (List.replicate Γ.length HType.ind)}
    (hEnv : RelEnv D hS hExt hComp hΓ ρN ρD) :
    ∀ {t : HType} (ht : t ∈ S) (a : HTerm L Γ t)
      (_ : ∀ p ∈ htermFuns a, p ∈ F),
      ∃ hd : sortPred L D t ((trHTerm a).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D))),
        backIso D hS hExt hComp t ht
          ⟨(trHTerm a).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D)), hd⟩ =
        @HTerm.realize L (BackDom L D) (backStruct D hNe F hFun) Γ ρN t a
  | .ind, ht, .ind tm, htm => by
      let _ : L.Structure (BackDom L D) := backStruct D hNe F hFun
      have hval := back_trTerm D hNe hS hExt hComp hFun hΓ hEnv tm htm
      have hprop :
          sortPred L D HType.ind ((trTerm tm).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D))) := by
        rw [hval]
        exact (tm.realize (M := BackDom L D) (fun v : Var Γ HType.ind => (ρN v : BackDom L D))).property
      refine ⟨hprop, ?_⟩
      apply Subtype.ext
      exact hval
  | .rel _ _, _, .rel v, _ => by
      rcases hEnv v with ⟨hd, hv⟩
      exact ⟨hd, hv⟩

private lemma back_trFormula {n : ℕ∞} {L : FirstOrder.Language.{u, u}}
    (D : Type u) [(emulLang L).Structure D]
    (hNe : Nonempty (BackDom L D))
    {S : List HType} (hS : TypeClosed S)
    (hExt : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ExtHolds L D ts)
    (hComp : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → CompHolds L D ts)
    {F : List (Σ k : ℕ, L.Functions k)}
    (hFun : ∀ p ∈ F, ∀ xs : Fin p.1 → D, (∀ i, sortPred L D HType.ind (xs i)) →
      sortPred L D HType.ind (FirstOrder.Language.Structure.funMap (L := emulLang L) p.2 xs)) :
    ∀ {Γ : List HType} (hΓ : ∀ t ∈ Γ, t ∈ S)
      (φ : Formula n L Γ)
      (_ : ∀ t ∈ formulaTypes φ, t ∈ S)
      (_ : ∀ p ∈ formulaFuns φ, p ∈ F)
      (ρN : Env (BackDom L D) Γ)
      (ρD : Env D (List.replicate Γ.length HType.ind)),
      RelEnv D hS hExt hComp hΓ ρN ρD →
      (@Formula.Realize n L (BackDom L D) (backStruct D hNe F hFun) Γ ρN φ ↔
        (trFormula φ).Realize (M := D) ρD)
  | _, _, .falsum, _, _, _, _, _ => Iff.rfl
  | _, hΓ, .imp φ ψ, hTypes, hFuns, ρN, ρD, hEnv => by
      have hφ := back_trFormula D hNe hS hExt hComp hFun hΓ φ
        (fun t ht => hTypes t (List.mem_append_left _ ht))
        (fun p hp => hFuns p (List.mem_append_left _ hp)) ρN ρD hEnv
      have hψ := back_trFormula D hNe hS hExt hComp hFun hΓ ψ
        (fun t ht => hTypes t (List.mem_append_right _ ht))
        (fun p hp => hFuns p (List.mem_append_right _ hp)) ρN ρD hEnv
      exact imp_congr hφ hψ
  | _, hΓ, .equal (t := t) t₁ t₂, hTypes, hFuns, ρN, ρD, hEnv => by
      let _ : L.Structure (BackDom L D) := backStruct D hNe F hFun
      have ht : t ∈ S := hTypes t (mem_typeClosure_self t)
      rcases back_trHTerm D hNe hS hExt hComp hFun hΓ hEnv ht t₁
        (fun p hp => hFuns p (List.mem_append_left _ hp)) with ⟨hd₁, h₁⟩
      rcases back_trHTerm D hNe hS hExt hComp hFun hΓ hEnv ht t₂
        (fun p hp => hFuns p (List.mem_append_right _ hp)) with ⟨hd₂, h₂⟩
      change @HTerm.realize L (BackDom L D) _ _ ρN t t₁ =
          @HTerm.realize L (BackDom L D) _ _ ρN t t₂ ↔
        (trHTerm t₁).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D)) =
          (trHTerm t₂).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D))
      rw [← h₁, ← h₂]
      constructor
      · intro h
        have hsub := (backIso D hS hExt hComp t ht).injective h
        exact congrArg Subtype.val hsub
      · intro h
        congr 1
        apply Subtype.ext
        exact h
  | _, hΓ, .rel r args, _, hFuns, ρN, ρD, hEnv => by
      let _ : L.Structure (BackDom L D) := backStruct D hNe F hFun
      simp only [trFormula, Formula.Realize]
      have hargs : ∀ i,
          (trTerm (args i)).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D)) =
            ((args i).realize (M := BackDom L D)
              (fun v : Var _ HType.ind => (ρN v : BackDom L D))).val := by
        intro i
        exact back_trTerm D hNe hS hExt hComp hFun hΓ hEnv (args i)
          (fun p hp => hFuns p (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
      change FirstOrder.Language.Structure.RelMap (L := emulLang L) (EmulRel.orig r)
          (fun i => ((args i).realize (M := BackDom L D)
            (fun v : Var _ HType.ind => (ρN v : BackDom L D))).val) ↔ _
      simp [hargs]
  | _, hΓ, .app (k := k) (ts := ts) r args, hTypes, hFuns, ρN, ρD, hEnv => by
      let _ : L.Structure (BackDom L D) := backStruct D hNe F hFun
      have hrt : HType.rel k ts ∈ S := hTypes (.rel k ts) (mem_typeClosure_self (.rel k ts))
      rcases hEnv r with ⟨hdr, hr⟩
      let dr : D := ρD (trVar r)
      have hargs : ∀ i : Fin k,
          ∃ hdi : sortPred L D (ts i)
              ((trHTerm (args i)).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D))),
            backIso D hS hExt hComp (ts i) (hS hrt i)
              ⟨(trHTerm (args i)).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D)), hdi⟩ =
            (args i).realize ρN := by
        intro i
        exact back_trHTerm D hNe hS hExt hComp hFun hΓ hEnv (hS hrt i) (args i)
          (fun p hp => hFuns p (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
      have hsymm : ∀ i : Fin k,
          ((backIso D hS hExt hComp (ts i) (hS hrt i)).symm ((args i).realize ρN)).val =
            (trHTerm (args i)).realize (M := D) (fun v : Var _ HType.ind => (ρD v : D)) := by
        intro i
        rcases hargs i with ⟨hdi, hi⟩
        rw [← hi, Equiv.symm_apply_apply]
      have hrel_eq :
          (fun i : Fin (k + 1) =>
            FirstOrder.Language.Term.realize (L := emulLang L) (M := D)
              (fun v : Var _ HType.ind => (ρD v : D))
              (snoc (fun j => trHTerm (args j)) (FirstOrder.Language.Term.var (trVar r)) i)) =
          snoc
            (fun i => ((backIso D hS hExt hComp (ts i) (hS hrt i)).symm ((args i).realize ρN)).val)
            dr := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · rw [snoc_last, snoc_last]
          rfl
        · intro j
          rw [snoc_castSucc, snoc_castSucc, hsymm j]
      have h_lhs :
          ρN r (fun i => (args i).realize ρN) =
            memPred L D ts
              (snoc
                (fun i => ((backIso D hS hExt hComp (ts i) (hS hrt i)).symm ((args i).realize ρN)).val)
                dr) := by
        have h1 := congrFun hr.symm (fun i => (args i).realize ρN)
        exact h1.trans (backIso_rel_apply D hS hExt hComp hrt ⟨dr, hdr⟩ _)
      simp only [trFormula, Formula.Realize]
      change ρN r (fun i => (args i).realize ρN) ↔ memPred L D ts _
      rw [h_lhs, hrel_eq]
  | Γ, hΓ, .all t _ φ, hTypes, hFuns, ρN, ρD, hEnv => by
      let _ : L.Structure (BackDom L D) := backStruct D hNe F hFun
      have ht : t ∈ S := hTypes t (List.mem_append_left _ (mem_typeClosure_self t))
      have hΓ' : ∀ s ∈ t :: Γ, s ∈ S := by
        intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact ht
        · exact hΓ s hs'
      have hTypes' : ∀ s ∈ formulaTypes φ, s ∈ S :=
        fun s hs => hTypes s (List.mem_append_right _ hs)
      simp only [trFormula, Formula.Realize]
      constructor
      · intro h d hd
        have hEnv' : RelEnv D hS hExt hComp hΓ'
            (Env.cons (backIso D hS hExt hComp t ht ⟨d, hd⟩) ρN)
            (Env.cons (t := HType.ind) d ρD) := by
          intro s v
          cases v with
          | here => exact ⟨hd, rfl⟩
          | there v' => exact hEnv v'
        exact (back_trFormula D hNe hS hExt hComp hFun hΓ' φ hTypes' hFuns
          (Env.cons (backIso D hS hExt hComp t ht ⟨d, hd⟩) ρN)
          (Env.cons (t := HType.ind) d ρD) hEnv').mp
          (h (backIso D hS hExt hComp t ht ⟨d, hd⟩))
      · intro h a
        let y := (backIso D hS hExt hComp t ht).symm a
        have hEnv' : RelEnv D hS hExt hComp hΓ'
            (Env.cons a ρN) (Env.cons (t := HType.ind) y.val ρD) := by
          intro s v
          cases v with
          | here =>
              refine ⟨y.property, ?_⟩
              exact (backIso D hS hExt hComp t ht).apply_symm_apply a
          | there v' => exact hEnv v'
        exact (back_trFormula D hNe hS hExt hComp hFun hΓ' φ hTypes' hFuns
          (Env.cons a ρN) (Env.cons (t := HType.ind) y.val ρD) hEnv').mpr (h y.val y.property)

private lemma backward_emulSentence {n : ℕ∞} {L : FirstOrder.Language.{u, u}}
    (φ : Sentence n L)
    (D : Type u) [(emulLang L).Structure D]
    (hD : (emulSentence φ).Realize (M := D) Env.nil) :
    ∃ (M : Type u) (_ : Nonempty M) (_ : L.Structure M),
      φ.Realize (M := M) Env.nil ∧ Cardinal.mk M ≤ Cardinal.mk D := by
  simp only [emulSentence, fAnd_realize, fAllList_realize] at hD
  rcases hD with ⟨hBase, hTypeAx, hFunAx, hTr⟩
  rw [baseNonemptyAxiom_realize] at hBase
  rcases hBase with ⟨d₀, hd₀⟩
  have hNe : Nonempty (BackDom L D) := ⟨⟨d₀, hd₀⟩⟩
  let S : List HType := HType.ind :: formulaTypes φ
  have hS : TypeClosed S := fun h i => by
    rcases List.mem_cons.mp h with h1 | h2
    · cases h1
    · exact List.mem_cons_of_mem _ (formulaTypes_closed φ h2 i)
  have hExt : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → ExtHolds L D ts := by
    intro k ts h
    exact (extAxiom_realize ts).mp (hTypeAx _ (mem_typeAxioms_ext h))
  have hComp : ∀ {k : ℕ} {ts : Fin k → HType}, HType.rel k ts ∈ S → CompHolds L D ts := by
    intro k ts h
    exact (compAxiom_realize ts).mp (hTypeAx _ (mem_typeAxioms_comp h))
  let F := formulaFuns φ
  have hFun : ∀ p ∈ F, ∀ xs : Fin p.1 → D, (∀ i, sortPred L D HType.ind (xs i)) →
      sortPred L D HType.ind (FirstOrder.Language.Structure.funMap (L := emulLang L) p.2 xs) := by
    intro p hp
    exact (funClosedAxiom_realize p.2).mp
      (hFunAx (funClosedAxiom p.2) (List.mem_map.mpr ⟨p, hp, rfl⟩))
  let _ : L.Structure (BackDom L D) := backStruct D hNe F hFun
  have hΓ : ∀ t ∈ ([] : List HType), t ∈ S := fun _ h => nomatch h
  have hRelNil : RelEnv D hS hExt hComp hΓ Env.nil Env.nil := fun v => nomatch v
  have hφ : φ.Realize (M := BackDom L D) Env.nil :=
    (back_trFormula D hNe hS hExt hComp hFun hΓ φ
      (fun t ht => List.mem_cons_of_mem _ ht) (fun _ hp => hp)
      Env.nil Env.nil hRelNil).mpr hTr
  exact ⟨BackDom L D, hNe, backStruct D hNe F hFun, hφ, Cardinal.mk_subtype_le _⟩

private lemma hasLowenheimBound_of_two {n : ℕ∞} {κ : Cardinal.{u}}
    (h2 : HasLowenheimBound.{u} 2 κ) : HasLowenheimBound.{u} n κ := by
  intro L φ ⟨M, hM, hStruct, hφ⟩
  let _ : Nonempty M := hM
  let _ : L.Structure M := hStruct
  have hEmulSat :
      ∃ (D : Type u) (_ : Nonempty D) (_ : (emulLang L).Structure D),
        (emulSentence φ).Realize (M := D) Env.nil :=
    ⟨ForwardDom M, ⟨⟨HType.ind, Classical.arbitrary M⟩⟩, forwardStruct M,
      forward_emulSentence φ hφ⟩
  rcases h2 (emulLang L) (emulSentence φ) hEmulSat with ⟨D, _, hDStruct, hD, hCard⟩
  let _ : (emulLang L).Structure D := hDStruct
  rcases backward_emulSentence φ D hD with ⟨N, hN, hNStruct, hφN, hle⟩
  exact ⟨N, hN, hNStruct, hφN, lt_of_le_of_lt hle hCard⟩

/-! ### Section 6: Nonemptiness of the set of Löwenheim-Skolem bounds for 2nd-order logic -/

private def LUniv : FirstOrder.Language.{0, 0} where
  Functions _ := ℕ
  Relations _ := ℕ

private def mapHTerm {L₁ : FirstOrder.Language.{u, u}} {L₂ : FirstOrder.Language.{v, v}}
    {Γ : List HType} (ff : ∀ {k : ℕ}, L₁.Functions k → L₂.Functions k) :
    {t : HType} → HTerm L₁ Γ t → HTerm L₂ Γ t
  | .ind, .ind tm => .ind (mapTerm ff id tm)
  | .rel _ _, .rel v => .rel v

private def mapFormula {n : ℕ∞} {L₁ : FirstOrder.Language.{u, u}}
    {L₂ : FirstOrder.Language.{v, v}}
    (ff : ∀ {k : ℕ}, L₁.Functions k → L₂.Functions k)
    (fr : ∀ {k : ℕ}, L₁.Relations k → L₂.Relations k) :
    {Γ : List HType} → Formula n L₁ Γ → Formula n L₂ Γ
  | _, .falsum => .falsum
  | _, .imp φ ψ => .imp (mapFormula ff fr φ) (mapFormula ff fr ψ)
  | _, .equal t₁ t₂ => .equal (mapHTerm ff t₁) (mapHTerm ff t₂)
  | _, .rel r args => .rel (fr r) (fun i => mapTerm ff id (args i))
  | _, .app r args => .app r (fun i => mapHTerm ff (args i))
  | _, .all t ht φ => .all t ht (mapFormula ff fr φ)

private lemma getElem?_idxOf_eq {α : Type u} [DecidableEq α] :
    ∀ (l : List α) {a : α}, a ∈ l → l[l.idxOf a]? = some a
  | [], _, h => nomatch h
  | x :: xs, a, h => by
      by_cases hxa : x = a
      · subst hxa
        simp [List.idxOf_cons_self]
      · have hmem : a ∈ xs := by
          rcases List.mem_cons.mp h with rfl | h'
          · exact absurd rfl hxa
          · exact h'
        have hbeq : (x == a) = false := beq_false_of_ne hxa
        simp [List.idxOf_cons, hbeq, getElem?_idxOf_eq xs hmem]

open Classical in
private noncomputable def toUnivStruct {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M]
    (F : List (Σ k : ℕ, L.Functions k))
    (R : List (Σ k : ℕ, L.Relations k)) :
    LUniv.Structure M where
  funMap {k} i xs :=
    let idx : ℕ := i
    match F[idx]? with
    | some ⟨k', f⟩ =>
        if h : k' = k then
          FirstOrder.Language.Structure.funMap (L := L) (h ▸ f) xs
        else
          Classical.arbitrary M
    | none => Classical.arbitrary M
  RelMap {k} i xs :=
    let idx : ℕ := i
    match R[idx]? with
    | some ⟨k', r⟩ =>
        if h : k' = k then
          FirstOrder.Language.Structure.RelMap (L := L) (h ▸ r) xs
        else
          False
    | none => False

private lemma toUnivStruct_funMap {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M]
    (F : List (Σ k : ℕ, L.Functions k))
    (R : List (Σ k : ℕ, L.Relations k))
    {k : ℕ} (f : L.Functions k) (i : ℕ) (hi : F[i]? = some ⟨k, f⟩) (xs : Fin k → M) :
    @FirstOrder.Language.Structure.funMap LUniv M (toUnivStruct M F R) k i xs =
      FirstOrder.Language.Structure.funMap (L := L) f xs := by
  classical
  change (match F[i]? with
    | some ⟨k', f'⟩ =>
        if h : k' = k then
          FirstOrder.Language.Structure.funMap (L := L) (h ▸ f') xs
        else
          Classical.arbitrary M
    | none => Classical.arbitrary M) = _
  rw [hi]
  simp

private lemma toUnivStruct_relMap {L : FirstOrder.Language.{u, u}}
    (M : Type u) [Nonempty M] [L.Structure M]
    (F : List (Σ k : ℕ, L.Functions k))
    (R : List (Σ k : ℕ, L.Relations k))
    {k : ℕ} (r : L.Relations k) (i : ℕ) (hi : R[i]? = some ⟨k, r⟩) (xs : Fin k → M) :
    @FirstOrder.Language.Structure.RelMap LUniv M (toUnivStruct M F R) k i xs ↔
      FirstOrder.Language.Structure.RelMap (L := L) r xs := by
  classical
  change (match R[i]? with
    | some ⟨k', r'⟩ =>
        if h : k' = k then
          FirstOrder.Language.Structure.RelMap (L := L) (h ▸ r') xs
        else
          False
    | none => False) ↔ _
  rw [hi]
  simp

private def fromUnivStruct {L : FirstOrder.Language.{u, u}}
    (M : Type u) [LUniv.Structure M]
    (ff : ∀ {k : ℕ}, L.Functions k → ℕ)
    (fr : ∀ {k : ℕ}, L.Relations k → ℕ) :
    L.Structure M where
  funMap {_k} f xs := FirstOrder.Language.Structure.funMap (L := LUniv) (ff f) xs
  RelMap {_k} r xs := FirstOrder.Language.Structure.RelMap (L := LUniv) (fr r) xs

private lemma mapTerm_realize_agree {L₁ : FirstOrder.Language.{u, u}}
    {L₂ : FirstOrder.Language.{v, v}} {M : Type w}
    [L₁.Structure M] [L₂.Structure M]
    {α : Type} {ff : ∀ {k : ℕ}, L₁.Functions k → L₂.Functions k}
    (v : α → M) (tm : L₁.Term α)
    (hff : ∀ p ∈ termFuns tm, ∀ xs : Fin p.1 → M,
      FirstOrder.Language.Structure.funMap (L := L₁) p.2 xs =
        FirstOrder.Language.Structure.funMap (L := L₂) (ff p.2) xs) :
    tm.realize (M := M) v = (mapTerm ff id tm).realize (M := M) v := by
  induction tm with
  | var _ => rfl
  | func f args ih =>
      simp only [mapTerm, FirstOrder.Language.Term.realize]
      have hargs : ∀ i,
          (args i).realize (M := M) v = (mapTerm ff id (args i)).realize (M := M) v := by
        intro i
        apply ih i
        intro p hp
        exact hff p (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
      simp only [hargs]
      exact hff ⟨_, f⟩ (by simp [termFuns]) _

private lemma mapHTerm_realize_agree {L₁ : FirstOrder.Language.{u, u}}
    {L₂ : FirstOrder.Language.{v, v}} {M : Type w}
    [L₁.Structure M] [L₂.Structure M]
    {Γ : List HType} (ρ : Env M Γ)
    {ff : ∀ {k : ℕ}, L₁.Functions k → L₂.Functions k} :
    ∀ {t : HType} (a : HTerm L₁ Γ t),
      (∀ p ∈ htermFuns a, ∀ xs : Fin p.1 → M,
        FirstOrder.Language.Structure.funMap (L := L₁) p.2 xs =
          FirstOrder.Language.Structure.funMap (L := L₂) (ff p.2) xs) →
      @HTerm.realize L₁ M _ Γ ρ t a = @HTerm.realize L₂ M _ Γ ρ t (mapHTerm ff a)
  | .ind, .ind tm, hff =>
      mapTerm_realize_agree (L₁ := L₁) (L₂ := L₂) (M := M)
        (fun v : Var Γ HType.ind => (ρ v : M)) tm hff
  | .rel _ _, .rel _, _ => rfl

private lemma mapFormula_realize_agree {n : ℕ∞}
    {L₁ : FirstOrder.Language.{u, u}} {L₂ : FirstOrder.Language.{v, v}}
    {M : Type w} [L₁.Structure M] [L₂.Structure M]
    {ff : ∀ {k : ℕ}, L₁.Functions k → L₂.Functions k}
    {fr : ∀ {k : ℕ}, L₁.Relations k → L₂.Relations k} :
    ∀ {Γ : List HType} (ρ : Env M Γ) (φ : Formula n L₁ Γ),
      (∀ p ∈ formulaFuns φ, ∀ xs : Fin p.1 → M,
        FirstOrder.Language.Structure.funMap (L := L₁) p.2 xs =
          FirstOrder.Language.Structure.funMap (L := L₂) (ff p.2) xs) →
      (∀ p ∈ formulaRels φ, ∀ xs : Fin p.1 → M,
        FirstOrder.Language.Structure.RelMap (L := L₁) p.2 xs ↔
          FirstOrder.Language.Structure.RelMap (L := L₂) (fr p.2) xs) →
      (@Formula.Realize n L₁ M _ Γ ρ φ ↔
        @Formula.Realize n L₂ M _ Γ ρ (mapFormula ff fr φ))
  | _, _, .falsum, _, _ => Iff.rfl
  | _, ρ, .imp φ ψ, hff, hfr =>
      imp_congr
        (mapFormula_realize_agree ρ φ
          (fun p hp => hff p (List.mem_append_left _ hp))
          (fun p hp => hfr p (List.mem_append_left _ hp)))
        (mapFormula_realize_agree ρ ψ
          (fun p hp => hff p (List.mem_append_right _ hp))
          (fun p hp => hfr p (List.mem_append_right _ hp)))
  | _, ρ, .equal t₁ t₂, hff, _ => by
      simp only [mapFormula, Formula.Realize]
      rw [mapHTerm_realize_agree ρ t₁ (fun p hp => hff p (List.mem_append_left _ hp)),
        mapHTerm_realize_agree ρ t₂ (fun p hp => hff p (List.mem_append_right _ hp))]
  | _, ρ, .rel r args, hff, hfr => by
      simp only [mapFormula, Formula.Realize]
      have hargs : ∀ i,
          (args i).realize (M := M) (fun v : Var _ HType.ind => (ρ v : M)) =
            (mapTerm ff id (args i)).realize (M := M) (fun v : Var _ HType.ind => (ρ v : M)) := by
        intro i
        exact mapTerm_realize_agree (L₁ := L₁) (L₂ := L₂) (M := M)
          (fun v : Var _ HType.ind => (ρ v : M)) (args i)
          (fun p hp => hff p (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
      simp only [hargs]
      exact hfr ⟨_, r⟩ (by simp [formulaRels]) _
  | _, ρ, .app r args, hff, _ => by
      simp only [mapFormula, Formula.Realize]
      have hargs :
          (fun i => @HTerm.realize L₁ M _ _ ρ _ (args i)) =
          (fun i => @HTerm.realize L₂ M _ _ ρ _ (mapHTerm ff (args i))) := by
        funext i
        exact mapHTerm_realize_agree ρ (args i)
          (fun p hp => hff p (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hp⟩))
      rw [hargs]
  | _, ρ, .all t _ φ, hff, hfr =>
      forall_congr' fun a => mapFormula_realize_agree (Env.cons a ρ) φ hff hfr

open Classical in
private noncomputable def witnessCard (φ : Sentence 2 LUniv) : Cardinal.{u} :=
  if h : ∃ (M : Type u) (_ : Nonempty M) (_ : LUniv.Structure M), φ.Realize (M := M) Env.nil then
    Cardinal.mk h.choose
  else
    0

private lemma exists_hasLowenheimBound_two :
    ∃ κ : Cardinal.{u}, HasLowenheimBound.{u} 2 κ := by
  classical
  let κ : Cardinal.{u} :=
    Order.succ (⨆ φ : ULift.{u} (Sentence 2 LUniv), witnessCard.{u} φ.down)
  refine ⟨κ, ?_⟩
  intro L φ ⟨M, hM, hStruct, hφ⟩
  let _ : Nonempty M := hM
  let _ : L.Structure M := hStruct
  let F := formulaFuns φ
  let R := formulaRels φ
  let ff : ∀ {k : ℕ}, L.Functions k → ℕ := fun {k} f => F.idxOf ⟨k, f⟩
  let fr : ∀ {k : ℕ}, L.Relations k → ℕ := fun {k} r => R.idxOf ⟨k, r⟩
  let φ' : Sentence 2 LUniv := mapFormula ff fr φ
  have hSat' :
      ∃ (M' : Type u) (_ : Nonempty M') (_ : LUniv.Structure M'),
        φ'.Realize (M := M') Env.nil := by
    let _ : LUniv.Structure M := toUnivStruct M F R
    refine ⟨M, hM, toUnivStruct M F R, ?_⟩
    refine (mapFormula_realize_agree (L₁ := L) (L₂ := LUniv) (M := M) (ff := ff) (fr := fr)
      Env.nil φ ?_ ?_).mp hφ
    · intro p hp xs
      rcases p with ⟨k, f⟩
      exact (toUnivStruct_funMap M F R f (F.idxOf ⟨k, f⟩) (getElem?_idxOf_eq F hp) xs).symm
    · intro p hp xs
      rcases p with ⟨k, r⟩
      exact (toUnivStruct_relMap M F R r (R.idxOf ⟨k, r⟩) (getElem?_idxOf_eq R hp) xs).symm
  let M' : Type u := hSat'.choose
  have hSpec := hSat'.choose_spec
  rcases hSpec with ⟨hNe', hStruct', hφ'⟩
  let _ : LUniv.Structure M' := hStruct'
  let _ : L.Structure M' := fromUnivStruct M' ff fr
  have hφM' : φ.Realize (M := M') Env.nil := by
    exact (mapFormula_realize_agree (L₁ := L) (L₂ := LUniv) (M := M') (ff := ff) (fr := fr)
      Env.nil φ (fun _ _ _ => rfl) (fun _ _ _ => Iff.rfl)).mpr hφ'
  have hCard : Cardinal.mk M' < κ := by
    have hEq : witnessCard.{u} φ' = Cardinal.mk M' := by
      simp only [witnessCard, dif_pos hSat']
      rfl
    have hle :
        witnessCard.{u} φ' ≤ ⨆ ψ : ULift.{u} (Sentence 2 LUniv), witnessCard.{u} ψ.down :=
      le_ciSup Cardinal.bddAbove_of_small (ULift.up φ')
    rw [← hEq]
    exact lt_of_le_of_lt hle (Order.lt_succ _)
  exact ⟨M', hNe', fromUnivStruct M' ff fr, hφM', hCard⟩

private lemma lowenheimNumber_le_two (n : ℕ∞) :
    lowenheimNumber.{u} n ≤ lowenheimNumber.{u} 2 := by
  exact csInf_le_csInf
    (OrderBot.bddBelow _)
    exists_hasLowenheimBound_two
    (fun _ h => hasLowenheimBound_of_two h)

end OMA.P_mo_206153

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_206153.main) := by
  rintro ⟨n, _, hlt⟩
  exact not_lt_of_ge (OMA.P_mo_206153.lowenheimNumber_le_two n) hlt
