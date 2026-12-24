import OMAStatements.S_mo_483802

namespace Mo483802

open OMA.S_mo_483802

section StmtEqLemmas

@[simp] lemma evalMem_eq {M : Type*} (R : M → M → Prop) {n : ℕ} (i j : Fin n) (ρ : Fin n → M) :
    evalMem R (.eq i j) ρ = (ρ i = ρ j) := rfl
@[simp] lemma evalMem_mem {M : Type*} (R : M → M → Prop) {n : ℕ} (i j : Fin n) (ρ : Fin n → M) :
    evalMem R (.mem i j) ρ = R (ρ i) (ρ j) := rfl
@[simp] lemma evalMem_bot {M : Type*} (R : M → M → Prop) {n : ℕ} (ρ : Fin n → M) :
    evalMem R .bot ρ = False := rfl
@[simp] lemma evalMem_imp {M : Type*} (R : M → M → Prop) {n : ℕ} (φ ψ : MemFormula n)
    (ρ : Fin n → M) :
    evalMem R (.imp φ ψ) ρ = (evalMem R φ ρ → evalMem R ψ ρ) := rfl
@[simp] lemma evalMem_all {M : Type*} (R : M → M → Prop) {n : ℕ} (φ : MemFormula (n + 1))
    (ρ : Fin n → M) :
    evalMem R (.all φ) ρ = ∀ x : M, evalMem R φ (Fin.cons x ρ) := rfl

@[simp] lemma weaken_eq {n : ℕ} (k : Fin (n + 1)) (i j : Fin n) :
    (MemFormula.eq i j).weaken k = .eq (k.succAbove i) (k.succAbove j) := rfl
@[simp] lemma weaken_mem {n : ℕ} (k : Fin (n + 1)) (i j : Fin n) :
    (MemFormula.mem i j).weaken k = .mem (k.succAbove i) (k.succAbove j) := rfl

@[simp] lemma evalZ2Term_var (Z : Z2Struct) {n : ℕ} (i : Fin n) (ρN : Fin n → Z.N) :
    evalZ2Term Z (.var i) ρN = ρN i := rfl
@[simp] lemma evalZ2Term_zero (Z : Z2Struct) {n : ℕ} (ρN : Fin n → Z.N) :
    evalZ2Term Z .zero ρN = Z.zero := rfl
@[simp] lemma evalZ2Term_succ (Z : Z2Struct) {n : ℕ} (t : Z2Term n) (ρN : Fin n → Z.N) :
    evalZ2Term Z (.succ t) ρN = Z.succ (evalZ2Term Z t ρN) := rfl
@[simp] lemma evalZ2Term_add (Z : Z2Struct) {n : ℕ} (t₁ t₂ : Z2Term n) (ρN : Fin n → Z.N) :
    evalZ2Term Z (.add t₁ t₂) ρN = Z.add (evalZ2Term Z t₁ ρN) (evalZ2Term Z t₂ ρN) := rfl
@[simp] lemma evalZ2Term_mul (Z : Z2Struct) {n : ℕ} (t₁ t₂ : Z2Term n) (ρN : Fin n → Z.N) :
    evalZ2Term Z (.mul t₁ t₂) ρN = Z.mul (evalZ2Term Z t₁ ρN) (evalZ2Term Z t₂ ρN) := rfl

@[simp] lemma evalZ2_eqN (Z : Z2Struct) {n k : ℕ} (t₁ t₂ : Z2Term n)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (.eqN t₁ t₂) ρN ρS = (evalZ2Term Z t₁ ρN = evalZ2Term Z t₂ ρN) := rfl
@[simp] lemma evalZ2_mem (Z : Z2Struct) {n k : ℕ} (t : Z2Term n) (X : Fin k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (.mem t X) ρN ρS = Z.mem (evalZ2Term Z t ρN) (ρS X) := rfl
@[simp] lemma evalZ2_bot (Z : Z2Struct) {n k : ℕ} (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z .bot ρN ρS = False := rfl
@[simp] lemma evalZ2_imp (Z : Z2Struct) {n k : ℕ} (φ ψ : Z2Formula n k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (.imp φ ψ) ρN ρS = (evalZ2 Z φ ρN ρS → evalZ2 Z ψ ρN ρS) := rfl
@[simp] lemma evalZ2_allN (Z : Z2Struct) {n k : ℕ} (φ : Z2Formula (n + 1) k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (.allN φ) ρN ρS = ∀ x : Z.N, evalZ2 Z φ (Fin.cons x ρN) ρS := rfl
@[simp] lemma evalZ2_allS (Z : Z2Struct) {n k : ℕ} (φ : Z2Formula n (k + 1))
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (.allS φ) ρN ρS = ∀ X : Z.S, evalZ2 Z φ ρN (Fin.cons X ρS) := rfl

end StmtEqLemmas

/-! ### Part 0: Numeral simplification lemmas for `Fin.cons` -/

section FinSimp

variable {α : Type*}

@[simp] lemma fin_cons_one {n : ℕ} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cons a f : Fin (n + 2) → α) 1 = f 0 := rfl

@[simp] lemma fin_cons_two {n : ℕ} (a : α) (f : Fin (n + 2) → α) :
    (Fin.cons a f : Fin (n + 3) → α) 2 = f 1 := rfl

@[simp] lemma fin_cons_three {n : ℕ} (a : α) (f : Fin (n + 3) → α) :
    (Fin.cons a f : Fin (n + 4) → α) 3 = f 2 := rfl

@[simp] lemma fin_cons_four {n : ℕ} (a : α) (f : Fin (n + 4) → α) :
    (Fin.cons a f : Fin (n + 5) → α) 4 = f 3 := rfl

@[simp] lemma fin_cons_five {n : ℕ} (a : α) (f : Fin (n + 5) → α) :
    (Fin.cons a f : Fin (n + 6) → α) 5 = f 4 := rfl

@[simp] lemma fin_cons_six {n : ℕ} (a : α) (f : Fin (n + 6) → α) :
    (Fin.cons a f : Fin (n + 7) → α) 6 = f 5 := rfl

@[simp] lemma fin_cons_seven {n : ℕ} (a : α) (f : Fin (n + 7) → α) :
    (Fin.cons a f : Fin (n + 8) → α) 7 = f 6 := rfl

end FinSimp

/-! ### Part 1: Formula combinators and renaming for `MemFormula` -/

def mfNeg {n : ℕ} (φ : MemFormula n) : MemFormula n := .imp φ .bot
def mfTop {n : ℕ} : MemFormula n := .imp .bot .bot
def mfAnd {n : ℕ} (φ ψ : MemFormula n) : MemFormula n := mfNeg (.imp φ (mfNeg ψ))
def mfOr {n : ℕ} (φ ψ : MemFormula n) : MemFormula n := .imp (mfNeg φ) ψ
def mfIff {n : ℕ} (φ ψ : MemFormula n) : MemFormula n := mfAnd (.imp φ ψ) (.imp ψ φ)
def mfEx {n : ℕ} (φ : MemFormula (n + 1)) : MemFormula n := mfNeg (.all (mfNeg φ))

def mfRename : ∀ {n m : ℕ}, (Fin n → Fin m) → MemFormula n → MemFormula m
  | _, _, f, .eq i j => .eq (f i) (f j)
  | _, _, f, .mem i j => .mem (f i) (f j)
  | _, _, _, .bot => .bot
  | _, _, f, .imp φ ψ => .imp (mfRename f φ) (mfRename f ψ)
  | _, _, f, .all φ => .all (mfRename (Fin.cons 0 (fun i => (f i).succ)) φ)

section MemEval

variable {M : Type*} (R : M → M → Prop)

@[simp] lemma evalMem_neg {n : ℕ} (φ : MemFormula n) (ρ : Fin n → M) :
    evalMem R (mfNeg φ) ρ ↔ ¬ evalMem R φ ρ := Iff.rfl

@[simp] lemma evalMem_top {n : ℕ} (ρ : Fin n → M) :
    evalMem R (mfTop (n := n)) ρ ↔ True := by
  simp [mfTop, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_and {n : ℕ} (φ ψ : MemFormula n) (ρ : Fin n → M) :
    evalMem R (mfAnd φ ψ) ρ ↔ evalMem R φ ρ ∧ evalMem R ψ ρ := by
  simp only [mfAnd, mfNeg, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
  tauto

@[simp] lemma evalMem_or {n : ℕ} (φ ψ : MemFormula n) (ρ : Fin n → M) :
    evalMem R (mfOr φ ψ) ρ ↔ evalMem R φ ρ ∨ evalMem R ψ ρ := by
  simp only [mfOr, mfNeg, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
  tauto

@[simp] lemma evalMem_iff {n : ℕ} (φ ψ : MemFormula n) (ρ : Fin n → M) :
    evalMem R (mfIff φ ψ) ρ ↔ (evalMem R φ ρ ↔ evalMem R ψ ρ) := by
  simp only [mfIff, evalMem_and, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
  tauto

@[simp] lemma evalMem_ex {n : ℕ} (φ : MemFormula (n + 1)) (ρ : Fin n → M) :
    evalMem R (mfEx φ) ρ ↔ ∃ x : M, evalMem R φ (Fin.cons x ρ) := by
  simp only [mfEx, mfNeg, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun x hx => hne ⟨x, hx⟩,
    fun ⟨x, hx⟩ h => h x hx⟩

lemma evalMem_rename {n m : ℕ} (f : Fin n → Fin m) (φ : MemFormula n) (ρ : Fin m → M) :
    evalMem R (mfRename f φ) ρ ↔ evalMem R φ (ρ ∘ f) := by
  induction φ generalizing m with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 f ρ) (ih2 f ρ)
  | all φ ih =>
    refine forall_congr' fun x => (ih _ (Fin.cons x ρ)).trans ?_
    have hfun : Fin.cons x ρ ∘ Fin.cons 0 (fun i => (f i).succ) = Fin.cons x (ρ ∘ f) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hfun]

lemma cons_insertNth {n : ℕ} (k : Fin (n + 1)) (x u : M) (ρ : Fin n → M) :
    (Fin.cons x (k.insertNth (α := fun _ => M) u ρ) : Fin (n + 2) → M) =
      k.succ.insertNth (α := fun _ => M) u (Fin.cons x ρ) := by
  ext i
  cases i using Fin.cases with
  | zero =>
    have h0 : (0 : Fin (n + 2)) = k.succ.succAbove 0 :=
      (Fin.succAbove_ne_zero_zero k.succ_ne_zero).symm
    rw [Fin.cons_zero, h0, Fin.insertNth_apply_succAbove, Fin.cons_zero]
  | succ j =>
    rw [Fin.cons_succ]
    rcases eq_or_ne j k with rfl | hne
    · rw [Fin.insertNth_apply_same, Fin.insertNth_apply_same]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hne
      rw [Fin.insertNth_apply_succAbove, ← Fin.succ_succAbove_succ, Fin.insertNth_apply_succAbove,
        Fin.cons_succ]

lemma evalMem_weaken {n : ℕ} (k : Fin (n + 1)) (φ : MemFormula n) (u : M) (ρ : Fin n → M) :
    evalMem R (φ.weaken k) (k.insertNth (α := fun _ => M) u ρ) ↔ evalMem R φ ρ := by
  induction φ with
  | eq i j => simp [weaken_eq, weaken_mem, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp,
      evalMem_all]
  | mem i j => simp [weaken_eq, weaken_mem, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp,
      evalMem_all]
  | bot => rfl
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 k ρ) (ih2 k ρ)
  | all φ ih =>
    refine forall_congr' fun x => ?_
    rw [cons_insertNth]
    exact ih k.succ (Fin.cons x ρ)

def evalMemRel (P : M → Prop) : ∀ {n : ℕ}, MemFormula n → (Fin n → M) → Prop
  | _, .eq i j, ρ => ρ i = ρ j
  | _, .mem i j, ρ => R (ρ i) (ρ j)
  | _, .bot, _ => False
  | _, .imp φ ψ, ρ => evalMemRel P φ ρ → evalMemRel P ψ ρ
  | _, .all φ, ρ => ∀ x : M, P x → evalMemRel P φ (Fin.cons x ρ)

@[simp] lemma evalMemRel_neg (P : M → Prop) {n : ℕ} (φ : MemFormula n) (ρ : Fin n → M) :
    evalMemRel R P (mfNeg φ) ρ ↔ ¬ evalMemRel R P φ ρ := Iff.rfl

@[simp] lemma evalMemRel_and (P : M → Prop) {n : ℕ} (φ ψ : MemFormula n) (ρ : Fin n → M) :
    evalMemRel R P (mfAnd φ ψ) ρ ↔ evalMemRel R P φ ρ ∧ evalMemRel R P ψ ρ := by
  simp only [mfAnd, mfNeg, evalMemRel]; tauto

@[simp] lemma evalMemRel_or (P : M → Prop) {n : ℕ} (φ ψ : MemFormula n) (ρ : Fin n → M) :
    evalMemRel R P (mfOr φ ψ) ρ ↔ evalMemRel R P φ ρ ∨ evalMemRel R P ψ ρ := by
  simp only [mfOr, mfNeg, evalMemRel]; tauto

@[simp] lemma evalMemRel_ex (P : M → Prop) {n : ℕ} (φ : MemFormula (n + 1)) (ρ : Fin n → M) :
    evalMemRel R P (mfEx φ) ρ ↔ ∃ x : M, P x ∧ evalMemRel R P φ (Fin.cons x ρ) := by
  simp only [mfEx, mfNeg, evalMemRel]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun x hx hφ => hne ⟨x, hx, hφ⟩,
    fun ⟨x, hx, hφ⟩ h => h x hx hφ⟩

lemma evalMem_relativize {n : ℕ} (u : Fin n) (φ : MemFormula n) (ρ : Fin n → M) :
    evalMem R (φ.relativize u) ρ ↔ evalMemRel R (fun x => R x (ρ u)) φ ρ := by
  induction φ with
  | eq i j => rfl
  | mem i j => rfl
  | bot => rfl
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 u ρ) (ih2 u ρ)
  | all φ ih =>
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    simpa [Fin.cons_succ] using ih u.succ (Fin.cons x ρ)

lemma evalMemRel_weaken (P : M → Prop) {n : ℕ} (k : Fin (n + 1))
    (φ : MemFormula n) (u : M) (ρ : Fin n → M) :
    evalMemRel R P (φ.weaken k) (k.insertNth (α := fun _ => M) u ρ) ↔ evalMemRel R P φ ρ := by
  induction φ with
  | eq i j => simp [weaken_eq, weaken_mem, evalMemRel]
  | mem i j => simp [weaken_eq, weaken_mem, evalMemRel]
  | bot => rfl
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 k ρ) (ih2 k ρ)
  | all φ ih =>
    refine forall_congr' fun x => imp_congr Iff.rfl ?_
    rw [cons_insertNth]
    exact ih k.succ (Fin.cons x ρ)

lemma evalMem_relativize_weaken0 {n : ℕ} (φ : MemFormula n) (u : M) (ρ : Fin n → M) :
    evalMem R ((φ.weaken 0).relativize 0) (Fin.cons u ρ) ↔
      evalMemRel R (fun x => R x u) φ ρ := by
  rw [evalMem_relativize, Fin.cons_zero]
  have h0 : (Fin.cons u ρ : Fin (n + 1) → M) =
      (0 : Fin (n + 1)).insertNth (α := fun _ => M) u ρ := by
    ext i
    cases i using Fin.cases with
    | zero => simp
    | succ j => simp
  rw [h0]
  exact evalMemRel_weaken R (fun x => R x u) 0 φ u ρ

end MemEval

/-! ### Part 2: Semantic definitions and matching `MemFormula` builders for Direction 1 -/

section Dir1Formulas

def UPair {M : Type*} (R : M → M → Prop) (U p x y : M) : Prop :=
  R x U ∧ R y U ∧ R p U ∧ R x p ∧ R y p ∧ ∀ z : M, R z U → R z p → z = x ∨ z = y

def USing {M : Type*} (R : M → M → Prop) (U s x : M) : Prop := UPair R U s x x

def USucc {M : Type*} (R : M → M → Prop) (U x y : M) : Prop := USing R U y x

def KPair {M : Type*} (R : M → M → Prop) (U k x y : M) : Prop :=
  ∃ s t : M, USing R U s x ∧ UPair R U t x y ∧ UPair R U k s t

def KTriple {M : Type*} (R : M → M → Prop) (U w x y z : M) : Prop :=
  ∃ k : M, KPair R U k x y ∧ KPair R U w k z

def RelMem {M : Type*} (R : M → M → Prop) (U E x y : M) : Prop :=
  ∃ k : M, R k E ∧ KPair R U k x y

def Rel3Mem {M : Type*} (R : M → M → Prop) (U G x y z : M) : Prop :=
  ∃ w : M, R w G ∧ KTriple R U w x y z

def IsTreeClosed {M : Type*} (R : M → M → Prop) (e U W : M) : Prop :=
  R e W ∧ ∀ x y : M, R x W → USucc R U x y → R y W

def InTe {M : Type*} (R : M → M → Prop) (e U x : M) : Prop :=
  R x U ∧ ∀ W : M, IsTreeClosed R e U W → R x W

def IsLvlClosed {M : Type*} (R : M → M → Prop) (e U E : M) : Prop :=
  RelMem R U E e e ∧
    ∀ x₁ x₂ y₁ y₂ : M, RelMem R U E x₁ x₂ → USucc R U x₁ y₁ → USucc R U x₂ y₂ →
      RelMem R U E y₁ y₂

def LvlEq {M : Type*} (R : M → M → Prop) (e U x y : M) : Prop :=
  InTe R e U x ∧ InTe R e U y ∧ ∀ E : M, IsLvlClosed R e U E → RelMem R U E x y

def SuccRel {M : Type*} (R : M → M → Prop) (e U x y : M) : Prop :=
  InTe R e U x ∧ InTe R e U y ∧ ∃ y' : M, LvlEq R e U y y' ∧ USucc R U x y'

def IsAddClosed {M : Type*} (R : M → M → Prop) (e U G : M) : Prop :=
  (∀ x : M, InTe R e U x → Rel3Mem R U G x e x) ∧
    (∀ x y z y' z' : M, Rel3Mem R U G x y z → USucc R U y y' → USucc R U z z' →
      Rel3Mem R U G x y' z')

def AddRaw {M : Type*} (R : M → M → Prop) (e U x y z : M) : Prop :=
  InTe R e U x ∧ InTe R e U y ∧ InTe R e U z ∧ ∀ G : M, IsAddClosed R e U G → Rel3Mem R U G x y z

def AddRel {M : Type*} (R : M → M → Prop) (e U x y z : M) : Prop :=
  InTe R e U x ∧ InTe R e U y ∧ InTe R e U z ∧ ∃ z' : M, LvlEq R e U z z' ∧ AddRaw R e U x y z'

def IsMulClosed {M : Type*} (R : M → M → Prop) (e U G : M) : Prop :=
  (∀ x : M, InTe R e U x → Rel3Mem R U G x e e) ∧
    (∀ x y z y' w : M, Rel3Mem R U G x y z → USucc R U y y' → AddRaw R e U z x w →
      Rel3Mem R U G x y' w)

def MulRaw {M : Type*} (R : M → M → Prop) (e U x y z : M) : Prop :=
  InTe R e U x ∧ InTe R e U y ∧ InTe R e U z ∧ ∀ G : M, IsMulClosed R e U G → Rel3Mem R U G x y z

def MulRel {M : Type*} (R : M → M → Prop) (e U x y z : M) : Prop :=
  InTe R e U x ∧ InTe R e U y ∧ InTe R e U z ∧ ∃ z' : M, LvlEq R e U z z' ∧ MulRaw R e U x y z'

def MemNS {M : Type*} (R : M → M → Prop) (e U x X : M) : Prop :=
  ∃ x' : M, InTe R e U x' ∧ LvlEq R e U x x' ∧ R x' X

def EqS {M : Type*} (R : M → M → Prop) (e U X Y : M) : Prop :=
  ∀ x : M, InTe R e U x → (MemNS R e U x X ↔ MemNS R e U x Y)

def ParamCond {M : Type*} (R : M → M → Prop) (e U : M) : Prop :=
  (∀ x : M, ¬ R x e) ∧ R e U ∧ ∀ x y : M, R x U → R y U → ∃ p : M, UPair R U p x y

-- Syntactic formula builders

def fUPair {n : ℕ} (u p x y : Fin n) : MemFormula n :=
  mfAnd (.mem x u) (mfAnd (.mem y u) (mfAnd (.mem p u) (mfAnd (.mem x p) (mfAnd (.mem y p)
    (.all (.imp (.mem 0 u.succ) (.imp (.mem 0 p.succ) (mfOr (.eq 0 x.succ) (.eq 0 y.succ)))))))))

def fUSing {n : ℕ} (u s x : Fin n) : MemFormula n := fUPair u s x x
def fUSucc {n : ℕ} (u x y : Fin n) : MemFormula n := fUSing u y x

def fKPair {n : ℕ} (u k x y : Fin n) : MemFormula n :=
  mfEx (mfEx (mfAnd (fUSing u.succ.succ 1 x.succ.succ)
    (mfAnd (fUPair u.succ.succ 0 x.succ.succ y.succ.succ)
      (fUPair u.succ.succ k.succ.succ 1 0))))

def fKTriple {n : ℕ} (u w x y z : Fin n) : MemFormula n :=
  mfEx (mfAnd (fKPair u.succ 0 x.succ y.succ) (fKPair u.succ w.succ 0 z.succ))

def fRelMem {n : ℕ} (u E x y : Fin n) : MemFormula n :=
  mfEx (mfAnd (.mem 0 E.succ) (fKPair u.succ 0 x.succ y.succ))

def fRel3Mem {n : ℕ} (u G x y z : Fin n) : MemFormula n :=
  mfEx (mfAnd (.mem 0 G.succ) (fKTriple u.succ 0 x.succ y.succ z.succ))

def fIsTreeClosed {n : ℕ} (e u W : Fin n) : MemFormula n :=
  mfAnd (.mem e W)
    (.all (.all (.imp (.mem 1 W.succ.succ)
      (.imp (fUSucc u.succ.succ 1 0) (.mem 0 W.succ.succ)))))

def fInTe {n : ℕ} (e u x : Fin n) : MemFormula n :=
  mfAnd (.mem x u) (.all (.imp (fIsTreeClosed e.succ u.succ 0) (.mem x.succ 0)))

def fIsLvlClosed {n : ℕ} (e u E : Fin n) : MemFormula n :=
  let u4 := u.succ.succ.succ.succ
  let E4 := E.succ.succ.succ.succ
  mfAnd (fRelMem u E e e)
    (.all (.all (.all (.all
      (.imp (fRelMem u4 E4 3 2)
        (.imp (fUSucc u4 3 1) (.imp (fUSucc u4 2 0) (fRelMem u4 E4 1 0))))))))

def fLvlEq {n : ℕ} (e u x y : Fin n) : MemFormula n :=
  mfAnd (fInTe e u x) (mfAnd (fInTe e u y)
    (.all (.imp (fIsLvlClosed e.succ u.succ 0) (fRelMem u.succ 0 x.succ y.succ))))

def fSuccRel {n : ℕ} (e u x y : Fin n) : MemFormula n :=
  mfAnd (fInTe e u x) (mfAnd (fInTe e u y)
    (mfEx (mfAnd (fLvlEq e.succ u.succ y.succ 0) (fUSucc u.succ x.succ 0))))

def fIsAddClosed {n : ℕ} (e u G : Fin n) : MemFormula n :=
  let e1 := e.succ
  let u1 := u.succ
  let G1 := G.succ
  let u5 := u.succ.succ.succ.succ.succ
  let G5 := G.succ.succ.succ.succ.succ
  mfAnd (.all (.imp (fInTe e1 u1 0) (fRel3Mem u1 G1 0 e1 0)))
    (.all (.all (.all (.all (.all
      (.imp (fRel3Mem u5 G5 4 3 2)
        (.imp (fUSucc u5 3 1) (.imp (fUSucc u5 2 0) (fRel3Mem u5 G5 4 1 0)))))))))

def fAddRaw {n : ℕ} (e u x y z : Fin n) : MemFormula n :=
  mfAnd (fInTe e u x) (mfAnd (fInTe e u y) (mfAnd (fInTe e u z)
    (.all (.imp (fIsAddClosed e.succ u.succ 0)
      (fRel3Mem u.succ 0 x.succ y.succ z.succ)))))

def fAddRel {n : ℕ} (e u x y z : Fin n) : MemFormula n :=
  mfAnd (fInTe e u x) (mfAnd (fInTe e u y) (mfAnd (fInTe e u z)
    (mfEx (mfAnd (fLvlEq e.succ u.succ z.succ 0)
      (fAddRaw e.succ u.succ x.succ y.succ 0)))))

def fIsMulClosed {n : ℕ} (e u G : Fin n) : MemFormula n :=
  let e1 := e.succ
  let u1 := u.succ
  let G1 := G.succ
  let e5 := e.succ.succ.succ.succ.succ
  let u5 := u.succ.succ.succ.succ.succ
  let G5 := G.succ.succ.succ.succ.succ
  mfAnd (.all (.imp (fInTe e1 u1 0) (fRel3Mem u1 G1 0 e1 e1)))
    (.all (.all (.all (.all (.all
      (.imp (fRel3Mem u5 G5 4 3 2)
        (.imp (fUSucc u5 3 1)
          (.imp (fAddRaw e5 u5 2 4 0) (fRel3Mem u5 G5 4 1 0)))))))))

def fMulRaw {n : ℕ} (e u x y z : Fin n) : MemFormula n :=
  mfAnd (fInTe e u x) (mfAnd (fInTe e u y) (mfAnd (fInTe e u z)
    (.all (.imp (fIsMulClosed e.succ u.succ 0)
      (fRel3Mem u.succ 0 x.succ y.succ z.succ)))))

def fMulRel {n : ℕ} (e u x y z : Fin n) : MemFormula n :=
  mfAnd (fInTe e u x) (mfAnd (fInTe e u y) (mfAnd (fInTe e u z)
    (mfEx (mfAnd (fLvlEq e.succ u.succ z.succ 0)
      (fMulRaw e.succ u.succ x.succ y.succ 0)))))

def fMemNS {n : ℕ} (e u x X : Fin n) : MemFormula n :=
  mfEx (mfAnd (fInTe e.succ u.succ 0) (mfAnd (fLvlEq e.succ u.succ x.succ 0) (.mem 0 X.succ)))

def fEqS {n : ℕ} (e u X Y : Fin n) : MemFormula n :=
  .all (.imp (fInTe e.succ u.succ 0)
    (mfIff (fMemNS e.succ u.succ 0 X.succ) (fMemNS e.succ u.succ 0 Y.succ)))

def fParamCond : MemFormula 2 :=
  mfAnd (.all (mfNeg (.mem 0 1)))
    (mfAnd (.mem 0 1)
      (.all (.all (.imp (.mem 1 3) (.imp (.mem 0 3) (mfEx (fUPair 4 0 2 1)))))))

section EvalBuilders

variable {M : Type*} (R : M → M → Prop)

@[simp] lemma evalMem_fUPair {n : ℕ} (u p x y : Fin n) (ρ : Fin n → M) :
    evalMem R (fUPair u p x y) ρ ↔ UPair R (ρ u) (ρ p) (ρ x) (ρ y) := by
  simp [fUPair, UPair, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fUSing {n : ℕ} (u s x : Fin n) (ρ : Fin n → M) :
    evalMem R (fUSing u s x) ρ ↔ USing R (ρ u) (ρ s) (ρ x) := by
  simp [fUSing, USing]

@[simp] lemma evalMem_fUSucc {n : ℕ} (u x y : Fin n) (ρ : Fin n → M) :
    evalMem R (fUSucc u x y) ρ ↔ USucc R (ρ u) (ρ x) (ρ y) := by
  simp [fUSucc, USucc]

@[simp] lemma evalMem_fKPair {n : ℕ} (u k x y : Fin n) (ρ : Fin n → M) :
    evalMem R (fKPair u k x y) ρ ↔ KPair R (ρ u) (ρ k) (ρ x) (ρ y) := by
  simp [fKPair, KPair]

@[simp] lemma evalMem_fKTriple {n : ℕ} (u w x y z : Fin n) (ρ : Fin n → M) :
    evalMem R (fKTriple u w x y z) ρ ↔ KTriple R (ρ u) (ρ w) (ρ x) (ρ y) (ρ z) := by
  simp [fKTriple, KTriple]

@[simp] lemma evalMem_fRelMem {n : ℕ} (u E x y : Fin n) (ρ : Fin n → M) :
    evalMem R (fRelMem u E x y) ρ ↔ RelMem R (ρ u) (ρ E) (ρ x) (ρ y) := by
  simp [fRelMem, RelMem, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fRel3Mem {n : ℕ} (u G x y z : Fin n) (ρ : Fin n → M) :
    evalMem R (fRel3Mem u G x y z) ρ ↔ Rel3Mem R (ρ u) (ρ G) (ρ x) (ρ y) (ρ z) := by
  simp [fRel3Mem, Rel3Mem, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fIsTreeClosed {n : ℕ} (e u W : Fin n) (ρ : Fin n → M) :
    evalMem R (fIsTreeClosed e u W) ρ ↔ IsTreeClosed R (ρ e) (ρ u) (ρ W) := by
  simp [fIsTreeClosed, IsTreeClosed, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fInTe {n : ℕ} (e u x : Fin n) (ρ : Fin n → M) :
    evalMem R (fInTe e u x) ρ ↔ InTe R (ρ e) (ρ u) (ρ x) := by
  simp [fInTe, InTe, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fIsLvlClosed {n : ℕ} (e u E : Fin n) (ρ : Fin n → M) :
    evalMem R (fIsLvlClosed e u E) ρ ↔ IsLvlClosed R (ρ e) (ρ u) (ρ E) := by
  simp [fIsLvlClosed, IsLvlClosed, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fLvlEq {n : ℕ} (e u x y : Fin n) (ρ : Fin n → M) :
    evalMem R (fLvlEq e u x y) ρ ↔ LvlEq R (ρ e) (ρ u) (ρ x) (ρ y) := by
  simp [fLvlEq, LvlEq, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fSuccRel {n : ℕ} (e u x y : Fin n) (ρ : Fin n → M) :
    evalMem R (fSuccRel e u x y) ρ ↔ SuccRel R (ρ e) (ρ u) (ρ x) (ρ y) := by
  simp [fSuccRel, SuccRel]

@[simp] lemma evalMem_fIsAddClosed {n : ℕ} (e u G : Fin n) (ρ : Fin n → M) :
    evalMem R (fIsAddClosed e u G) ρ ↔ IsAddClosed R (ρ e) (ρ u) (ρ G) := by
  simp [fIsAddClosed, IsAddClosed, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fAddRaw {n : ℕ} (e u x y z : Fin n) (ρ : Fin n → M) :
    evalMem R (fAddRaw e u x y z) ρ ↔ AddRaw R (ρ e) (ρ u) (ρ x) (ρ y) (ρ z) := by
  simp [fAddRaw, AddRaw, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fAddRel {n : ℕ} (e u x y z : Fin n) (ρ : Fin n → M) :
    evalMem R (fAddRel e u x y z) ρ ↔ AddRel R (ρ e) (ρ u) (ρ x) (ρ y) (ρ z) := by
  simp [fAddRel, AddRel]

@[simp] lemma evalMem_fIsMulClosed {n : ℕ} (e u G : Fin n) (ρ : Fin n → M) :
    evalMem R (fIsMulClosed e u G) ρ ↔ IsMulClosed R (ρ e) (ρ u) (ρ G) := by
  simp [fIsMulClosed, IsMulClosed, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fMulRaw {n : ℕ} (e u x y z : Fin n) (ρ : Fin n → M) :
    evalMem R (fMulRaw e u x y z) ρ ↔ MulRaw R (ρ e) (ρ u) (ρ x) (ρ y) (ρ z) := by
  simp [fMulRaw, MulRaw, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fMulRel {n : ℕ} (e u x y z : Fin n) (ρ : Fin n → M) :
    evalMem R (fMulRel e u x y z) ρ ↔ MulRel R (ρ e) (ρ u) (ρ x) (ρ y) (ρ z) := by
  simp [fMulRel, MulRel]

@[simp] lemma evalMem_fMemNS {n : ℕ} (e u x X : Fin n) (ρ : Fin n → M) :
    evalMem R (fMemNS e u x X) ρ ↔ MemNS R (ρ e) (ρ u) (ρ x) (ρ X) := by
  simp [fMemNS, MemNS, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

@[simp] lemma evalMem_fEqS {n : ℕ} (e u X Y : Fin n) (ρ : Fin n → M) :
    evalMem R (fEqS e u X Y) ρ ↔ EqS R (ρ e) (ρ u) (ρ X) (ρ Y) := by
  simp [fEqS, EqS, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

lemma evalMem_fParamCond (ρ : Fin 2 → M) :
    evalMem R fParamCond ρ ↔ ParamCond R (ρ 0) (ρ 1) := by
  simp [fParamCond, ParamCond, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]

end EvalBuilders

end Dir1Formulas

/-! ### Part 3: Proof of Direction 1 (`Z₂` interpretable in `T`) -/

section Dir1Proof

variable {M : Type} {R : M → M → Prop}

lemma sep_def1 (hSep : HasSeparation R) (a : M) {n : ℕ} (φ : MemFormula (n + 1)) (ρ : Fin n → M) :
    ∃ u : M, ∀ x : M, R x u ↔ R x a ∧ evalMem R φ (Fin.cons x ρ) := by
  obtain ⟨u, hu⟩ := hSep n (φ.weaken 1) a ρ
  refine ⟨u, fun x => (hu x).trans (and_congr_right fun _ => ?_)⟩
  have h1 : (Fin.cons x (Fin.cons a ρ) : Fin (n + 2) → M) =
      (1 : Fin (n + 2)).insertNth (α := fun _ => M) a (Fin.cons x ρ) := by
    have h0 : (Fin.cons a ρ : Fin (n + 1) → M) =
        (0 : Fin (n + 1)).insertNth (α := fun _ => M) a ρ := by
      ext i; cases i using Fin.cases <;> simp
    rw [h0]
    exact cons_insertNth 0 x a ρ
  rw [h1]
  exact evalMem_weaken R 1 φ a (Fin.cons x ρ)

lemma exists_empty [Nonempty M] (hSep : HasSeparation R) : ∃ e : M, ∀ x : M, ¬ R x e := by
  obtain ⟨a⟩ := ‹Nonempty M›
  obtain ⟨e, he⟩ := hSep 0 .bot a Fin.elim0
  exact ⟨e, fun x hx => ((he x).mp hx).2⟩

lemma exists_pair (hT : ModelsT R) (p₁ p₂ : M) :
    ∃ v : M, ∀ x : M, R x v ↔ x = p₁ ∨ x = p₂ := by
  let ψ : MemFormula 2 := mfAnd (mfEx (.eq 0 1)) (mfEx (.eq 0 2))
  have hψ : evalMem R ψ (Fin.cons p₁ (Fin.cons p₂ Fin.elim0)) := by
    simp [ψ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
  obtain ⟨u, hu⟩ := hT.2 2 ψ (Fin.cons p₁ (Fin.cons p₂ Fin.elim0)) hψ
  rw [evalMem_relativize_weaken0] at hu
  have hu' : (∃ x, R x u ∧ x = p₁) ∧ (∃ x, R x u ∧ x = p₂) := by
    simp only [ψ, evalMemRel, mfAnd, mfEx, mfNeg, Fin.cons_zero, fin_cons_one, fin_cons_two] at hu
    constructor
    · exact Classical.byContradiction fun hne =>
        hu fun h1 _ => h1 fun x hx hxe => hne ⟨x, hx, hxe⟩
    · exact Classical.byContradiction fun hne =>
        hu fun _ h2 => h2 fun x hx hxe => hne ⟨x, hx, hxe⟩
  have hp1 : R p₁ u := by rcases hu'.1 with ⟨x, hx, rfl⟩; exact hx
  have hp2 : R p₂ u := by rcases hu'.2 with ⟨x, hx, rfl⟩; exact hx
  obtain ⟨v, hv⟩ := sep_def1 hT.1 u (mfOr (.eq 0 1) (.eq 0 2)) (Fin.cons p₁ (Fin.cons p₂ Fin.elim0))
  refine ⟨v, fun x => (hv x).trans ?_⟩
  simp only [evalMem_or, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
      Fin.cons_zero, fin_cons_one, fin_cons_two]
  constructor
  · exact fun h => h.2
  · rintro (rfl | rfl)
    · exact ⟨hp1, Or.inl rfl⟩
    · exact ⟨hp2, Or.inr rfl⟩

lemma exists_paramCond [Nonempty M] (hT : ModelsT R) :
    ∃ ρ : Fin 2 → M, evalMem R fParamCond ρ := by
  obtain ⟨e, he⟩ := exists_empty hT.1
  let Φ : MemFormula 1 :=
    mfAnd (mfEx (.eq 0 1))
      (.all (.all (mfEx (mfAnd (.mem 2 0) (mfAnd (.mem 1 0)
        (.all (.imp (.mem 0 1) (mfOr (.eq 0 3) (.eq 0 2)))))))))
  have hΦ : evalMem R Φ (Fin.cons e Fin.elim0) := by
    simp only [Φ, evalMem_and, evalMem_ex, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp,
        evalMem_all, evalMem_or, Fin.cons_zero,
      fin_cons_one, fin_cons_two, fin_cons_three]
    refine ⟨⟨e, rfl⟩, fun x y => ?_⟩
    obtain ⟨v, hv⟩ := exists_pair hT x y
    exact ⟨v, (hv x).mpr (Or.inl rfl), (hv y).mpr (Or.inr rfl), fun z hz => (hv z).mp hz⟩
  obtain ⟨U, hU⟩ := hT.2 1 Φ (Fin.cons e Fin.elim0) hΦ
  rw [evalMem_relativize_weaken0] at hU
  simp only [Φ, evalMemRel_and, evalMemRel_ex, evalMemRel, evalMemRel_or, Fin.cons_zero,
    fin_cons_one, fin_cons_two, fin_cons_three] at hU
  have heU : R e U := by rcases hU.1 with ⟨x, hx, rfl⟩; exact hx
  refine ⟨Fin.cons e (Fin.cons U Fin.elim0), ?_⟩
  rw [evalMem_fParamCond]
  refine ⟨he, heU, fun x y hx hy => ?_⟩
  obtain ⟨p, hpU, hxp, hyp, hzp⟩ := hU.2 x hx y hy
  exact ⟨p, hx, hy, hpU, hxp, hyp, hzp⟩

lemma upair_decode {U p x y x' y' : M}
    (h1 : UPair R U p x y) (h2 : UPair R U p x' y') :
    (x = x' ∧ y = y') ∨ (x = y' ∧ y = x') := by
  have hx : x = x' ∨ x = y' := h2.2.2.2.2.2 x h1.1 h1.2.2.2.1
  have hy : y = x' ∨ y = y' := h2.2.2.2.2.2 y h1.2.1 h1.2.2.2.2.1
  have hx' : x' = x ∨ x' = y := h1.2.2.2.2.2 x' h2.1 h2.2.2.2.1
  have hy' : y' = x ∨ y' = y := h1.2.2.2.2.2 y' h2.2.1 h2.2.2.2.2.1
  rcases hx with rfl | rfl
  · rcases hy with rfl | rfl
    · rcases hy' with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  · rcases hy with rfl | rfl
    · exact Or.inr ⟨rfl, rfl⟩
    · rcases hx' with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩

lemma using_decode {U s x x' : M} (h1 : USing R U s x) (h2 : USing R U s x') : x = x' := by
  rcases upair_decode h1 h2 with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h

lemma kpair_exists {e U x y : M} (hP : ParamCond R e U) (hx : R x U) (hy : R y U) :
    ∃ k : M, KPair R U k x y := by
  obtain ⟨s, hs⟩ := hP.2.2 x x hx hx
  obtain ⟨t, ht⟩ := hP.2.2 x y hx hy
  obtain ⟨k, hk⟩ := hP.2.2 s t hs.2.2.1 ht.2.2.1
  exact ⟨k, s, t, hs, ht, hk⟩

lemma kpair_mem_U {U k x y : M} (h : KPair R U k x y) : R k U := by
  rcases h with ⟨_, _, _, _, hk⟩; exact hk.2.2.1

lemma kpair_decode {U k x y x' y' : M}
    (h1 : KPair R U k x y) (h2 : KPair R U k x' y') : x = x' ∧ y = y' := by
  rcases h1 with ⟨s, t, hs, ht, hk⟩
  rcases h2 with ⟨s', t', hs', ht', hk'⟩
  rcases upair_decode hk hk' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hx := using_decode hs hs'
    rcases upair_decode ht ht' with ⟨_, hy⟩ | ⟨hxy', hyx'⟩
    · exact ⟨hx, hy⟩
    · exact ⟨hx, hyx'.trans (hx.symm.trans hxy')⟩
  · have hx' : x' = x := by
      rcases hs.2.2.2.2.2 x' ht'.1 ht'.2.2.2.1 with h | h <;> exact h
    have hy' : y' = x := by
      rcases hs.2.2.2.2.2 y' ht'.2.1 ht'.2.2.2.2.1 with h | h <;> exact h
    have hy : y = x' := by
      rcases hs'.2.2.2.2.2 y ht.2.1 ht.2.2.2.2.1 with h | h <;> exact h
    exact ⟨hx'.symm, hy.trans (hx'.trans hy'.symm)⟩

lemma ktriple_exists {e U x y z : M} (hP : ParamCond R e U)
    (hx : R x U) (hy : R y U) (hz : R z U) : ∃ w : M, KTriple R U w x y z := by
  obtain ⟨k, hk⟩ := kpair_exists hP hx hy
  obtain ⟨w, hw⟩ := kpair_exists hP (kpair_mem_U hk) hz
  exact ⟨w, k, hk, hw⟩

lemma ktriple_decode {U w x y z x' y' z' : M}
    (h1 : KTriple R U w x y z) (h2 : KTriple R U w x' y' z') :
    x = x' ∧ y = y' ∧ z = z' := by
  rcases h1 with ⟨k, hk, hw⟩
  rcases h2 with ⟨k', hk', hw'⟩
  obtain ⟨rfl, rfl⟩ := kpair_decode hw hw'
  obtain ⟨rfl, rfl⟩ := kpair_decode hk hk'
  exact ⟨rfl, rfl, rfl⟩

lemma usucc_ne_empty {e U x y : M} (hP : ParamCond R e U) (h : USucc R U x y) : y ≠ e := by
  intro hy
  subst hy
  exact hP.1 x h.2.2.2.1

lemma usucc_exists {e U x : M} (hP : ParamCond R e U) (hx : R x U) :
    ∃ y : M, USucc R U x y := hP.2.2 x x hx hx

lemma usucc_left_unique {U x₁ x₂ y : M} (h1 : USucc R U x₁ y) (h2 : USucc R U x₂ y) :
    x₁ = x₂ := using_decode h1 h2

lemma inTe_empty {e U : M} (hP : ParamCond R e U) : InTe R e U e :=
  ⟨hP.2.1, fun _ hW => hW.1⟩

lemma inTe_succ {e U x y : M} (hx : InTe R e U x) (hxy : USucc R U x y) : InTe R e U y :=
  ⟨hxy.2.2.1, fun W hW => hW.2 x y (hx.2 W hW) hxy⟩

lemma tree_ind (hSep : HasSeparation R) {e U : M} (hP : ParamCond R e U)
    {n : ℕ} (φ : MemFormula (n + 1)) (ρ : Fin n → M)
    (h0 : evalMem R φ (Fin.cons e ρ))
    (hs : ∀ x y : M, InTe R e U x → evalMem R φ (Fin.cons x ρ) →
      USucc R U x y → evalMem R φ (Fin.cons y ρ)) :
    ∀ x : M, InTe R e U x → evalMem R φ (Fin.cons x ρ) := by
  let ψ : MemFormula (n + 3) :=
    mfAnd (fInTe 1 2 0) (mfRename (Fin.cons 0 (fun i => i.succ.succ.succ)) φ)
  obtain ⟨W, hW⟩ := sep_def1 hSep U ψ (Fin.cons e (Fin.cons U ρ))
  have hW_iff : ∀ x, R x W ↔ R x U ∧ InTe R e U x ∧ evalMem R φ (Fin.cons x ρ) := by
    intro x
    refine (hW x).trans (and_congr_right fun _ => ?_)
    simp only [ψ, evalMem_and, evalMem_fInTe, evalMem_rename, Fin.cons_zero,
      fin_cons_one, fin_cons_two]
    refine and_congr Iff.rfl ?_
    have hcomp : Fin.cons x (Fin.cons e (Fin.cons U ρ)) ∘
        Fin.cons 0 (fun i : Fin n => i.succ.succ.succ) = Fin.cons x ρ := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => rfl
    rw [hcomp]
  have hcl : IsTreeClosed R e U W := by
    refine ⟨(hW_iff e).mpr ⟨hP.2.1, inTe_empty hP, h0⟩, fun x y hxW hxy => ?_⟩
    obtain ⟨_, hxT, hxφ⟩ := (hW_iff x).mp hxW
    exact (hW_iff y).mpr ⟨hxy.2.2.1, inTe_succ hxT hxy, hs x y hxT hxφ hxy⟩
  intro x hx
  exact ((hW_iff x).mp (hx.2 W hcl)).2.2

lemma inTe_cases (hSep : HasSeparation R) {e U x : M} (hP : ParamCond R e U)
    (hx : InTe R e U x) : x = e ∨ ∃ x' : M, InTe R e U x' ∧ USucc R U x' x := by
  let φ : MemFormula 3 :=
    mfOr (.eq 0 1) (mfEx (mfAnd (fInTe 2 3 0) (fUSucc 3 0 1)))
  have h := tree_ind hSep hP φ (Fin.cons e (Fin.cons U Fin.elim0))
    (by simp [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all])
    (fun a b ha _ hab => by
      simp only [φ, evalMem_or, evalMem_ex, evalMem_and, evalMem_fInTe, evalMem_fUSucc,
        evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all, Fin.cons_zero,
            fin_cons_one, fin_cons_two, fin_cons_three]
      exact Or.inr ⟨a, ha, hab⟩) x hx
  simpa [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all] using h

lemma rel2_sep (hSep : HasSeparation R) {e U : M} (hP : ParamCond R e U)
    {n : ℕ} (φ : MemFormula (n + 2)) (ρ : Fin n → M) :
    ∃ E : M, ∀ x y : M, R x U → R y U →
      (RelMem R U E x y ↔ evalMem R φ (Fin.cons x (Fin.cons y ρ))) := by
  let ψ : MemFormula (n + 2) :=
    mfEx (mfEx (mfAnd (fKPair 3 2 1 0)
      (mfRename (Fin.cons 1 (Fin.cons 0 (fun i => i.succ.succ.succ.succ))) φ)))
  obtain ⟨E, hE⟩ := sep_def1 hSep U ψ (Fin.cons U ρ)
  refine ⟨E, fun x y hx hy => ?_⟩
  have hE_iff : ∀ k, R k E ↔ R k U ∧ ∃ a b, KPair R U k a b ∧
      evalMem R φ (Fin.cons a (Fin.cons b ρ)) := by
    intro k
    refine (hE k).trans (and_congr_right fun _ => ?_)
    simp only [ψ, evalMem_ex, evalMem_and, evalMem_fKPair, evalMem_rename,
      Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three]
    refine exists_congr fun a => exists_congr fun b => and_congr Iff.rfl ?_
    have hcomp : Fin.cons b (Fin.cons a (Fin.cons k (Fin.cons U ρ))) ∘
        Fin.cons 1 (Fin.cons 0 (fun i : Fin n => i.succ.succ.succ.succ)) =
        Fin.cons a (Fin.cons b ρ) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ m => rfl
    rw [hcomp]
  constructor
  · rintro ⟨k, hkE, hkxy⟩
    obtain ⟨_, a, b, hkab, hφ⟩ := (hE_iff k).mp hkE
    obtain ⟨rfl, rfl⟩ := kpair_decode hkxy hkab
    exact hφ
  · intro hφ
    obtain ⟨k, hkxy⟩ := kpair_exists hP hx hy
    exact ⟨k, (hE_iff k).mpr ⟨kpair_mem_U hkxy, x, y, hkxy, hφ⟩, hkxy⟩

lemma rel3_sep (hSep : HasSeparation R) {e U : M} (hP : ParamCond R e U)
    {n : ℕ} (φ : MemFormula (n + 3)) (ρ : Fin n → M) :
    ∃ G : M, ∀ x y z : M, R x U → R y U → R z U →
      (Rel3Mem R U G x y z ↔ evalMem R φ (Fin.cons x (Fin.cons y (Fin.cons z ρ)))) := by
  let ψ : MemFormula (n + 2) :=
    mfEx (mfEx (mfEx (mfAnd (fKTriple 4 3 2 1 0)
      (mfRename (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 (fun i => i.succ.succ.succ.succ.succ)))) φ))))
  obtain ⟨G, hG⟩ := sep_def1 hSep U ψ (Fin.cons U ρ)
  refine ⟨G, fun x y z hx hy hz => ?_⟩
  have hG_iff : ∀ w, R w G ↔ R w U ∧ ∃ a b c, KTriple R U w a b c ∧
      evalMem R φ (Fin.cons a (Fin.cons b (Fin.cons c ρ))) := by
    intro w
    refine (hG w).trans (and_congr_right fun _ => ?_)
    simp only [ψ, evalMem_ex, evalMem_and, evalMem_fKTriple, evalMem_rename,
      Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three, fin_cons_four]
    refine exists_congr fun a => exists_congr fun b => exists_congr fun c =>
      and_congr Iff.rfl ?_
    have hcomp : Fin.cons c (Fin.cons b (Fin.cons a (Fin.cons w (Fin.cons U ρ)))) ∘
        Fin.cons 2 (Fin.cons 1 (Fin.cons 0 (fun i : Fin n => i.succ.succ.succ.succ.succ))) =
        Fin.cons a (Fin.cons b (Fin.cons c ρ)) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ m =>
          cases m using Fin.cases with
          | zero => rfl
          | succ r => rfl
    rw [hcomp]
  constructor
  · rintro ⟨w, hwG, hwxyz⟩
    obtain ⟨_, a, b, c, hwabc, hφ⟩ := (hG_iff w).mp hwG
    obtain ⟨rfl, rfl, rfl⟩ := ktriple_decode hwxyz hwabc
    exact hφ
  · intro hφ
    obtain ⟨w, hwxyz⟩ := ktriple_exists hP hx hy hz
    have hwU : R w U := by rcases hwxyz with ⟨_, _, h⟩; exact kpair_mem_U h
    exact ⟨w, (hG_iff w).mpr ⟨hwU, x, y, z, hwxyz, hφ⟩, hwxyz⟩

lemma lvlEq_empty {e U : M} (hP : ParamCond R e U) : LvlEq R e U e e :=
  ⟨inTe_empty hP, inTe_empty hP, fun _ hE => hE.1⟩

lemma lvlEq_succ {e U x₁ x₂ y₁ y₂ : M}
    (h : LvlEq R e U x₁ x₂) (h1 : USucc R U x₁ y₁) (h2 : USucc R U x₂ y₂) :
    LvlEq R e U y₁ y₂ :=
  ⟨inTe_succ h.1 h1, inTe_succ h.2.1 h2, fun E hE => hE.2 x₁ x₂ y₁ y₂ (h.2.2 E hE) h1 h2⟩

lemma lvlEq_ind (hSep : HasSeparation R) {e U : M} (hP : ParamCond R e U)
    {n : ℕ} (φ : MemFormula (n + 2)) (ρ : Fin n → M)
    (h0 : evalMem R φ (Fin.cons e (Fin.cons e ρ)))
    (hs : ∀ x₁ x₂ y₁ y₂ : M, LvlEq R e U x₁ x₂ →
      evalMem R φ (Fin.cons x₁ (Fin.cons x₂ ρ)) →
      USucc R U x₁ y₁ → USucc R U x₂ y₂ →
      evalMem R φ (Fin.cons y₁ (Fin.cons y₂ ρ))) :
    ∀ x y : M, LvlEq R e U x y → evalMem R φ (Fin.cons x (Fin.cons y ρ)) := by
  let ψ : MemFormula (n + 4) :=
    mfAnd (fLvlEq 2 3 0 1)
      (mfRename (Fin.cons 0 (Fin.cons 1 (fun i => i.succ.succ.succ.succ))) φ)
  obtain ⟨E, hE⟩ := rel2_sep hSep hP ψ (Fin.cons e (Fin.cons U ρ))
  have hE_iff : ∀ x y, R x U → R y U →
      (RelMem R U E x y ↔ LvlEq R e U x y ∧ evalMem R φ (Fin.cons x (Fin.cons y ρ))) := by
    intro x y hx hy
    refine (hE x y hx hy).trans ?_
    simp only [ψ, evalMem_and, evalMem_fLvlEq, evalMem_rename,
      Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three]
    refine and_congr Iff.rfl ?_
    have hcomp : Fin.cons x (Fin.cons y (Fin.cons e (Fin.cons U ρ))) ∘
        Fin.cons 0 (Fin.cons 1 (fun i : Fin n => i.succ.succ.succ.succ)) =
        Fin.cons x (Fin.cons y ρ) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ m => rfl
    rw [hcomp]
  have hcl : IsLvlClosed R e U E := by
    refine ⟨(hE_iff e e hP.2.1 hP.2.1).mpr ⟨lvlEq_empty hP, h0⟩, fun x₁ x₂ y₁ y₂ hR h1 h2 => ?_⟩
    obtain ⟨hL, hφ⟩ := (hE_iff x₁ x₂ h1.1 h2.1).mp hR
    exact (hE_iff y₁ y₂ h1.2.2.1 h2.2.2.1).mpr ⟨lvlEq_succ hL h1 h2, hs x₁ x₂ y₁ y₂ hL hφ h1 h2⟩
  intro x y hxy
  exact ((hE_iff x y hxy.1.1 hxy.2.1.1).mp (hxy.2.2 E hcl)).2

lemma lvlEq_refl (hSep : HasSeparation R) {e U x : M} (hP : ParamCond R e U)
    (hx : InTe R e U x) : LvlEq R e U x x := by
  have h := tree_ind hSep hP (fLvlEq 1 2 0 0) (Fin.cons e (Fin.cons U Fin.elim0))
    (by simpa using lvlEq_empty hP)
    (fun a b _ ha hab => by
      simp only [evalMem_fLvlEq, Fin.cons_zero, fin_cons_one, fin_cons_two] at ha ⊢
      exact lvlEq_succ ha hab hab) x hx
  simpa using h

lemma lvlEq_symm (hSep : HasSeparation R) {e U x y : M} (hP : ParamCond R e U)
    (h : LvlEq R e U x y) : LvlEq R e U y x := by
  have h' := lvlEq_ind hSep hP (fLvlEq 2 3 1 0) (Fin.cons e (Fin.cons U Fin.elim0))
    (by simpa using lvlEq_empty hP)
    (fun a₁ a₂ b₁ b₂ _ hba h1 h2 => by
      simp only [evalMem_fLvlEq, Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three]
        at hba ⊢
      exact lvlEq_succ hba h2 h1) x y h
  simpa using h'

lemma lvlEq_empty_iff (hSep : HasSeparation R) {e U x y : M} (hP : ParamCond R e U)
    (h : LvlEq R e U x y) : x = e ↔ y = e := by
  have h' := lvlEq_ind hSep hP (mfIff (.eq 0 2) (.eq 1 2)) (Fin.cons e Fin.elim0)
    (by simp [evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all])
    (fun a₁ a₂ b₁ b₂ _ _ h1 h2 => by
      simp only [evalMem_iff, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          Fin.cons_zero, fin_cons_one, fin_cons_two]
      exact ⟨fun hb1 => absurd hb1 (usucc_ne_empty hP h1),
        fun hb2 => absurd hb2 (usucc_ne_empty hP h2)⟩) x y h
  simpa [evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all] using h'

lemma lvlEq_pred (hSep : HasSeparation R) {e U x₁ x₂ y₁ y₂ : M} (hP : ParamCond R e U)
    (hy : LvlEq R e U y₁ y₂) (h1 : USucc R U x₁ y₁) (h2 : USucc R U x₂ y₂) :
    LvlEq R e U x₁ x₂ := by
  let φ : MemFormula 4 :=
    mfOr (mfAnd (.eq 0 2) (.eq 1 2))
      (mfEx (mfEx (mfAnd (fUSucc 5 1 2) (mfAnd (fUSucc 5 0 3) (fLvlEq 4 5 1 0)))))
  have h := lvlEq_ind hSep hP φ (Fin.cons e (Fin.cons U Fin.elim0))
    (by simp [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all])
    (fun a₁ a₂ b₁ b₂ hL _ hb1 hb2 => by
      simp only [φ, evalMem_or, evalMem_and, evalMem_ex, evalMem_fUSucc, evalMem_fLvlEq,
        evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all, Fin.cons_zero,
            fin_cons_one, fin_cons_two, fin_cons_three,
        fin_cons_four, fin_cons_five]
      exact Or.inr ⟨a₁, a₂, hb1, hb2, hL⟩) y₁ y₂ hy
  simp only [φ, evalMem_or, evalMem_and, evalMem_ex, evalMem_fUSucc, evalMem_fLvlEq,
    evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three,
    fin_cons_four, fin_cons_five] at h
  rcases h with ⟨hy1e, _⟩ | ⟨a₁, a₂, ha1, ha2, hL⟩
  · exact absurd hy1e (usucc_ne_empty hP h1)
  · rw [← usucc_left_unique ha1 h1, ← usucc_left_unique ha2 h2]
    exact hL

lemma lvlEq_trans (hSep : HasSeparation R) {e U x y z : M} (hP : ParamCond R e U)
    (hxy : LvlEq R e U x y) (hyz : LvlEq R e U y z) : LvlEq R e U x z := by
  let φ : MemFormula 4 := .all (.imp (fLvlEq 3 4 2 0) (fLvlEq 3 4 1 0))
  have h := lvlEq_ind hSep hP φ (Fin.cons e (Fin.cons U Fin.elim0))
    (by simp [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all])
    (fun x₁ x₂ y₁ y₂ _ ih h1 h2 => by
      simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          evalMem_fLvlEq, Fin.cons_zero, fin_cons_one, fin_cons_two,
        fin_cons_three, fin_cons_four] at ih ⊢
      intro w hy2w
      have hw_ne : w ≠ e := fun hwe =>
        usucc_ne_empty hP h2 ((lvlEq_empty_iff hSep hP hy2w).mpr hwe)
      rcases inTe_cases hSep hP hy2w.2.1 with hwe | ⟨w', _, hw'w⟩
      · exact absurd hwe hw_ne
      · have hx2w' := lvlEq_pred hSep hP hy2w h2 hw'w
        exact lvlEq_succ (ih w' hx2w') h1 hw'w) x y hxy
  simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all, evalMem_fLvlEq,
      Fin.cons_zero, fin_cons_one, fin_cons_two,
    fin_cons_three, fin_cons_four] at h
  exact h z hyz

lemma addRaw_ind (hSep : HasSeparation R) {e U : M} (hP : ParamCond R e U)
    {n : ℕ} (φ : MemFormula (n + 3)) (ρ : Fin n → M)
    (h0 : ∀ x : M, InTe R e U x → evalMem R φ (Fin.cons x (Fin.cons e (Fin.cons x ρ))))
    (hs : ∀ x y z y' z' : M, AddRaw R e U x y z →
      evalMem R φ (Fin.cons x (Fin.cons y (Fin.cons z ρ))) →
      USucc R U y y' → USucc R U z z' →
      evalMem R φ (Fin.cons x (Fin.cons y' (Fin.cons z' ρ)))) :
    ∀ x y z : M, AddRaw R e U x y z → evalMem R φ (Fin.cons x (Fin.cons y (Fin.cons z ρ))) := by
  let ψ : MemFormula (n + 5) :=
    mfAnd (fAddRaw 3 4 0 1 2)
      (mfRename (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 (fun i => i.succ.succ.succ.succ.succ)))) φ)
  obtain ⟨G, hG⟩ := rel3_sep hSep hP ψ (Fin.cons e (Fin.cons U ρ))
  have hG_iff : ∀ x y z, R x U → R y U → R z U →
      (Rel3Mem R U G x y z ↔ AddRaw R e U x y z ∧
        evalMem R φ (Fin.cons x (Fin.cons y (Fin.cons z ρ)))) := by
    intro x y z hx hy hz
    refine (hG x y z hx hy hz).trans ?_
    simp only [ψ, evalMem_and, evalMem_fAddRaw, evalMem_rename, Fin.cons_zero,
      fin_cons_one, fin_cons_two, fin_cons_three, fin_cons_four]
    refine and_congr Iff.rfl ?_
    have hcomp : Fin.cons x (Fin.cons y (Fin.cons z (Fin.cons e (Fin.cons U ρ)))) ∘
        Fin.cons 0 (Fin.cons 1 (Fin.cons 2 (fun i : Fin n => i.succ.succ.succ.succ.succ))) =
        Fin.cons x (Fin.cons y (Fin.cons z ρ)) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ m =>
          cases m using Fin.cases with
          | zero => rfl
          | succ r => rfl
    rw [hcomp]
  have hcl : IsAddClosed R e U G := by
    refine ⟨fun x hx => (hG_iff x e x hx.1 hP.2.1 hx.1).mpr
      ⟨⟨hx, inTe_empty hP, hx, fun _ hG' => hG'.1 x hx⟩, h0 x hx⟩,
      fun x y z y' z' hR hy hz => ?_⟩
    have hxU : R x U := by
      rcases hR with ⟨w, _, k, ⟨s, t, hs, _, _⟩, _⟩; exact hs.1
    obtain ⟨hA, hφ⟩ := (hG_iff x y z hxU hy.1 hz.1).mp hR
    refine (hG_iff x y' z' hxU hy.2.2.1 hz.2.2.1).mpr ⟨?_, hs x y z y' z' hA hφ hy hz⟩
    exact ⟨hA.1, inTe_succ hA.2.1 hy, inTe_succ hA.2.2.1 hz,
      fun G' hG' => hG'.2 x y z y' z' (hA.2.2.2 G' hG') hy hz⟩
  intro x y z hA
  exact ((hG_iff x y z hA.1.1 hA.2.1.1 hA.2.2.1.1).mp (hA.2.2.2 G hcl)).2

lemma addRaw_inv (hSep : HasSeparation R) {e U x y z : M} (hP : ParamCond R e U)
    (h : AddRaw R e U x y z) :
    (y = e ∧ z = x) ∨ ∃ y₀ z₀ : M, AddRaw R e U x y₀ z₀ ∧ USucc R U y₀ y ∧ USucc R U z₀ z := by
  let φ : MemFormula 5 :=
    mfOr (mfAnd (.eq 1 3) (.eq 2 0))
      (mfEx (mfEx (mfAnd (fAddRaw 5 6 2 1 0) (mfAnd (fUSucc 6 1 3) (fUSucc 6 0 4)))))
  have h' := addRaw_ind hSep hP φ (Fin.cons e (Fin.cons U Fin.elim0))
    (fun a _ => by simp [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all])
    (fun a b c b' c' hA _ hb hc => by
      simp only [φ, evalMem_or, evalMem_and, evalMem_ex, evalMem_fAddRaw, evalMem_fUSucc,
        evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all, Fin.cons_zero,
            fin_cons_one, fin_cons_two, fin_cons_three,
        fin_cons_four, fin_cons_five, fin_cons_six]
      exact Or.inr ⟨b, c, hA, hb, hc⟩) x y z h
  simpa [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all] using h'

lemma addRaw_total (hSep : HasSeparation R) {e U x y : M} (hP : ParamCond R e U)
    (hx : InTe R e U x) (hy : InTe R e U y) : ∃ z : M, AddRaw R e U x y z := by
  let φ : MemFormula 4 := mfEx (fAddRaw 3 4 2 1 0)
  have h := tree_ind hSep hP φ (Fin.cons x (Fin.cons e (Fin.cons U Fin.elim0)))
    (by
      simp only [φ, evalMem_ex, evalMem_fAddRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four]
      exact ⟨x, hx, inTe_empty hP, hx, fun _ hG => hG.1 x hx⟩)
    (fun b b' _ ih hbb' => by
      simp only [φ, evalMem_ex, evalMem_fAddRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four] at ih ⊢
      obtain ⟨c, hA⟩ := ih
      obtain ⟨c', hcc'⟩ := usucc_exists hP hA.2.2.1.1
      exact ⟨c', hA.1, inTe_succ hA.2.1 hbb', inTe_succ hA.2.2.1 hcc',
        fun G hG => hG.2 x b c b' c' (hA.2.2.2 G hG) hbb' hcc'⟩) y hy
  simpa [φ] using h

lemma addRaw_congr_unique (hSep : HasSeparation R) {e U x₁ x₂ y₁ y₂ z₁ z₂ : M}
    (hP : ParamCond R e U) (hx : LvlEq R e U x₁ x₂) (hy : LvlEq R e U y₁ y₂)
    (h1 : AddRaw R e U x₁ y₁ z₁) (h2 : AddRaw R e U x₂ y₂ z₂) : LvlEq R e U z₁ z₂ := by
  let φ : MemFormula 5 :=
    .all (.all (.all (.imp (fLvlEq 6 7 3 2)
      (.imp (fAddRaw 6 7 4 3 1) (.imp (fAddRaw 6 7 5 2 0) (fLvlEq 6 7 1 0))))))
  have h := tree_ind hSep hP φ
    (Fin.cons x₁ (Fin.cons x₂ (Fin.cons e (Fin.cons U Fin.elim0))))
    (by
      simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          evalMem_fLvlEq, evalMem_fAddRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four, fin_cons_five, fin_cons_six, fin_cons_seven]
      intro b₂ c₁ c₂ heb₂ hA1 hA2
      have hb2e : b₂ = e := (lvlEq_empty_iff hSep hP heb₂).mp rfl
      subst hb2e
      rcases addRaw_inv hSep hP hA1 with ⟨_, rfl⟩ | ⟨_, _, _, hb, _⟩
      · rcases addRaw_inv hSep hP hA2 with ⟨_, rfl⟩ | ⟨_, _, _, hb, _⟩
        · exact hx
        · exact absurd rfl (usucc_ne_empty hP hb)
      · exact absurd rfl (usucc_ne_empty hP hb))
    (fun b₁ b₁' _ ih hbb' => by
      simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          evalMem_fLvlEq, evalMem_fAddRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four, fin_cons_five, fin_cons_six, fin_cons_seven]
        at ih ⊢
      intro b₂' c₁' c₂' hLb hA1 hA2
      rcases addRaw_inv hSep hP hA1 with ⟨hb1e, _⟩ | ⟨b₀, c₀, hA0, hb0, hc0⟩
      · exact absurd hb1e (usucc_ne_empty hP hbb')
      · have hb0_eq : b₀ = b₁ := usucc_left_unique hb0 hbb'
        subst hb0_eq
        rcases addRaw_inv hSep hP hA2 with ⟨hb2e, _⟩ | ⟨d₀, e₀, hA20, hd0, he0⟩
        · exact absurd ((lvlEq_empty_iff hSep hP hLb).mpr hb2e) (usucc_ne_empty hP hbb')
        · have hLb0 := lvlEq_pred hSep hP hLb hbb' hd0
          exact lvlEq_succ (ih d₀ c₀ e₀ hLb0 hA0 hA20) hc0 he0) y₁ hy.1
  simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all, evalMem_fLvlEq,
      evalMem_fAddRaw, Fin.cons_zero, fin_cons_one,
    fin_cons_two, fin_cons_three, fin_cons_four, fin_cons_five, fin_cons_six, fin_cons_seven] at h
  exact h y₂ z₁ z₂ hy h1 h2

lemma mulRaw_ind (hSep : HasSeparation R) {e U : M} (hP : ParamCond R e U)
    {n : ℕ} (φ : MemFormula (n + 3)) (ρ : Fin n → M)
    (h0 : ∀ x : M, InTe R e U x → evalMem R φ (Fin.cons x (Fin.cons e (Fin.cons e ρ))))
    (hs : ∀ x y z y' w : M, MulRaw R e U x y z →
      evalMem R φ (Fin.cons x (Fin.cons y (Fin.cons z ρ))) →
      USucc R U y y' → AddRaw R e U z x w →
      evalMem R φ (Fin.cons x (Fin.cons y' (Fin.cons w ρ)))) :
    ∀ x y z : M, MulRaw R e U x y z → evalMem R φ (Fin.cons x (Fin.cons y (Fin.cons z ρ))) := by
  let ψ : MemFormula (n + 5) :=
    mfAnd (fMulRaw 3 4 0 1 2)
      (mfRename (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 (fun i => i.succ.succ.succ.succ.succ)))) φ)
  obtain ⟨G, hG⟩ := rel3_sep hSep hP ψ (Fin.cons e (Fin.cons U ρ))
  have hG_iff : ∀ x y z, R x U → R y U → R z U →
      (Rel3Mem R U G x y z ↔ MulRaw R e U x y z ∧
        evalMem R φ (Fin.cons x (Fin.cons y (Fin.cons z ρ)))) := by
    intro x y z hx hy hz
    refine (hG x y z hx hy hz).trans ?_
    simp only [ψ, evalMem_and, evalMem_fMulRaw, evalMem_rename, Fin.cons_zero,
      fin_cons_one, fin_cons_two, fin_cons_three, fin_cons_four]
    refine and_congr Iff.rfl ?_
    have hcomp : Fin.cons x (Fin.cons y (Fin.cons z (Fin.cons e (Fin.cons U ρ)))) ∘
        Fin.cons 0 (Fin.cons 1 (Fin.cons 2 (fun i : Fin n => i.succ.succ.succ.succ.succ))) =
        Fin.cons x (Fin.cons y (Fin.cons z ρ)) := by
      ext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j =>
        cases j using Fin.cases with
        | zero => rfl
        | succ m =>
          cases m using Fin.cases with
          | zero => rfl
          | succ r => rfl
    rw [hcomp]
  have hcl : IsMulClosed R e U G := by
    refine ⟨fun x hx => (hG_iff x e e hx.1 hP.2.1 hP.2.1).mpr
      ⟨⟨hx, inTe_empty hP, inTe_empty hP, fun _ hG' => hG'.1 x hx⟩, h0 x hx⟩,
      fun x y z y' w hR hy hAdd => ?_⟩
    obtain ⟨hM, hφ⟩ := (hG_iff x y z hAdd.2.1.1 hy.1 hAdd.1.1).mp hR
    refine (hG_iff x y' w hAdd.2.1.1 hy.2.2.1 hAdd.2.2.1.1).mpr ⟨?_, hs x y z y' w hM hφ hy hAdd⟩
    exact ⟨hM.1, inTe_succ hM.2.1 hy, hAdd.2.2.1,
      fun G' hG' => hG'.2 x y z y' w (hM.2.2.2 G' hG') hy hAdd⟩
  intro x y z hM
  exact ((hG_iff x y z hM.1.1 hM.2.1.1 hM.2.2.1.1).mp (hM.2.2.2 G hcl)).2

lemma mulRaw_inv (hSep : HasSeparation R) {e U x y z : M} (hP : ParamCond R e U)
    (h : MulRaw R e U x y z) :
    (y = e ∧ z = e) ∨ ∃ y₀ z₀ : M, MulRaw R e U x y₀ z₀ ∧ USucc R U y₀ y ∧ AddRaw R e U z₀ x z := by
  let φ : MemFormula 5 :=
    mfOr (mfAnd (.eq 1 3) (.eq 2 3))
      (mfEx (mfEx (mfAnd (fMulRaw 5 6 2 1 0) (mfAnd (fUSucc 6 1 3) (fAddRaw 5 6 0 2 4)))))
  have h' := mulRaw_ind hSep hP φ (Fin.cons e (Fin.cons U Fin.elim0))
    (fun _ _ => by simp [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all])
    (fun a b c b' w hM _ hb hAdd => by
      simp only [φ, evalMem_or, evalMem_and, evalMem_ex, evalMem_fMulRaw, evalMem_fUSucc,
        evalMem_fAddRaw, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
            Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three,
        fin_cons_four, fin_cons_five, fin_cons_six]
      exact Or.inr ⟨b, c, hM, hb, hAdd⟩) x y z h
  simpa [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all] using h'

lemma mulRaw_total (hSep : HasSeparation R) {e U x y : M} (hP : ParamCond R e U)
    (hx : InTe R e U x) (hy : InTe R e U y) : ∃ z : M, MulRaw R e U x y z := by
  let φ : MemFormula 4 := mfEx (fMulRaw 3 4 2 1 0)
  have h := tree_ind hSep hP φ (Fin.cons x (Fin.cons e (Fin.cons U Fin.elim0)))
    (by
      simp only [φ, evalMem_ex, evalMem_fMulRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four]
      exact ⟨e, hx, inTe_empty hP, inTe_empty hP, fun _ hG => hG.1 x hx⟩)
    (fun b b' _ ih hbb' => by
      simp only [φ, evalMem_ex, evalMem_fMulRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four] at ih ⊢
      obtain ⟨c, hM⟩ := ih
      obtain ⟨w, hAdd⟩ := addRaw_total hSep hP hM.2.2.1 hx
      exact ⟨w, hM.1, inTe_succ hM.2.1 hbb', hAdd.2.2.1,
        fun G hG => hG.2 x b c b' w (hM.2.2.2 G hG) hbb' hAdd⟩) y hy
  simpa [φ] using h

lemma mulRaw_congr_unique (hSep : HasSeparation R) {e U x₁ x₂ y₁ y₂ z₁ z₂ : M}
    (hP : ParamCond R e U) (hx : LvlEq R e U x₁ x₂) (hy : LvlEq R e U y₁ y₂)
    (h1 : MulRaw R e U x₁ y₁ z₁) (h2 : MulRaw R e U x₂ y₂ z₂) : LvlEq R e U z₁ z₂ := by
  let φ : MemFormula 5 :=
    .all (.all (.all (.imp (fLvlEq 6 7 3 2)
      (.imp (fMulRaw 6 7 4 3 1) (.imp (fMulRaw 6 7 5 2 0) (fLvlEq 6 7 1 0))))))
  have h := tree_ind hSep hP φ
    (Fin.cons x₁ (Fin.cons x₂ (Fin.cons e (Fin.cons U Fin.elim0))))
    (by
      simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          evalMem_fLvlEq, evalMem_fMulRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four, fin_cons_five, fin_cons_six, fin_cons_seven]
      intro b₂ c₁ c₂ heb₂ hM1 hM2
      have hb2e : b₂ = e := (lvlEq_empty_iff hSep hP heb₂).mp rfl
      subst hb2e
      rcases mulRaw_inv hSep hP hM1 with ⟨_, rfl⟩ | ⟨_, _, _, hb, _⟩
      · rcases mulRaw_inv hSep hP hM2 with ⟨_, rfl⟩ | ⟨_, _, _, hb, _⟩
        · exact lvlEq_empty hP
        · exact absurd rfl (usucc_ne_empty hP hb)
      · exact absurd rfl (usucc_ne_empty hP hb))
    (fun b₁ b₁' _ ih hbb' => by
      simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          evalMem_fLvlEq, evalMem_fMulRaw, Fin.cons_zero, fin_cons_one,
        fin_cons_two, fin_cons_three, fin_cons_four, fin_cons_five, fin_cons_six, fin_cons_seven]
        at ih ⊢
      intro b₂' c₁' c₂' hLb hM1 hM2
      rcases mulRaw_inv hSep hP hM1 with ⟨hb1e, _⟩ | ⟨b₀, c₀, hM0, hb0, hAdd1⟩
      · exact absurd hb1e (usucc_ne_empty hP hbb')
      · have hb0_eq : b₀ = b₁ := usucc_left_unique hb0 hbb'
        subst hb0_eq
        rcases mulRaw_inv hSep hP hM2 with ⟨hb2e, _⟩ | ⟨d₀, e₀, hM20, hd0, hAdd2⟩
        · exact absurd ((lvlEq_empty_iff hSep hP hLb).mpr hb2e) (usucc_ne_empty hP hbb')
        · have hLb0 := lvlEq_pred hSep hP hLb hbb' hd0
          exact addRaw_congr_unique hSep hP (ih d₀ c₀ e₀ hLb0 hM0 hM20) hx hAdd1 hAdd2) y₁ hy.1
  simp only [φ, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all, evalMem_fLvlEq,
      evalMem_fMulRaw, Fin.cons_zero, fin_cons_one,
    fin_cons_two, fin_cons_three, fin_cons_four, fin_cons_five, fin_cons_six, fin_cons_seven] at h
  exact h y₂ z₁ z₂ hy h1 h2

/-! ### Syntactic translation `Z2Formula → MemFormula` (zero `by` in `def`) -/

def trTerm : ∀ {n : ℕ}, Z2Term n → MemFormula (n + 2 + 1)
  | n, .var i =>
    fLvlEq (Fin.natAdd n 0).succ (Fin.natAdd n 1).succ 0 (Fin.castAdd 2 i).succ
  | n, .zero =>
    fLvlEq (Fin.natAdd n 0).succ (Fin.natAdd n 1).succ 0 (Fin.natAdd n 0).succ
  | n, .succ t =>
    mfEx (mfAnd
      (mfRename (Fin.cons 0 (fun i => i.succ.succ)) (trTerm t))
      (fSuccRel (Fin.natAdd n 0).succ.succ (Fin.natAdd n 1).succ.succ 0 1))
  | n, .add t₁ t₂ =>
    mfEx (mfEx (mfAnd
      (mfRename (Fin.cons 1 (fun i => i.succ.succ.succ)) (trTerm t₁))
      (mfAnd
        (mfRename (Fin.cons 0 (fun i => i.succ.succ.succ)) (trTerm t₂))
        (fAddRel (Fin.natAdd n 0).succ.succ.succ (Fin.natAdd n 1).succ.succ.succ 1 0 2))))
  | n, .mul t₁ t₂ =>
    mfEx (mfEx (mfAnd
      (mfRename (Fin.cons 1 (fun i => i.succ.succ.succ)) (trTerm t₁))
      (mfAnd
        (mfRename (Fin.cons 0 (fun i => i.succ.succ.succ)) (trTerm t₂))
        (fMulRel (Fin.natAdd n 0).succ.succ.succ (Fin.natAdd n 1).succ.succ.succ 1 0 2))))

def idxTermToZ2 (n k : ℕ) : Fin (n + 2 + 1) → Fin (n + (k + 2) + 1) :=
  Fin.cases 0 (Fin.addCases (fun i => (Fin.castAdd (k + 2) i).succ)
    (fun j => (Fin.natAdd n (Fin.natAdd k j)).succ))

def idxAllN (n k : ℕ) : Fin ((n + 1) + (k + 2)) → Fin (n + (k + 2) + 1) :=
  Fin.addCases (Fin.cases 0 (fun i => (Fin.castAdd (k + 2) i).succ))
    (fun j => (Fin.natAdd n j).succ)

def idxAllS (n k : ℕ) : Fin (n + ((k + 1) + 2)) → Fin (n + (k + 2) + 1) :=
  Fin.addCases (fun i => (Fin.castAdd (k + 2) i).succ)
    (Fin.addCases (Fin.cases 0 (fun j => (Fin.natAdd n (Fin.castAdd 2 j)).succ))
      (fun p => (Fin.natAdd n (Fin.natAdd k p)).succ))

def trZ2 : ∀ {n k : ℕ}, Z2Formula n k → MemFormula (n + (k + 2))
  | n, k, .eqN t₁ t₂ =>
    mfEx (mfAnd
      (fInTe (Fin.natAdd n (Fin.natAdd k 0)).succ (Fin.natAdd n (Fin.natAdd k 1)).succ 0)
      (mfAnd (mfRename (idxTermToZ2 n k) (trTerm t₁))
        (mfRename (idxTermToZ2 n k) (trTerm t₂))))
  | n, k, .mem t X =>
    mfEx (mfAnd
      (fInTe (Fin.natAdd n (Fin.natAdd k 0)).succ (Fin.natAdd n (Fin.natAdd k 1)).succ 0)
      (mfAnd (mfRename (idxTermToZ2 n k) (trTerm t))
        (fMemNS (Fin.natAdd n (Fin.natAdd k 0)).succ (Fin.natAdd n (Fin.natAdd k 1)).succ
          0 (Fin.natAdd n (Fin.castAdd 2 X)).succ)))
  | _, _, .bot => .bot
  | _, _, .imp φ ψ => .imp (trZ2 φ) (trZ2 ψ)
  | n, k, .allN φ =>
    .all (.imp (fInTe (Fin.natAdd n (Fin.natAdd k 0)).succ
        (Fin.natAdd n (Fin.natAdd k 1)).succ 0)
      (mfRename (idxAllN n k) (trZ2 φ)))
  | n, k, .allS φ =>
    .all (mfRename (idxAllS n k) (trZ2 φ))

/-! ### Quotient `Z2Struct` construction and verification -/

def dir1Interp : ParamInterpZ2InT where
  p := 2
  paramCond := fParamCond
  domN := fInTe 1 2 0
  eqN := fLvlEq 2 3 0 1
  zeroN := fLvlEq 1 2 0 1
  succN := fSuccRel 2 3 0 1
  addN := fAddRel 3 4 0 1 2
  mulN := fMulRel 3 4 0 1 2
  domS := mfTop
  eqS := fEqS 2 3 0 1
  memNS := fMemNS 2 3 0 1

lemma dir1_valid : IsValidZ2Interp dir1Interp := by
  intro M hNonempty R hT
  refine ⟨exists_paramCond hT, ?_⟩
  intro (ρ : Fin 2 → M) hρ
  have hP : ParamCond R (ρ 0) (ρ 1) := (evalMem_fParamCond R ρ).mp hρ
  set e : M := ρ 0
  set U : M := ρ 1
  have hSep : HasSeparation R := hT.1
  let domNType := {x : M // evalMem R dir1Interp.domN (Fin.cons x ρ)}
  let domSType := {X : M // evalMem R dir1Interp.domS (Fin.cons X ρ)}
  have hdomN : ∀ x : domNType, InTe R e U x.1 := fun x => by
    simpa [dir1Interp, e, U] using x.2
  let setoidN : Setoid domNType :=
    { r := fun x y => LvlEq R e U x.1 y.1
      iseqv :=
        { refl := fun x => lvlEq_refl hSep hP (hdomN x)
          symm := fun h => lvlEq_symm hSep hP h
          trans := fun h1 h2 => lvlEq_trans hSep hP h1 h2 } }
  let setoidS : Setoid domSType :=
    { r := fun X Y => EqS R e U X.1 Y.1
      iseqv :=
        { refl := fun _ _ _ => Iff.rfl
          symm := fun h x hx => (h x hx).symm
          trans := fun h1 h2 x hx => (h1 x hx).trans (h2 x hx) } }
  let N := Quotient setoidN
  let S := Quotient setoidS
  let qN : domNType → N := Quotient.mk setoidN
  let qS : domSType → S := Quotient.mk setoidS
  have hqN_eq : ∀ x y : domNType, qN x = qN y ↔ LvlEq R e U x.1 y.1 := fun _ _ => Quotient.eq
  have hqS_eq : ∀ X Y : domSType, qS X = qS Y ↔ EqS R e U X.1 Y.1 := fun _ _ => Quotient.eq
  let eDom : domNType := ⟨e, by simpa [dir1Interp, e, U] using inTe_empty hP⟩
  let z0 : N := qN eDom
  have hsucc_ex : ∀ x : domNType, ∃ y : domNType, USucc R U x.1 y.1 := fun x => by
    obtain ⟨y, hy⟩ := usucc_exists hP (hdomN x).1
    exact ⟨⟨y, by simpa [dir1Interp, e, U] using inTe_succ (hdomN x) hy⟩, hy⟩
  let succRaw (x : domNType) : N := qN (Classical.choose (hsucc_ex x))
  have hsuccRaw_spec : ∀ x : domNType, USucc R U x.1 (Classical.choose (hsucc_ex x)).1 :=
    fun x => Classical.choose_spec (hsucc_ex x)
  let succFn : N → N := Quotient.lift succRaw fun x₁ x₂ h =>
    (hqN_eq _ _).mpr (lvlEq_succ h (hsuccRaw_spec x₁) (hsuccRaw_spec x₂))
  have hsucc_iff : ∀ x y : domNType, succFn (qN x) = qN y ↔ SuccRel R e U x.1 y.1 := by
    intro x y
    change qN (Classical.choose (hsucc_ex x)) = qN y ↔ _
    rw [hqN_eq]
    constructor
    · intro h
      exact ⟨hdomN x, hdomN y, (Classical.choose (hsucc_ex x)).1,
        lvlEq_symm hSep hP h, hsuccRaw_spec x⟩
    · rintro ⟨_, _, y', hyy', hxy'⟩
      exact lvlEq_trans hSep hP
        (lvlEq_succ (lvlEq_refl hSep hP (hdomN x)) (hsuccRaw_spec x) hxy')
        (lvlEq_symm hSep hP hyy')
  have hadd_ex : ∀ x y : domNType, ∃ z : domNType, AddRaw R e U x.1 y.1 z.1 := fun x y => by
    obtain ⟨z, hz⟩ := addRaw_total hSep hP (hdomN x) (hdomN y)
    exact ⟨⟨z, by simpa [dir1Interp, e, U] using hz.2.2.1⟩, hz⟩
  let addRawFn (x y : domNType) : N := qN (Classical.choose (hadd_ex x y))
  have haddRaw_spec : ∀ x y : domNType, AddRaw R e U x.1 y.1 (Classical.choose (hadd_ex x y)).1 :=
    fun x y => Classical.choose_spec (hadd_ex x y)
  let addFn : N → N → N := Quotient.lift₂ addRawFn fun x₁ y₁ x₂ y₂ hx hy =>
    (hqN_eq _ _).mpr (addRaw_congr_unique hSep hP hx hy (haddRaw_spec x₁ y₁) (haddRaw_spec x₂ y₂))
  have hadd_iff : ∀ x y z : domNType, addFn (qN x) (qN y) = qN z ↔ AddRel R e U x.1 y.1 z.1 := by
    intro x y z
    change qN (Classical.choose (hadd_ex x y)) = qN z ↔ _
    rw [hqN_eq]
    constructor
    · intro h
      exact ⟨hdomN x, hdomN y, hdomN z, (Classical.choose (hadd_ex x y)).1,
        lvlEq_symm hSep hP h, haddRaw_spec x y⟩
    · rintro ⟨_, _, _, z', hzz', hA⟩
      exact lvlEq_trans hSep hP
        (addRaw_congr_unique hSep hP (lvlEq_refl hSep hP (hdomN x))
          (lvlEq_refl hSep hP (hdomN y)) (haddRaw_spec x y) hA)
        (lvlEq_symm hSep hP hzz')
  have hmul_ex : ∀ x y : domNType, ∃ z : domNType, MulRaw R e U x.1 y.1 z.1 := fun x y => by
    obtain ⟨z, hz⟩ := mulRaw_total hSep hP (hdomN x) (hdomN y)
    exact ⟨⟨z, by simpa [dir1Interp, e, U] using hz.2.2.1⟩, hz⟩
  let mulRawFn (x y : domNType) : N := qN (Classical.choose (hmul_ex x y))
  have hmulRaw_spec : ∀ x y : domNType, MulRaw R e U x.1 y.1 (Classical.choose (hmul_ex x y)).1 :=
    fun x y => Classical.choose_spec (hmul_ex x y)
  let mulFn : N → N → N := Quotient.lift₂ mulRawFn fun x₁ y₁ x₂ y₂ hx hy =>
    (hqN_eq _ _).mpr (mulRaw_congr_unique hSep hP hx hy (hmulRaw_spec x₁ y₁) (hmulRaw_spec x₂ y₂))
  have hmul_iff : ∀ x y z : domNType, mulFn (qN x) (qN y) = qN z ↔ MulRel R e U x.1 y.1 z.1 := by
    intro x y z
    change qN (Classical.choose (hmul_ex x y)) = qN z ↔ _
    rw [hqN_eq]
    constructor
    · intro h
      exact ⟨hdomN x, hdomN y, hdomN z, (Classical.choose (hmul_ex x y)).1,
        lvlEq_symm hSep hP h, hmulRaw_spec x y⟩
    · rintro ⟨_, _, _, z', hzz', hM⟩
      exact lvlEq_trans hSep hP
        (mulRaw_congr_unique hSep hP (lvlEq_refl hSep hP (hdomN x))
          (lvlEq_refl hSep hP (hdomN y)) (hmulRaw_spec x y) hM)
        (lvlEq_symm hSep hP hzz')
  let memFn : N → S → Prop := Quotient.lift₂ (fun x X => MemNS R e U x.1 X.1)
    fun x₁ X₁ x₂ X₂ hx hX => propext (by
      have h1 : MemNS R e U x₁.1 X₁.1 ↔ MemNS R e U x₂.1 X₁.1 := by
        constructor
        · rintro ⟨x', hx', hL, hr⟩
          exact ⟨x', hx', lvlEq_trans hSep hP (lvlEq_symm hSep hP hx) hL, hr⟩
        · rintro ⟨x', hx', hL, hr⟩
          exact ⟨x', hx', lvlEq_trans hSep hP hx hL, hr⟩
      exact h1.trans (hX x₂.1 (hdomN x₂)))
  let Z : Z2Struct := ⟨N, S, z0, succFn, addFn, mulFn, memFn⟩
  have htrTerm : ∀ {n : ℕ} (t : Z2Term n) (v : domNType) (rN : Fin n → domNType),
      evalMem R (trTerm t) (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ)) ↔
        qN v = evalZ2Term Z t (fun i => qN (rN i)) := by
    intro n t
    induction t with
    | var i =>
      intro v rN
      simp only [trTerm, evalMem_fLvlEq, Fin.cons_zero, Fin.cons_succ, Fin.append_left,
        Fin.append_right, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
            evalZ2Term_mul]
      exact (hqN_eq v (rN i)).symm
    | zero =>
      intro v rN
      simp only [trTerm, evalMem_fLvlEq, Fin.cons_zero, Fin.cons_succ, Fin.append_right,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul]
      exact (hqN_eq v eDom).symm
    | succ t ih =>
      intro v rN
      simp only [trTerm, evalMem_ex, evalMem_and, evalMem_rename, evalMem_fSuccRel,
        Fin.cons_zero, Fin.cons_succ, Fin.append_right, evalZ2Term_var, evalZ2Term_zero,
            evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul]
      constructor
      · rintro ⟨w, hw, hsr⟩
        let wD : domNType := ⟨w, by simpa [dir1Interp, e, U] using hsr.1⟩
        have hcomp : Fin.cons w (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ)) ∘
            Fin.cons 0 (fun i => i.succ.succ) =
            Fin.cons wD.1 (Fin.append (fun i => (rN i).1) ρ) := by
          ext j; cases j using Fin.cases <;> rfl
        rw [hcomp] at hw
        have hw_eq := (ih wD rN).mp hw
        exact (((hsucc_iff wD v).mpr hsr).symm.trans (congrArg succFn hw_eq))
      · intro hv
        obtain ⟨w, hw⟩ := Quotient.exists_rep (evalZ2Term Z t (fun i => qN (rN i)))
        change qN w = evalZ2Term Z t (fun i => qN (rN i)) at hw
        refine ⟨w.1, ?_, (hsucc_iff w v).mp ((congrArg succFn hw).trans hv.symm)⟩
        have hcomp : Fin.cons w.1 (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ)) ∘
            Fin.cons 0 (fun i => i.succ.succ) =
            Fin.cons w.1 (Fin.append (fun i => (rN i).1) ρ) := by
          ext j; cases j using Fin.cases <;> rfl
        rw [hcomp]
        exact (ih w rN).mpr hw
    | add t₁ t₂ ih1 ih2 =>
      intro v rN
      simp only [trTerm, evalMem_ex, evalMem_and, evalMem_rename, evalMem_fAddRel,
        Fin.cons_zero, Fin.cons_succ, Fin.append_right, evalZ2Term_var, evalZ2Term_zero,
            evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul]
      constructor
      · rintro ⟨w₁, w₂, hw1, hw2, hadd⟩
        let w1D : domNType := ⟨w₁, by simpa [dir1Interp, e, U] using hadd.1⟩
        let w2D : domNType := ⟨w₂, by simpa [dir1Interp, e, U] using hadd.2.1⟩
        have hc1 : Fin.cons w₂ (Fin.cons w₁ (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
            Fin.cons 1 (fun i => i.succ.succ.succ) =
            Fin.cons w1D.1 (Fin.append (fun i => (rN i).1) ρ) := by
          ext j; cases j using Fin.cases <;> rfl
        have hc2 : Fin.cons w₂ (Fin.cons w₁ (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
            Fin.cons 0 (fun i => i.succ.succ.succ) =
            Fin.cons w2D.1 (Fin.append (fun i => (rN i).1) ρ) := by
          ext j; cases j using Fin.cases <;> rfl
        rw [hc1] at hw1; rw [hc2] at hw2
        have h1 := (ih1 w1D rN).mp hw1
        have h2 := (ih2 w2D rN).mp hw2
        exact ((hadd_iff w1D w2D v).mpr hadd).symm.trans (by rw [h1, h2])
      · intro hv
        obtain ⟨w₁, hw1⟩ := Quotient.exists_rep (evalZ2Term Z t₁ (fun i => qN (rN i)))
        obtain ⟨w₂, hw2⟩ := Quotient.exists_rep (evalZ2Term Z t₂ (fun i => qN (rN i)))
        change qN w₁ = evalZ2Term Z t₁ (fun i => qN (rN i)) at hw1
        change qN w₂ = evalZ2Term Z t₂ (fun i => qN (rN i)) at hw2
        refine ⟨w₁.1, w₂.1, ?_, ?_, (hadd_iff w₁ w₂ v).mp (by rw [hw1, hw2]; exact hv.symm)⟩
        · have hc1 : Fin.cons w₂.1 (Fin.cons w₁.1
              (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
              Fin.cons 1 (fun i => i.succ.succ.succ) =
              Fin.cons w₁.1 (Fin.append (fun i => (rN i).1) ρ) := by
            ext j; cases j using Fin.cases <;> rfl
          rw [hc1]; exact (ih1 w₁ rN).mpr hw1
        · have hc2 : Fin.cons w₂.1 (Fin.cons w₁.1
              (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
              Fin.cons 0 (fun i => i.succ.succ.succ) =
              Fin.cons w₂.1 (Fin.append (fun i => (rN i).1) ρ) := by
            ext j; cases j using Fin.cases <;> rfl
          rw [hc2]; exact (ih2 w₂ rN).mpr hw2
    | mul t₁ t₂ ih1 ih2 =>
      intro v rN
      simp only [trTerm, evalMem_ex, evalMem_and, evalMem_rename, evalMem_fMulRel,
        Fin.cons_zero, Fin.cons_succ, Fin.append_right, evalZ2Term_var, evalZ2Term_zero,
            evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul]
      constructor
      · rintro ⟨w₁, w₂, hw1, hw2, hmul⟩
        let w1D : domNType := ⟨w₁, by simpa [dir1Interp, e, U] using hmul.1⟩
        let w2D : domNType := ⟨w₂, by simpa [dir1Interp, e, U] using hmul.2.1⟩
        have hc1 : Fin.cons w₂ (Fin.cons w₁ (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
            Fin.cons 1 (fun i => i.succ.succ.succ) =
            Fin.cons w1D.1 (Fin.append (fun i => (rN i).1) ρ) := by
          ext j; cases j using Fin.cases <;> rfl
        have hc2 : Fin.cons w₂ (Fin.cons w₁ (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
            Fin.cons 0 (fun i => i.succ.succ.succ) =
            Fin.cons w2D.1 (Fin.append (fun i => (rN i).1) ρ) := by
          ext j; cases j using Fin.cases <;> rfl
        rw [hc1] at hw1; rw [hc2] at hw2
        have h1 := (ih1 w1D rN).mp hw1
        have h2 := (ih2 w2D rN).mp hw2
        exact ((hmul_iff w1D w2D v).mpr hmul).symm.trans (by rw [h1, h2])
      · intro hv
        obtain ⟨w₁, hw1⟩ := Quotient.exists_rep (evalZ2Term Z t₁ (fun i => qN (rN i)))
        obtain ⟨w₂, hw2⟩ := Quotient.exists_rep (evalZ2Term Z t₂ (fun i => qN (rN i)))
        change qN w₁ = evalZ2Term Z t₁ (fun i => qN (rN i)) at hw1
        change qN w₂ = evalZ2Term Z t₂ (fun i => qN (rN i)) at hw2
        refine ⟨w₁.1, w₂.1, ?_, ?_, (hmul_iff w₁ w₂ v).mp (by rw [hw1, hw2]; exact hv.symm)⟩
        · have hc1 : Fin.cons w₂.1 (Fin.cons w₁.1
              (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
              Fin.cons 1 (fun i => i.succ.succ.succ) =
              Fin.cons w₁.1 (Fin.append (fun i => (rN i).1) ρ) := by
            ext j; cases j using Fin.cases <;> rfl
          rw [hc1]; exact (ih1 w₁ rN).mpr hw1
        · have hc2 : Fin.cons w₂.1 (Fin.cons w₁.1
              (Fin.cons v.1 (Fin.append (fun i => (rN i).1) ρ))) ∘
              Fin.cons 0 (fun i => i.succ.succ.succ) =
              Fin.cons w₂.1 (Fin.append (fun i => (rN i).1) ρ) := by
            ext j; cases j using Fin.cases <;> rfl
          rw [hc2]; exact (ih2 w₂ rN).mpr hw2
  have htrZ2 : ∀ {n k : ℕ} (φ : Z2Formula n k)
      (rN : Fin n → domNType) (rS : Fin k → domSType),
      evalMem R (trZ2 φ) (Fin.append (fun i => (rN i).1)
          (Fin.append (fun j => (rS j).1) ρ)) ↔
        evalZ2 Z φ (fun i => qN (rN i)) (fun j => qS (rS j)) := by
    intro n k φ
    induction φ with
    | @eqN n k t₁ t₂ =>
      intro rN rS
      simp only [trZ2, evalMem_ex, evalMem_and, evalMem_fInTe, evalMem_rename,
        Fin.cons_zero, Fin.cons_succ, Fin.append_right, evalZ2_eqN, evalZ2_mem, evalZ2_bot,
            evalZ2_imp, evalZ2_allN, evalZ2_allS]
      have hcomp : ∀ v : M,
          Fin.cons v (Fin.append (fun i => (rN i).1) (Fin.append (fun j => (rS j).1) ρ)) ∘
            idxTermToZ2 n k = Fin.cons v (Fin.append (fun i => (rN i).1) ρ) := by
        intro v; ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.addCases <;>
            simp [idxTermToZ2, Fin.append_left, Fin.append_right]
      constructor
      · rintro ⟨v, hvT, hv1, hv2⟩
        let vD : domNType := ⟨v, by simpa [dir1Interp, e, U] using hvT⟩
        rw [hcomp v] at hv1 hv2
        exact ((htrTerm t₁ vD rN).mp hv1).symm.trans ((htrTerm t₂ vD rN).mp hv2)
      · intro heq
        obtain ⟨vD, hv⟩ := Quotient.exists_rep (evalZ2Term Z t₁ (fun i => qN (rN i)))
        refine ⟨vD.1, hdomN vD, ?_, ?_⟩
        · rw [hcomp vD.1]; exact (htrTerm t₁ vD rN).mpr hv
        · rw [hcomp vD.1]; exact (htrTerm t₂ vD rN).mpr (hv.trans heq)
    | @mem n k t X =>
      intro rN rS
      simp only [trZ2, evalMem_ex, evalMem_and, evalMem_fInTe, evalMem_rename, evalMem_fMemNS,
        Fin.cons_zero, Fin.cons_succ, Fin.append_left, Fin.append_right, evalZ2_eqN, evalZ2_mem,
            evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS]
      have hcomp : ∀ v : M,
          Fin.cons v (Fin.append (fun i => (rN i).1) (Fin.append (fun j => (rS j).1) ρ)) ∘
            idxTermToZ2 n k = Fin.cons v (Fin.append (fun i => (rN i).1) ρ) := by
        intro v; ext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j =>
          cases j using Fin.addCases <;>
            simp [idxTermToZ2, Fin.append_left, Fin.append_right]
      constructor
      · rintro ⟨v, hvT, hvt, hvm⟩
        let vD : domNType := ⟨v, by simpa [dir1Interp, e, U] using hvT⟩
        rw [hcomp v] at hvt
        have hveq : qN vD = evalZ2Term Z t (fun i => qN (rN i)) := (htrTerm t vD rN).mp hvt
        rw [← hveq]
        exact hvm
      · intro hm
        obtain ⟨vD, hv⟩ := Quotient.exists_rep (evalZ2Term Z t (fun i => qN (rN i)))
        refine ⟨vD.1, hdomN vD, ?_, ?_⟩
        · rw [hcomp vD.1]; exact (htrTerm t vD rN).mpr hv
        · rw [← hv] at hm; exact hm
    | bot => intro _ _; rfl
    | imp φ ψ ih1 ih2 => intro rN rS; exact imp_congr (ih1 rN rS) (ih2 rN rS)
    | @allN n k φ ih =>
      intro rN rS
      simp only [trZ2, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          evalMem_fInTe, evalMem_rename, Fin.cons_zero, Fin.cons_succ,
        Fin.append_right, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS]
      constructor
      · intro hall x
        obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
        have h := hall xD.1 (hdomN xD)
        let rN' : Fin (n + 1) → domNType := Fin.cons xD rN
        have hcomp : Fin.cons xD.1 (Fin.append (fun i => (rN i).1)
              (Fin.append (fun j => (rS j).1) ρ)) ∘ idxAllN n k =
            Fin.append (fun i => (rN' i).1) (Fin.append (fun j => (rS j).1) ρ) := by
          ext i
          cases i using Fin.addCases with
          | left a =>
            cases a using Fin.cases <;> simp [idxAllN, rN', Fin.append_left]
          | right b => simp [idxAllN, Fin.append_right]
        rw [hcomp] at h
        have h' := (ih rN' rS).mp h
        have hcN : (fun i => qN (rN' i)) = Fin.cons (qN xD) (fun i => qN (rN i)) := by
          ext i; cases i using Fin.cases <;> rfl
        rwa [hcN] at h'
      · intro hall x hxT
        let xD : domNType := ⟨x, by simpa [dir1Interp, e, U] using hxT⟩
        let rN' : Fin (n + 1) → domNType := Fin.cons xD rN
        have hcomp : Fin.cons xD.1 (Fin.append (fun i => (rN i).1)
              (Fin.append (fun j => (rS j).1) ρ)) ∘ idxAllN n k =
            Fin.append (fun i => (rN' i).1) (Fin.append (fun j => (rS j).1) ρ) := by
          ext i
          cases i using Fin.addCases with
          | left a =>
            cases a using Fin.cases <;> simp [idxAllN, rN', Fin.append_left]
          | right b => simp [idxAllN, Fin.append_right]
        rw [hcomp]
        apply (ih rN' rS).mpr
        have hcN : (fun i => qN (rN' i)) = Fin.cons (qN xD) (fun i => qN (rN i)) := by
          ext i; cases i using Fin.cases <;> rfl
        rw [hcN]
        exact hall (qN xD)
    | @allS n k φ ih =>
      intro rN rS
      simp only [trZ2, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all,
          evalMem_rename, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS]
      constructor
      · intro hall X
        obtain ⟨XD, rfl⟩ := Quotient.exists_rep X
        have h := hall XD.1
        let rS' : Fin (k + 1) → domSType := Fin.cons XD rS
        have hcomp : Fin.cons XD.1 (Fin.append (fun i => (rN i).1)
              (Fin.append (fun j => (rS j).1) ρ)) ∘ idxAllS n k =
            Fin.append (fun i => (rN i).1) (Fin.append (fun j => (rS' j).1) ρ) := by
          ext i
          cases i using Fin.addCases with
          | left a => simp [idxAllS, Fin.append_left]
          | right b =>
            cases b using Fin.addCases with
            | left c =>
              cases c using Fin.cases <;> simp [idxAllS, rS', Fin.append_left, Fin.append_right]
            | right d => simp [idxAllS, Fin.append_right]
        rw [hcomp] at h
        have h' := (ih rN rS').mp h
        have hcS : (fun j => qS (rS' j)) = Fin.cons (qS XD) (fun j => qS (rS j)) := by
          ext j; cases j using Fin.cases <;> rfl
        rwa [hcS] at h'
      · intro hall X
        let XD : domSType := ⟨X, by simp [dir1Interp]⟩
        let rS' : Fin (k + 1) → domSType := Fin.cons XD rS
        have hcomp : Fin.cons XD.1 (Fin.append (fun i => (rN i).1)
              (Fin.append (fun j => (rS j).1) ρ)) ∘ idxAllS n k =
            Fin.append (fun i => (rN i).1) (Fin.append (fun j => (rS' j).1) ρ) := by
          ext i
          cases i using Fin.addCases with
          | left a => simp [idxAllS, Fin.append_left]
          | right b =>
            cases b using Fin.addCases with
            | left c =>
              cases c using Fin.cases <;> simp [idxAllS, rS', Fin.append_left, Fin.append_right]
            | right d => simp [idxAllS, Fin.append_right]
        rw [hcomp]
        apply (ih rN rS').mpr
        have hcS : (fun j => qS (rS' j)) = Fin.cons (qS XD) (fun j => qS (rS j)) := by
          ext j; cases j using Fin.cases <;> rfl
        rw [hcS]
        exact hall (qS XD)
  refine ⟨Z, qN, qS, Quotient.mk_surjective, Quotient.mk_surjective, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x y; simpa [dir1Interp, e, U] using hqN_eq x y
  · intro X Y; simpa [dir1Interp, e, U] using hqS_eq X Y
  · intro x; simpa [dir1Interp, e, U, Z, z0] using hqN_eq x eDom
  · intro x y; simpa [dir1Interp, e, U, Z] using hsucc_iff x y
  · intro x y z; simpa [dir1Interp, e, U, Z] using hadd_iff x y z
  · intro x y z; simpa [dir1Interp, e, U, Z] using hmul_iff x y z
  · intro x X; simp [dir1Interp, e, U, Z, memFn, qN, qS]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. zero_ne_succ
    · intro x h
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      have hsr := (hsucc_iff xD eDom).mp h
      rcases hsr with ⟨_, _, y', hey', hxy'⟩
      exact usucc_ne_empty hP hxy' ((lvlEq_empty_iff hSep hP hey').mp rfl)
    -- 2. succ_inj
    · intro x y h
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      obtain ⟨yD, rfl⟩ := Quotient.exists_rep y
      have hL : LvlEq R e U (Classical.choose (hsucc_ex xD)).1
          (Classical.choose (hsucc_ex yD)).1 := (hqN_eq _ _).mp h
      exact (hqN_eq xD yD).mpr (lvlEq_pred hSep hP hL (hsuccRaw_spec xD) (hsuccRaw_spec yD))
    -- 3. add_zero
    · intro x
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      exact (hadd_iff xD eDom xD).mpr ⟨hdomN xD, inTe_empty hP, hdomN xD, xD.1,
        lvlEq_refl hSep hP (hdomN xD),
        ⟨hdomN xD, inTe_empty hP, hdomN xD, fun _ hG => hG.1 xD.1 (hdomN xD)⟩⟩
    -- 4. add_succ
    · intro x y
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      obtain ⟨yD, rfl⟩ := Quotient.exists_rep y
      let sy := Classical.choose (hsucc_ex yD)
      let xy := Classical.choose (hadd_ex xD yD)
      let sxy := Classical.choose (hsucc_ex xy)
      have hA : AddRaw R e U xD.1 sy.1 sxy.1 :=
        ⟨hdomN xD, hdomN sy, hdomN sxy,
          fun G hG => hG.2 xD.1 yD.1 xy.1 sy.1 sxy.1
            ((haddRaw_spec xD yD).2.2.2 G hG) (hsuccRaw_spec yD) (hsuccRaw_spec xy)⟩
      exact (hadd_iff xD sy sxy).mpr ⟨hdomN xD, hdomN sy, hdomN sxy, sxy.1,
        lvlEq_refl hSep hP (hdomN sxy), hA⟩
    -- 5. mul_zero
    · intro x
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      exact (hmul_iff xD eDom eDom).mpr ⟨hdomN xD, inTe_empty hP, inTe_empty hP, e,
        lvlEq_empty hP,
        ⟨hdomN xD, inTe_empty hP, inTe_empty hP, fun _ hG => hG.1 xD.1 (hdomN xD)⟩⟩
    -- 6. mul_succ
    · intro x y
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      obtain ⟨yD, rfl⟩ := Quotient.exists_rep y
      let sy := Classical.choose (hsucc_ex yD)
      let xy := Classical.choose (hmul_ex xD yD)
      let xyx := Classical.choose (hadd_ex xy xD)
      have hM : MulRaw R e U xD.1 sy.1 xyx.1 :=
        ⟨hdomN xD, hdomN sy, hdomN xyx,
          fun G hG => hG.2 xD.1 yD.1 xy.1 sy.1 xyx.1
            ((hmulRaw_spec xD yD).2.2.2 G hG) (hsuccRaw_spec yD) (haddRaw_spec xy xD)⟩
      exact (hmul_iff xD sy xyx).mpr ⟨hdomN xD, hdomN sy, hdomN xyx, xyx.1,
        lvlEq_refl hSep hP (hdomN xyx), hM⟩
    -- 7. ext
    · intro X Y h
      obtain ⟨XD, rfl⟩ := Quotient.exists_rep X
      obtain ⟨YD, rfl⟩ := Quotient.exists_rep Y
      refine (hqS_eq XD YD).mpr fun x hx => ?_
      exact h (qN ⟨x, by simpa [dir1Interp, e, U] using hx⟩)
    -- 8. induction
    · intro X h0 hstep x
      obtain ⟨XD, rfl⟩ := Quotient.exists_rep X
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      have h := tree_ind hSep hP (fMemNS 2 3 0 1)
        (Fin.cons XD.1 (Fin.cons e (Fin.cons U Fin.elim0)))
        (by simpa [Z, memFn, qN, qS, z0, eDom] using h0)
        (fun a b ha hma hab => by
          simp only [evalMem_fMemNS, Fin.cons_zero, fin_cons_one, fin_cons_two,
            fin_cons_three] at hma ⊢
          let aD : domNType := ⟨a, by simpa [dir1Interp, e, U] using ha⟩
          let bD : domNType := ⟨b, by simpa [dir1Interp, e, U] using inTe_succ ha hab⟩
          have hb_eq : succFn (qN aD) = qN bD :=
            (hsucc_iff aD bD).mpr
              ⟨ha, inTe_succ ha hab, b, lvlEq_refl hSep hP (inTe_succ ha hab), hab⟩
          have := hstep (qN aD) hma
          change Z.mem (succFn (qN aD)) (qS XD) at this
          rw [hb_eq] at this
          exact this) xD.1 (hdomN xD)
      simpa [Z, memFn, qN, qS] using h
    -- 9. comprehension
    · intro n k φ ρN ρS
      let rN : Fin n → domNType := fun i => Classical.choose (Quotient.exists_rep (ρN i))
      have hrN : ∀ i, qN (rN i) = ρN i :=
        fun i => Classical.choose_spec (Quotient.exists_rep (ρN i))
      let rS : Fin k → domSType := fun j => Classical.choose (Quotient.exists_rep (ρS j))
      have hrS : ∀ j, qS (rS j) = ρS j :=
        fun j => Classical.choose_spec (Quotient.exists_rep (ρS j))
      let envTail : Fin (n + (k + 2)) → M :=
        Fin.append (fun i => (rN i).1) (Fin.append (fun j => (rS j).1) ρ)
      let ψ : MemFormula (n + (k + 2) + 1) :=
        mfAnd (fInTe (Fin.natAdd n (Fin.natAdd k 0)).succ
            (Fin.natAdd n (Fin.natAdd k 1)).succ 0)
          (mfRename (idxAllN n k) (trZ2 φ))
      obtain ⟨X, hX⟩ := sep_def1 hSep U ψ envTail
      let XD : domSType := ⟨X, by simp [dir1Interp]⟩
      refine ⟨qS XD, fun x => ?_⟩
      obtain ⟨xD, rfl⟩ := Quotient.exists_rep x
      have hX_iff : ∀ y : domNType, R y.1 X ↔ evalZ2 Z φ (Fin.cons (qN y) ρN) ρS := by
        intro y
        refine (hX y.1).trans ?_
        simp only [ψ, envTail, evalMem_and, evalMem_fInTe, evalMem_rename,
          Fin.cons_zero, Fin.cons_succ, Fin.append_right]
        let rN' : Fin (n + 1) → domNType := Fin.cons y rN
        have hcomp : Fin.cons y.1 (Fin.append (fun i => (rN i).1)
              (Fin.append (fun j => (rS j).1) ρ)) ∘ idxAllN n k =
            Fin.append (fun i => (rN' i).1) (Fin.append (fun j => (rS j).1) ρ) := by
          ext i
          cases i using Fin.addCases with
          | left a => cases a using Fin.cases <;> simp [idxAllN, rN', Fin.append_left]
          | right b => simp [idxAllN, Fin.append_right]
        rw [hcomp, htrZ2 φ rN' rS]
        have hcN : (fun i => qN (rN' i)) = Fin.cons (qN y) ρN := by
          ext i; cases i using Fin.cases with
          | zero => rfl
          | succ j => exact hrN j
        have hcS : (fun j => qS (rS j)) = ρS := by ext j; exact hrS j
        rw [hcN, hcS]
        exact ⟨fun h => h.2.2, fun h => ⟨(hdomN y).1, hdomN y, h⟩⟩
      change MemNS R e U xD.1 X ↔ _
      constructor
      · rintro ⟨x', hx'T, hxL, hx'X⟩
        let x'D : domNType := ⟨x', by simpa [dir1Interp, e, U] using hx'T⟩
        have heq : qN xD = qN x'D := (hqN_eq xD x'D).mpr hxL
        change evalZ2 Z φ (Fin.cons (qN xD) ρN) ρS
        rw [heq]
        exact (hX_iff x'D).mp hx'X
      · intro hφ
        exact ⟨xD.1, hdomN xD, lvlEq_refl hSep hP (hdomN xD), (hX_iff xD).mpr hφ⟩

end Dir1Proof

/-! ### Part 4: `Z2Formula` combinators and Peano arithmetic in `ModelsZ2` -/

def z2Neg {n k : ℕ} (φ : Z2Formula n k) : Z2Formula n k := .imp φ .bot
def z2Top {n k : ℕ} : Z2Formula n k := .imp .bot .bot
def z2And {n k : ℕ} (φ ψ : Z2Formula n k) : Z2Formula n k := z2Neg (.imp φ (z2Neg ψ))
def z2Or {n k : ℕ} (φ ψ : Z2Formula n k) : Z2Formula n k := .imp (z2Neg φ) ψ
def z2Iff {n k : ℕ} (φ ψ : Z2Formula n k) : Z2Formula n k := z2And (.imp φ ψ) (.imp ψ φ)
def z2ExN {n k : ℕ} (φ : Z2Formula (n + 1) k) : Z2Formula n k := z2Neg (.allN (z2Neg φ))
def z2ExS {n k : ℕ} (φ : Z2Formula n (k + 1)) : Z2Formula n k := z2Neg (.allS (z2Neg φ))

def z2TermRename : ∀ {n m : ℕ}, (Fin n → Fin m) → Z2Term n → Z2Term m
  | _, _, f, .var i => .var (f i)
  | _, _, _, .zero => .zero
  | _, _, f, .succ t => .succ (z2TermRename f t)
  | _, _, f, .add t₁ t₂ => .add (z2TermRename f t₁) (z2TermRename f t₂)
  | _, _, f, .mul t₁ t₂ => .mul (z2TermRename f t₁) (z2TermRename f t₂)

def z2Rename : ∀ {n n' k k' : ℕ}, (Fin n → Fin n') → (Fin k → Fin k') →
    Z2Formula n k → Z2Formula n' k'
  | _, _, _, _, f, _, .eqN t₁ t₂ => .eqN (z2TermRename f t₁) (z2TermRename f t₂)
  | _, _, _, _, f, g, .mem t X => .mem (z2TermRename f t) (g X)
  | _, _, _, _, _, _, .bot => .bot
  | _, _, _, _, f, g, .imp φ ψ => .imp (z2Rename f g φ) (z2Rename f g ψ)
  | _, _, _, _, f, g, .allN φ => .allN (z2Rename (Fin.cons 0 (fun i => (f i).succ)) g φ)
  | _, _, _, _, f, g, .allS φ => .allS (z2Rename f (Fin.cons 0 (fun j => (g j).succ)) φ)

section Z2Eval

variable (Z : Z2Struct)

@[simp] lemma evalZ2_neg {n k : ℕ} (φ : Z2Formula n k) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2Neg φ) ρN ρS ↔ ¬ evalZ2 Z φ ρN ρS := Iff.rfl

@[simp] lemma evalZ2_top {n k : ℕ} (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2Top (n := n) (k := k)) ρN ρS ↔ True := by
  simp [z2Top, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS]

@[simp] lemma evalZ2_and {n k : ℕ} (φ ψ : Z2Formula n k) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2And φ ψ) ρN ρS ↔ evalZ2 Z φ ρN ρS ∧ evalZ2 Z ψ ρN ρS := by
  simp only [z2And, z2Neg, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
      evalZ2_allS]; tauto

@[simp] lemma evalZ2_or {n k : ℕ} (φ ψ : Z2Formula n k) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2Or φ ψ) ρN ρS ↔ evalZ2 Z φ ρN ρS ∨ evalZ2 Z ψ ρN ρS := by
  simp only [z2Or, z2Neg, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
      evalZ2_allS]; tauto

@[simp] lemma evalZ2_iff {n k : ℕ} (φ ψ : Z2Formula n k) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2Iff φ ψ) ρN ρS ↔ (evalZ2 Z φ ρN ρS ↔ evalZ2 Z ψ ρN ρS) := by
  simp only [z2Iff, evalZ2_and, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
      evalZ2_allS]; tauto

@[simp] lemma evalZ2_exN {n k : ℕ} (φ : Z2Formula (n + 1) k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2ExN φ) ρN ρS ↔ ∃ x : Z.N, evalZ2 Z φ (Fin.cons x ρN) ρS := by
  simp only [z2ExN, z2Neg, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun x hx => hne ⟨x, hx⟩,
    fun ⟨x, hx⟩ h => h x hx⟩

@[simp] lemma evalZ2_exS {n k : ℕ} (φ : Z2Formula n (k + 1))
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2ExS φ) ρN ρS ↔ ∃ X : Z.S, evalZ2 Z φ ρN (Fin.cons X ρS) := by
  simp only [z2ExS, z2Neg, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS]
  exact ⟨fun h => Classical.byContradiction fun hne => h fun X hX => hne ⟨X, hX⟩,
    fun ⟨X, hX⟩ h => h X hX⟩

lemma evalZ2Term_rename {n m : ℕ} (f : Fin n → Fin m) (t : Z2Term n) (ρN : Fin m → Z.N) :
    evalZ2Term Z (z2TermRename f t) ρN = evalZ2Term Z t (ρN ∘ f) := by
  induction t with
  | var i => simp [z2TermRename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
      evalZ2Term_mul]
  | zero => simp [z2TermRename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
      evalZ2Term_mul]
  | succ t ih => simp [z2TermRename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
      evalZ2Term_add, evalZ2Term_mul, ih]
  | add t₁ t₂ ih1 ih2 => simp [z2TermRename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
      evalZ2Term_add, evalZ2Term_mul, ih1, ih2]
  | mul t₁ t₂ ih1 ih2 => simp [z2TermRename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
      evalZ2Term_add, evalZ2Term_mul, ih1, ih2]

lemma evalZ2_rename {n n' k k' : ℕ} (f : Fin n → Fin n') (g : Fin k → Fin k')
    (φ : Z2Formula n k) (ρN : Fin n' → Z.N) (ρS : Fin k' → Z.S) :
    evalZ2 Z (z2Rename f g φ) ρN ρS ↔ evalZ2 Z φ (ρN ∘ f) (ρS ∘ g) := by
  induction φ generalizing n' k' with
  | eqN t₁ t₂ => simp [z2Rename, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
      evalZ2_allS, evalZ2Term_rename]
  | mem t X => simp [z2Rename, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
      evalZ2_allS, evalZ2Term_rename]
  | bot => rfl
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 f g ρN ρS) (ih2 f g ρN ρS)
  | allN φ ih =>
    refine forall_congr' fun x => (ih _ g (Fin.cons x ρN) ρS).trans ?_
    have hfun : Fin.cons x ρN ∘ Fin.cons 0 (fun i => (f i).succ) = Fin.cons x (ρN ∘ f) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hfun]
  | allS φ ih =>
    refine forall_congr' fun X => (ih f _ ρN (Fin.cons X ρS)).trans ?_
    have hfun : Fin.cons X ρS ∘ Fin.cons 0 (fun j => (g j).succ) = Fin.cons X (ρS ∘ g) := by
      ext j; cases j using Fin.cases <;> rfl
    rw [hfun]

end Z2Eval

-- Z2 formula builders for Cantor pairing, slices, and coded membership

def z2IsPair {n k : ℕ} (t₁ t₂ tp : Z2Term n) : Z2Formula n k :=
  .eqN (.add tp tp) (.add (.mul (.add t₁ t₂) (.succ (.add t₁ t₂))) (.add t₂ t₂))

def z2SliceMem {n k : ℕ} (ti tm : Z2Term n) (H : Fin k) : Z2Formula n k :=
  z2ExN (z2And (z2IsPair (z2TermRename Fin.succ ti) (z2TermRename Fin.succ tm) (.var 0))
    (.mem (.var 0) H))

def z2EqS {n k : ℕ} (X Y : Fin k) : Z2Formula n k :=
  .allN (z2Iff (.mem (.var 0) X) (.mem (.var 0) Y))

def z2MemE {n k : ℕ} (X Y : Fin k) : Z2Formula n k :=
  z2ExN (z2And (z2SliceMem (.var 0) .zero Y)
    (.allN (z2Iff (.mem (.var 0) X) (z2SliceMem (.var 1) (.succ (.var 0)) Y))))

def MemE (Z : Z2Struct) (X Y : Z.S) : Prop :=
  ∃ i : Z.N, sliceMem Z i Z.zero Y ∧ ∀ m : Z.N, Z.mem m X ↔ sliceMem Z i (Z.succ m) Y

@[simp] lemma evalZ2_isPair (Z : Z2Struct) {n k : ℕ} (t₁ t₂ tp : Z2Term n)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2IsPair t₁ t₂ tp) ρN ρS ↔
      IsCantorPair Z (evalZ2Term Z t₁ ρN) (evalZ2Term Z t₂ ρN) (evalZ2Term Z tp ρN) := by
  simp [z2IsPair, IsCantorPair, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
      evalZ2_allS, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul]

@[simp] lemma evalZ2_sliceMem (Z : Z2Struct) {n k : ℕ} (ti tm : Z2Term n) (H : Fin k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2SliceMem ti tm H) ρN ρS ↔
      sliceMem Z (evalZ2Term Z ti ρN) (evalZ2Term Z tm ρN) (ρS H) := by
  simp only [z2SliceMem, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_eqN, evalZ2_mem,
      evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var, evalZ2Term_zero,
      evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
    evalZ2Term_rename, sliceMem]
  have hcomp : ∀ x : Z.N, (Fin.cons x ρN ∘ Fin.succ) = ρN := fun _ => by ext i; rfl
  simp [hcomp]

@[simp] lemma evalZ2_eqS (Z : Z2Struct) {n k : ℕ} (X Y : Fin k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2EqS X Y) ρN ρS ↔ ∀ m : Z.N, Z.mem m (ρS X) ↔ Z.mem m (ρS Y) := by
  simp [z2EqS, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
      evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul]

@[simp] lemma evalZ2_memE (Z : Z2Struct) {n k : ℕ} (X Y : Fin k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S) :
    evalZ2 Z (z2MemE X Y) ρN ρS ↔ MemE Z (ρS X) (ρS Y) := by
  simp [z2MemE, MemE, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
      evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul]

/-! ### Peano arithmetic inside any model of `Z₂` -/

section PeanoInZ2

variable {Z : Z2Struct}

lemma z2_ind (hZ : ModelsZ2 Z) {n k : ℕ} (φ : Z2Formula (n + 1) k)
    (ρN : Fin n → Z.N) (ρS : Fin k → Z.S)
    (h0 : evalZ2 Z φ (Fin.cons Z.zero ρN) ρS)
    (hs : ∀ x : Z.N, evalZ2 Z φ (Fin.cons x ρN) ρS → evalZ2 Z φ (Fin.cons (Z.succ x) ρN) ρS) :
    ∀ x : Z.N, evalZ2 Z φ (Fin.cons x ρN) ρS := by
  obtain ⟨X, hX⟩ := hZ.2.2.2.2.2.2.2.2 n k φ ρN ρS
  have hall := hZ.2.2.2.2.2.2.2.1 X ((hX Z.zero).mpr h0)
    (fun x hx => (hX (Z.succ x)).mpr (hs x ((hX x).mp hx)))
  exact fun x => (hX x).mp (hall x)

lemma z2_zero_ne_succ (hZ : ModelsZ2 Z) (x : Z.N) : Z.succ x ≠ Z.zero := hZ.1 x
lemma z2_succ_inj (hZ : ModelsZ2 Z) {x y : Z.N} (h : Z.succ x = Z.succ y) : x = y := hZ.2.1 x y h
lemma z2_add_zero (hZ : ModelsZ2 Z) (x : Z.N) : Z.add x Z.zero = x := hZ.2.2.1 x
lemma z2_add_succ (hZ : ModelsZ2 Z) (x y : Z.N) : Z.add x (Z.succ y) = Z.succ (Z.add x y) :=
  hZ.2.2.2.1 x y
lemma z2_mul_zero (hZ : ModelsZ2 Z) (x : Z.N) : Z.mul x Z.zero = Z.zero := hZ.2.2.2.2.1 x
lemma z2_mul_succ (hZ : ModelsZ2 Z) (x y : Z.N) : Z.mul x (Z.succ y) = Z.add (Z.mul x y) x :=
  hZ.2.2.2.2.2.1 x y
lemma z2_ext (hZ : ModelsZ2 Z) {X Y : Z.S} (h : ∀ x, Z.mem x X ↔ Z.mem x Y) : X = Y :=
  hZ.2.2.2.2.2.2.1 X Y h

lemma z2_zero_add (hZ : ModelsZ2 Z) (x : Z.N) : Z.add Z.zero x = x := by
  have h := z2_ind hZ (.eqN (.add .zero (.var 0)) (.var 0)) Fin.elim0 Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_add_zero hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero] at ha ⊢
      rw [z2_add_succ hZ, ha]) x
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_succ_add (hZ : ModelsZ2 Z) (x y : Z.N) : Z.add (Z.succ x) y = Z.succ (Z.add x y) := by
  have h := z2_ind hZ (.eqN (.add (.succ (.var 1)) (.var 0)) (.succ (.add (.var 1) (.var 0))))
    (Fin.cons x Fin.elim0) Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_add_zero hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one] at ha ⊢
      rw [z2_add_succ hZ, z2_add_succ hZ, ha]) y
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_add_assoc (hZ : ModelsZ2 Z) (x y z : Z.N) :
    Z.add (Z.add x y) z = Z.add x (Z.add y z) := by
  have h := z2_ind hZ
    (.eqN (.add (.add (.var 1) (.var 2)) (.var 0)) (.add (.var 1) (.add (.var 2) (.var 0))))
    (Fin.cons x (Fin.cons y Fin.elim0)) Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_add_zero hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one, fin_cons_two] at ha ⊢
      rw [z2_add_succ hZ, z2_add_succ hZ, z2_add_succ hZ, ha]) z
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_add_comm (hZ : ModelsZ2 Z) (x y : Z.N) : Z.add x y = Z.add y x := by
  have h := z2_ind hZ (.eqN (.add (.var 1) (.var 0)) (.add (.var 0) (.var 1)))
    (Fin.cons x Fin.elim0) Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_add_zero hZ, z2_zero_add hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one] at ha ⊢
      rw [z2_add_succ hZ, z2_succ_add hZ, ha]) y
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_add_right_cancel (hZ : ModelsZ2 Z) {x y z : Z.N} (h : Z.add x z = Z.add y z) : x = y := by
  have h' := z2_ind hZ
    (.imp (.eqN (.add (.var 1) (.var 0)) (.add (.var 2) (.var 0))) (.eqN (.var 1) (.var 2)))
    (Fin.cons x (Fin.cons y Fin.elim0)) Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_add_zero hZ])
    (fun a ha hsucc => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one, fin_cons_two] at ha hsucc ⊢
      rw [z2_add_succ hZ, z2_add_succ hZ] at hsucc
      exact ha (z2_succ_inj hZ hsucc)) z
  simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
      evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
      Fin.cons_zero, fin_cons_one, fin_cons_two] at h'
  exact h' h

lemma z2_add_left_cancel (hZ : ModelsZ2 Z) {x y z : Z.N} (h : Z.add z x = Z.add z y) : x = y := by
  rw [z2_add_comm hZ z x, z2_add_comm hZ z y] at h
  exact z2_add_right_cancel hZ h

lemma z2_zero_mul (hZ : ModelsZ2 Z) (x : Z.N) : Z.mul Z.zero x = Z.zero := by
  have h := z2_ind hZ (.eqN (.mul .zero (.var 0)) .zero) Fin.elim0 Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_mul_zero hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero] at ha ⊢
      rw [z2_mul_succ hZ, ha, z2_add_zero hZ]) x
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_succ_mul (hZ : ModelsZ2 Z) (x y : Z.N) :
    Z.mul (Z.succ x) y = Z.add (Z.mul x y) y := by
  have h := z2_ind hZ
    (.eqN (.mul (.succ (.var 1)) (.var 0)) (.add (.mul (.var 1) (.var 0)) (.var 0)))
    (Fin.cons x Fin.elim0) Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_mul_zero hZ, z2_add_zero hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one] at ha ⊢
      rw [z2_mul_succ hZ, ha, z2_mul_succ hZ, z2_add_succ hZ, z2_add_succ hZ,
        z2_add_assoc hZ, z2_add_comm hZ a x, ← z2_add_assoc hZ]) y
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_mul_add (hZ : ModelsZ2 Z) (x y z : Z.N) :
    Z.mul x (Z.add y z) = Z.add (Z.mul x y) (Z.mul x z) := by
  have h := z2_ind hZ
    (.eqN (.mul (.var 1) (.add (.var 2) (.var 0)))
      (.add (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 0))))
    (Fin.cons x (Fin.cons y Fin.elim0)) Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_add_zero hZ, z2_mul_zero hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one, fin_cons_two] at ha ⊢
      rw [z2_add_succ hZ, z2_mul_succ hZ, ha, z2_mul_succ hZ, z2_add_assoc hZ]) z
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_mul_comm (hZ : ModelsZ2 Z) (x y : Z.N) : Z.mul x y = Z.mul y x := by
  have h := z2_ind hZ (.eqN (.mul (.var 1) (.var 0)) (.mul (.var 0) (.var 1)))
    (Fin.cons x Fin.elim0) Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        z2_mul_zero hZ, z2_zero_mul hZ])
    (fun a ha => by
      simp only [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one] at ha ⊢
      rw [z2_mul_succ hZ, z2_succ_mul hZ, ha]) y
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_add_mul (hZ : ModelsZ2 Z) (x y z : Z.N) :
    Z.mul (Z.add x y) z = Z.add (Z.mul x z) (Z.mul y z) := by
  rw [z2_mul_comm hZ, z2_mul_add hZ, z2_mul_comm hZ z x, z2_mul_comm hZ z y]

lemma z2_zero_or_succ (hZ : ModelsZ2 Z) (x : Z.N) : x = Z.zero ∨ ∃ y : Z.N, x = Z.succ y := by
  have h := z2_ind hZ (z2Or (.eqN (.var 0) .zero) (z2ExN (.eqN (.var 1) (.succ (.var 0)))))
    Fin.elim0 Fin.elim0
    (by simp [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul])
    (fun a _ => by
      simp only [evalZ2_or, evalZ2_exN, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp,
          evalZ2_allN, evalZ2_allS, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
          evalZ2Term_add, evalZ2Term_mul, Fin.cons_zero, fin_cons_one]
      exact Or.inr ⟨a, rfl⟩) x
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

lemma z2_two_mul_cancel (hZ : ModelsZ2 Z) {x y : Z.N} (h : Z.add x x = Z.add y y) : x = y := by
  let φ : Z2Formula 1 0 :=
    .allN (.imp (.eqN (.add (.var 1) (.var 1)) (.add (.var 0) (.var 0))) (.eqN (.var 1) (.var 0)))
  have h' := z2_ind hZ φ Fin.elim0 Fin.elim0
    (by
      simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one]
      intro b hb
      rw [z2_add_zero hZ] at hb
      rcases z2_zero_or_succ hZ b with rfl | ⟨b', rfl⟩
      · rfl
      · rw [z2_add_succ hZ] at hb
        exact absurd hb.symm (z2_zero_ne_succ hZ _))
    (fun a ih => by
      simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one] at ih ⊢
      intro b hb
      rcases z2_zero_or_succ hZ b with rfl | ⟨b', rfl⟩
      · rw [z2_add_zero hZ, z2_add_succ hZ] at hb
        exact absurd hb (z2_zero_ne_succ hZ _)
      · rw [z2_succ_add hZ, z2_add_succ hZ, z2_succ_add hZ, z2_add_succ hZ] at hb
        exact congrArg Z.succ (ih b' (z2_succ_inj hZ (z2_succ_inj hZ hb)))) x
  simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
      evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
      Fin.cons_zero, fin_cons_one] at h'
  exact h' y h

lemma z2_even_ne_odd (hZ : ModelsZ2 Z) (x y : Z.N) : Z.add x x ≠ Z.succ (Z.add y y) := by
  let φ : Z2Formula 1 0 :=
    .allN (z2Neg (.eqN (.add (.var 1) (.var 1)) (.succ (.add (.var 0) (.var 0)))))
  have h := z2_ind hZ φ Fin.elim0 Fin.elim0
    (by
      simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2_neg, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero, fin_cons_one]
      intro b hb
      rw [z2_add_zero hZ] at hb
      exact z2_zero_ne_succ hZ _ hb.symm)
    (fun a ih => by
      simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2_neg, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero, fin_cons_one] at ih ⊢
      intro b hb
      rcases z2_zero_or_succ hZ b with rfl | ⟨b', rfl⟩
      · rw [z2_add_zero hZ, z2_succ_add hZ, z2_add_succ hZ] at hb
        exact z2_zero_ne_succ hZ _ (z2_succ_inj hZ hb)
      · rw [z2_succ_add hZ, z2_add_succ hZ, z2_succ_add hZ, z2_add_succ hZ] at hb
        exact ih b' (z2_succ_inj hZ (z2_succ_inj hZ hb))) x
  simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
      evalZ2_neg, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
      evalZ2Term_mul, Fin.cons_zero, fin_cons_one] at h
  exact h y

lemma z2_even_mul_succ (hZ : ModelsZ2 Z) (s : Z.N) :
    ∃ t : Z.N, Z.add t t = Z.mul s (Z.succ s) := by
  have h := z2_ind hZ (z2ExN (.eqN (.add (.var 0) (.var 0)) (.mul (.var 1) (.succ (.var 1)))))
    Fin.elim0 Fin.elim0
    (by
      simp only [evalZ2_exN, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
          evalZ2_allS, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero, fin_cons_one]
      exact ⟨Z.zero, by rw [z2_add_zero hZ, z2_zero_mul hZ]⟩)
    (fun a ih => by
      simp only [evalZ2_exN, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
          evalZ2_allS, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero, fin_cons_one] at ih ⊢
      obtain ⟨t, ht⟩ := ih
      refine ⟨Z.add t (Z.succ a), ?_⟩
      calc Z.add (Z.add t (Z.succ a)) (Z.add t (Z.succ a))
          = Z.add (Z.add t t) (Z.add (Z.succ a) (Z.succ a)) := by
            rw [z2_add_assoc hZ, ← z2_add_assoc hZ (Z.succ a) t, z2_add_comm hZ (Z.succ a) t,
              z2_add_assoc hZ t (Z.succ a), ← z2_add_assoc hZ]
        _ = Z.add (Z.mul a (Z.succ a)) (Z.add (Z.succ a) (Z.succ a)) := by rw [ht]
        _ = Z.add (Z.add (Z.mul a (Z.succ a)) (Z.succ a)) (Z.succ a) := by rw [z2_add_assoc hZ]
        _ = Z.add (Z.mul (Z.succ a) (Z.succ a)) (Z.succ a) := by rw [← z2_succ_mul hZ]
        _ = Z.mul (Z.succ a) (Z.succ (Z.succ a)) := by rw [← z2_mul_succ hZ]) s
  simpa [evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var,
      evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul] using h

def leN (Z : Z2Struct) (x y : Z.N) : Prop := ∃ d : Z.N, Z.add x d = y
def ltN (Z : Z2Struct) (x y : Z.N) : Prop := ∃ d : Z.N, Z.add x (Z.succ d) = y

lemma ltN_irrefl (hZ : ModelsZ2 Z) {x : Z.N} (h : ltN Z x x) : False := by
  rcases h with ⟨d, hd⟩
  have h0 : Z.add x (Z.succ d) = Z.add x Z.zero := hd.trans (z2_add_zero hZ x).symm
  exact z2_zero_ne_succ hZ d (z2_add_left_cancel hZ h0)

lemma leN_refl (hZ : ModelsZ2 Z) (x : Z.N) : leN Z x x := ⟨Z.zero, z2_add_zero hZ x⟩

lemma leN_trans (hZ : ModelsZ2 Z) {x y z : Z.N} (h1 : leN Z x y) (h2 : leN Z y z) :
    leN Z x z := by
  rcases h1 with ⟨d1, rfl⟩; rcases h2 with ⟨d2, rfl⟩
  exact ⟨Z.add d1 d2, (z2_add_assoc hZ x d1 d2).symm⟩

lemma ltN_of_leN_of_ltN (hZ : ModelsZ2 Z) {x y z : Z.N} (h1 : leN Z x y) (h2 : ltN Z y z) :
    ltN Z x z := by
  rcases h1 with ⟨d1, rfl⟩; rcases h2 with ⟨d2, rfl⟩
  exact ⟨Z.add d1 d2, by rw [← z2_add_succ hZ, ← z2_add_assoc hZ]⟩

lemma ltN_of_ltN_of_leN (hZ : ModelsZ2 Z) {x y z : Z.N} (h1 : ltN Z x y) (h2 : leN Z y z) :
    ltN Z x z := by
  rcases h1 with ⟨d1, rfl⟩; rcases h2 with ⟨d2, rfl⟩
  exact ⟨Z.add d1 d2, by rw [← z2_succ_add hZ, ← z2_add_assoc hZ]⟩

lemma leN_total_lt (hZ : ModelsZ2 Z) (x y : Z.N) : ltN Z x y ∨ x = y ∨ ltN Z y x := by
  let φ : Z2Formula 1 0 :=
    .allN (z2Or (z2ExN (.eqN (.add (.var 2) (.succ (.var 0))) (.var 1)))
      (z2Or (.eqN (.var 1) (.var 0))
        (z2ExN (.eqN (.add (.var 1) (.succ (.var 0))) (.var 2)))))
  have h := z2_ind hZ φ Fin.elim0 Fin.elim0
    (by
      simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2_or, evalZ2_exN, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero,
        fin_cons_one, fin_cons_two]
      intro b
      rcases z2_zero_or_succ hZ b with rfl | ⟨b', rfl⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨b', z2_zero_add hZ _⟩)
    (fun a ih => by
      simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
          evalZ2_or, evalZ2_exN, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero,
        fin_cons_one, fin_cons_two] at ih ⊢
      intro b
      rcases z2_zero_or_succ hZ b with rfl | ⟨b', rfl⟩
      · exact Or.inr (Or.inr ⟨a, z2_zero_add hZ _⟩)
      · rcases ih b' with ⟨d, hd⟩ | rfl | ⟨d, hd⟩
        · exact Or.inl ⟨d, by rw [z2_succ_add hZ, hd]⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨d, by rw [z2_succ_add hZ, hd]⟩)) x
  simp only [φ, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
      evalZ2_or, evalZ2_exN, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
      evalZ2Term_mul, Fin.cons_zero,
    fin_cons_one, fin_cons_two] at h
  exact h y

lemma leN_total (hZ : ModelsZ2 Z) (x y : Z.N) : leN Z x y ∨ leN Z y x := by
  rcases leN_total_lt hZ x y with ⟨d, hd⟩ | rfl | ⟨d, hd⟩
  · exact Or.inl ⟨Z.succ d, hd⟩
  · exact Or.inl (leN_refl hZ x)
  · exact Or.inr ⟨Z.succ d, hd⟩

lemma cantorPair_exists (hZ : ModelsZ2 Z) (x y : Z.N) : ∃ p : Z.N, IsCantorPair Z x y p := by
  obtain ⟨t, ht⟩ := z2_even_mul_succ hZ (Z.add x y)
  refine ⟨Z.add t y, ?_⟩
  show Z.add (Z.add t y) (Z.add t y) = _
  calc Z.add (Z.add t y) (Z.add t y)
      = Z.add (Z.add t t) (Z.add y y) := by
        rw [z2_add_assoc hZ, ← z2_add_assoc hZ y t, z2_add_comm hZ y t,
          z2_add_assoc hZ t y, ← z2_add_assoc hZ]
    _ = Z.add (Z.mul (Z.add x y) (Z.succ (Z.add x y))) (Z.add y y) := by rw [ht]

lemma cantorPair_unique (hZ : ModelsZ2 Z) {x y p₁ p₂ : Z.N}
    (h1 : IsCantorPair Z x y p₁) (h2 : IsCantorPair Z x y p₂) : p₁ = p₂ :=
  z2_two_mul_cancel hZ (h1.trans h2.symm)

lemma cantorPair_sum_lt_aux (hZ : ModelsZ2 Z) {s₁ s₂ y₁ y₂ : Z.N}
    (hy1 : leN Z y₁ s₁) (hlt : ltN Z s₁ s₂) :
    ltN Z (Z.add (Z.mul s₁ (Z.succ s₁)) (Z.add y₁ y₁))
      (Z.add (Z.mul s₂ (Z.succ s₂)) (Z.add y₂ y₂)) := by
  rcases hy1 with ⟨x₁, hx₁⟩
  rcases hlt with ⟨d, rfl⟩
  have hstep1 : ltN Z (Z.add (Z.mul s₁ (Z.succ s₁)) (Z.add y₁ y₁))
      (Z.mul (Z.succ s₁) (Z.succ (Z.succ s₁))) := by
    have hle1 : leN Z (Z.add (Z.mul s₁ (Z.succ s₁)) (Z.add y₁ y₁))
        (Z.add (Z.mul s₁ (Z.succ s₁)) (Z.add s₁ s₁)) := by
      refine ⟨Z.add x₁ x₁, ?_⟩
      rw [z2_add_assoc hZ]
      congr 1
      rw [← hx₁, z2_add_assoc hZ, ← z2_add_assoc hZ y₁ x₁, z2_add_comm hZ y₁ x₁,
        z2_add_assoc hZ x₁ y₁, ← z2_add_assoc hZ, z2_add_comm hZ x₁ y₁]
    have hlt2 : ltN Z (Z.add (Z.mul s₁ (Z.succ s₁)) (Z.add s₁ s₁))
        (Z.mul (Z.succ s₁) (Z.succ (Z.succ s₁))) := by
      refine ⟨Z.succ Z.zero, ?_⟩
      calc Z.add (Z.add (Z.mul s₁ (Z.succ s₁)) (Z.add s₁ s₁)) (Z.succ (Z.succ Z.zero))
          = Z.add (Z.add (Z.mul s₁ (Z.succ s₁)) (Z.succ s₁)) (Z.succ s₁) := by
            rw [z2_add_succ hZ, z2_add_succ hZ, z2_add_zero hZ, z2_add_succ hZ,
              z2_add_succ hZ, z2_succ_add hZ, z2_add_assoc hZ]
        _ = Z.add (Z.mul (Z.succ s₁) (Z.succ s₁)) (Z.succ s₁) := by rw [← z2_succ_mul hZ]
        _ = Z.mul (Z.succ s₁) (Z.succ (Z.succ s₁)) := by rw [← z2_mul_succ hZ]
    exact ltN_of_leN_of_ltN hZ hle1 hlt2
  have hstep2 : leN Z (Z.mul (Z.succ s₁) (Z.succ (Z.succ s₁)))
      (Z.mul (Z.add s₁ (Z.succ d)) (Z.succ (Z.add s₁ (Z.succ d)))) := by
    have hsd : Z.add s₁ (Z.succ d) = Z.add (Z.succ s₁) d := by
      rw [z2_add_succ hZ, z2_succ_add hZ]
    rw [hsd]
    refine ⟨Z.add (Z.mul (Z.succ s₁) d) (Z.mul d (Z.succ (Z.add (Z.succ s₁) d))), ?_⟩
    calc Z.add (Z.mul (Z.succ s₁) (Z.succ (Z.succ s₁)))
          (Z.add (Z.mul (Z.succ s₁) d) (Z.mul d (Z.succ (Z.add (Z.succ s₁) d))))
        = Z.add (Z.add (Z.mul (Z.succ s₁) (Z.succ (Z.succ s₁))) (Z.mul (Z.succ s₁) d))
            (Z.mul d (Z.succ (Z.add (Z.succ s₁) d))) := by rw [← z2_add_assoc hZ]
      _ = Z.add (Z.mul (Z.succ s₁) (Z.add (Z.succ (Z.succ s₁)) d))
            (Z.mul d (Z.succ (Z.add (Z.succ s₁) d))) := by rw [← z2_mul_add hZ]
      _ = Z.add (Z.mul (Z.succ s₁) (Z.succ (Z.add (Z.succ s₁) d)))
            (Z.mul d (Z.succ (Z.add (Z.succ s₁) d))) := by rw [z2_succ_add hZ]
      _ = Z.mul (Z.add (Z.succ s₁) d) (Z.succ (Z.add (Z.succ s₁) d)) := by rw [← z2_add_mul hZ]
  have hstep3 : leN Z (Z.mul (Z.add s₁ (Z.succ d)) (Z.succ (Z.add s₁ (Z.succ d))))
      (Z.add (Z.mul (Z.add s₁ (Z.succ d)) (Z.succ (Z.add s₁ (Z.succ d)))) (Z.add y₂ y₂)) :=
    ⟨Z.add y₂ y₂, rfl⟩
  exact ltN_of_ltN_of_leN hZ hstep1 (leN_trans hZ hstep2 hstep3)

lemma cantorPair_inj (hZ : ModelsZ2 Z) {x₁ y₁ x₂ y₂ p : Z.N}
    (h1 : IsCantorPair Z x₁ y₁ p) (h2 : IsCantorPair Z x₂ y₂ p) : x₁ = x₂ ∧ y₁ = y₂ := by
  have heq : Z.add (Z.mul (Z.add x₁ y₁) (Z.succ (Z.add x₁ y₁))) (Z.add y₁ y₁) =
      Z.add (Z.mul (Z.add x₂ y₂) (Z.succ (Z.add x₂ y₂))) (Z.add y₂ y₂) := h1.symm.trans h2
  have hs : Z.add x₁ y₁ = Z.add x₂ y₂ := by
    rcases leN_total_lt hZ (Z.add x₁ y₁) (Z.add x₂ y₂) with hlt | h | hgt
    · have hbad := cantorPair_sum_lt_aux hZ (y₁ := y₁) (y₂ := y₂) ⟨x₁, z2_add_comm hZ y₁ x₁⟩ hlt
      rw [heq] at hbad
      exact absurd hbad (ltN_irrefl hZ)
    · exact h
    · have hbad := cantorPair_sum_lt_aux hZ (y₁ := y₂) (y₂ := y₁) ⟨x₂, z2_add_comm hZ y₂ x₂⟩ hgt
      rw [← heq] at hbad
      exact absurd hbad (ltN_irrefl hZ)
  rw [hs] at heq
  have hy : y₁ = y₂ := z2_two_mul_cancel hZ (z2_add_left_cancel hZ heq)
  subst hy
  exact ⟨z2_add_right_cancel hZ hs, rfl⟩

lemma exists_max_fin (hZ : ModelsZ2 Z) :
    ∀ (m : ℕ) (f : Fin m → Z.N), ∃ I : Z.N, ∀ r : Fin m, leN Z (f r) I
  | 0, _ => ⟨Z.zero, fun r => r.elim0⟩
  | m + 1, f => by
    obtain ⟨I', hI'⟩ := exists_max_fin hZ m (fun i => f i.succ)
    rcases leN_total hZ (f 0) I' with h | h
    · refine ⟨I', fun r => ?_⟩
      cases r using Fin.cases with
      | zero => exact h
      | succ j => exact hI' j
    · refine ⟨f 0, fun r => ?_⟩
      cases r using Fin.cases with
      | zero => exact leN_refl hZ _
      | succ j => exact leN_trans hZ (hI' j) h

end PeanoInZ2

/-! ### Part 5: Tuple coding, `HasAC`, interleaving, Separation, and Reflection -/

section Dir2Proof

variable {Z : Z2Struct}

lemma exists_emptyS (hZ : ModelsZ2 Z) : ∃ E : Z.S, ∀ m : Z.N, ¬ Z.mem m E := by
  obtain ⟨E, hE⟩ := hZ.2.2.2.2.2.2.2.2 0 0 .bot Fin.elim0 Fin.elim0
  exact ⟨E, fun m hm => (hE m).mp hm⟩

lemma exists_slice (hZ : ModelsZ2 Z) (H : Z.S) (i : Z.N) :
    ∃ X : Z.S, ∀ m : Z.N, Z.mem m X ↔ sliceMem Z i m H := by
  obtain ⟨X, hX⟩ := hZ.2.2.2.2.2.2.2.2 1 1 (z2SliceMem (.var 1) (.var 0) 0)
    (Fin.cons i Fin.elim0) (Fin.cons H Fin.elim0)
  exact ⟨X, fun m => by simpa [evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
      evalZ2Term_mul] using hX m⟩

lemma exists_entry (hZ : ModelsZ2 Z) (H : Z.S) (i : Z.N) :
    ∃ X : Z.S, ∀ m : Z.N, Z.mem m X ↔ sliceMem Z i (Z.succ m) H := by
  obtain ⟨X, hX⟩ := hZ.2.2.2.2.2.2.2.2 1 1 (z2SliceMem (.var 1) (.succ (.var 0)) 0)
    (Fin.cons i Fin.elim0) (Fin.cons H Fin.elim0)
  exact ⟨X, fun m => by simpa [evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
      evalZ2Term_mul] using hX m⟩

lemma hasAC_of_hasDC (hZ : ModelsZ2 Z) (hDC : HasDC Z)
    {n k : ℕ} (ψ : Z2Formula (n + 1) (k + 1)) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S)
    (h : ∀ i : Z.N, ∃ Y : Z.S, evalZ2 Z ψ (Fin.cons i ρN) (Fin.cons Y ρS)) :
    ∃ W : Z.S, ∀ i : Z.N, ∃ Y : Z.S,
      (∀ m : Z.N, sliceMem Z i m W ↔ Z.mem m Y) ∧
      evalZ2 Z ψ (Fin.cons i ρN) (Fin.cons Y ρS) := by
  obtain ⟨E, _⟩ := exists_emptyS hZ
  let φ : Z2Formula (n + 1) (k + 2) := z2Rename id (Fin.succAbove 1) ψ
  have hφ : ∀ (i : Z.N) (X : Z.S),
      ∃ Y : Z.S, evalZ2 Z φ (Fin.cons i ρN) (Fin.cons Y (Fin.cons X ρS)) := by
    intro i X
    obtain ⟨Y, hY⟩ := h i
    refine ⟨Y, ?_⟩
    rw [evalZ2_rename]
    have hg : (Fin.cons Y (Fin.cons X ρS) : Fin (k + 2) → Z.S) ∘ Fin.succAbove 1 =
        Fin.cons Y ρS := by
      ext j; cases j using Fin.cases <;> simp [Fin.succAbove]
    rw [hg]
    exact hY
  obtain ⟨H, _, hHstep⟩ := hDC n k φ ρN ρS E hφ
  let wForm : Z2Formula 1 1 :=
    z2ExN (z2ExN (z2And (z2IsPair (.var 1) (.var 0) (.var 2))
      (z2SliceMem (.succ (.var 1)) (.var 0) 0)))
  obtain ⟨W, hW⟩ := hZ.2.2.2.2.2.2.2.2 0 1 wForm Fin.elim0 (Fin.cons H Fin.elim0)
  have hW_slice : ∀ i m : Z.N, sliceMem Z i m W ↔ sliceMem Z (Z.succ i) m H := by
    intro i m
    constructor
    · rintro ⟨p, hip, hpW⟩
      have hp := (hW p).mp hpW
      simp only [wForm, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem, evalZ2Term_var,
          evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two] at hp
      rcases hp with ⟨i', m', hi'm', hsm⟩
      obtain ⟨rfl, rfl⟩ := cantorPair_inj hZ hip hi'm'
      exact hsm
    · intro hsm
      obtain ⟨p, hip⟩ := cantorPair_exists hZ i m
      refine ⟨p, hip, (hW p).mpr ?_⟩
      simp only [wForm, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem, evalZ2Term_var,
          evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two]
      exact ⟨i, m, hip, hsm⟩
  refine ⟨W, fun i => ?_⟩
  obtain ⟨X, Y, _, hHY, hstep⟩ := hHstep i
  rw [evalZ2_rename] at hstep
  have hg : (Fin.cons Y (Fin.cons X ρS) : Fin (k + 2) → Z.S) ∘ Fin.succAbove 1 =
      Fin.cons Y ρS := by
    ext j; cases j using Fin.cases <;> simp [Fin.succAbove]
  rw [hg] at hstep
  exact ⟨Y, fun m => (hW_slice i m).trans (hHY m), hstep⟩

lemma exists_interleave (hZ : ModelsZ2 Z) (H W : Z.S) :
    ∃ H' : Z.S,
      (∀ X : Z.S, MemE Z X H → MemE Z X H') ∧
      (∀ (i : Z.N) (X : Z.S), (∀ m : Z.N, sliceMem Z i m W ↔ Z.mem m X) → MemE Z X H') := by
  let f1 : Z2Formula 1 2 :=
    z2ExN (z2And (z2IsPair (.add (.var 0) (.var 0)) .zero (.var 1))
      (z2SliceMem (.var 0) .zero 0))
  let f2 : Z2Formula 1 2 :=
    z2ExN (z2ExN (z2And (z2IsPair (.add (.var 1) (.var 1)) (.succ (.var 0)) (.var 2))
      (z2SliceMem (.var 1) (.succ (.var 0)) 0)))
  let f3 : Z2Formula 1 2 :=
    z2ExN (z2IsPair (.succ (.add (.var 0) (.var 0))) .zero (.var 1))
  let f4 : Z2Formula 1 2 :=
    z2ExN (z2ExN (z2And (z2IsPair (.succ (.add (.var 1) (.var 1))) (.succ (.var 0)) (.var 2))
      (z2SliceMem (.var 1) (.var 0) 1)))
  obtain ⟨H', hH'⟩ := hZ.2.2.2.2.2.2.2.2 0 2 (z2Or (z2Or f1 f2) (z2Or f3 f4))
    Fin.elim0 (Fin.cons H (Fin.cons W Fin.elim0))
  have hEven0 : ∀ i : Z.N, sliceMem Z (Z.add i i) Z.zero H' ↔ sliceMem Z i Z.zero H := by
    intro i
    constructor
    · rintro ⟨p, hp, hpH'⟩
      have h := (hH' p).mp hpH'
      simp only [f1, f2, f3, f4, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair,
        evalZ2_sliceMem, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
            evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two] at h
      rcases h with (⟨j, hj, hsh⟩ | ⟨j, m, hjm, _⟩) | (⟨j, hj⟩ | ⟨j, m, hjm, _⟩)
      · obtain ⟨hij, _⟩ := cantorPair_inj hZ hp hj
        rw [z2_two_mul_cancel hZ hij]; exact hsh
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hjm
        exact absurd h0.symm (z2_zero_ne_succ hZ m)
      · obtain ⟨hij, _⟩ := cantorPair_inj hZ hp hj
        exact absurd hij (z2_even_ne_odd hZ i j)
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hjm
        exact absurd h0.symm (z2_zero_ne_succ hZ m)
    · intro hsh
      obtain ⟨p, hp⟩ := cantorPair_exists hZ (Z.add i i) Z.zero
      refine ⟨p, hp, (hH' p).mpr ?_⟩
      simp only [f1, f2, f3, f4, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair,
        evalZ2_sliceMem, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
            evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two]
      exact Or.inl (Or.inl ⟨i, hp, hsh⟩)
  have hEvenS : ∀ i m : Z.N,
      sliceMem Z (Z.add i i) (Z.succ m) H' ↔ sliceMem Z i (Z.succ m) H := by
    intro i m
    constructor
    · rintro ⟨p, hp, hpH'⟩
      have h := (hH' p).mp hpH'
      simp only [f1, f2, f3, f4, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair,
        evalZ2_sliceMem, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
            evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two] at h
      rcases h with (⟨j, hj, _⟩ | ⟨j, m', hjm, hsh⟩) | (⟨j, hj⟩ | ⟨j, m', hjm, _⟩)
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hj
        exact absurd h0 (z2_zero_ne_succ hZ m)
      · obtain ⟨hij, hmm⟩ := cantorPair_inj hZ hp hjm
        rw [z2_two_mul_cancel hZ hij, z2_succ_inj hZ hmm]; exact hsh
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hj
        exact absurd h0 (z2_zero_ne_succ hZ m)
      · obtain ⟨hij, _⟩ := cantorPair_inj hZ hp hjm
        exact absurd hij (z2_even_ne_odd hZ i j)
    · intro hsh
      obtain ⟨p, hp⟩ := cantorPair_exists hZ (Z.add i i) (Z.succ m)
      refine ⟨p, hp, (hH' p).mpr ?_⟩
      simp only [f1, f2, f3, f4, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair,
        evalZ2_sliceMem, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
            evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two]
      exact Or.inl (Or.inr ⟨i, m, hp, hsh⟩)
  have hOdd0 : ∀ i : Z.N, sliceMem Z (Z.succ (Z.add i i)) Z.zero H' := by
    intro i
    obtain ⟨p, hp⟩ := cantorPair_exists hZ (Z.succ (Z.add i i)) Z.zero
    refine ⟨p, hp, (hH' p).mpr ?_⟩
    simp only [f1, f2, f3, f4, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair,
      evalZ2_sliceMem, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two]
    exact Or.inr (Or.inl ⟨i, hp⟩)
  have hOddS : ∀ i m : Z.N,
      sliceMem Z (Z.succ (Z.add i i)) (Z.succ m) H' ↔ sliceMem Z i m W := by
    intro i m
    constructor
    · rintro ⟨p, hp, hpH'⟩
      have h := (hH' p).mp hpH'
      simp only [f1, f2, f3, f4, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair,
        evalZ2_sliceMem, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
            evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two] at h
      rcases h with (⟨j, hj, _⟩ | ⟨j, m', hjm, _⟩) | (⟨j, hj⟩ | ⟨j, m', hjm, hsw⟩)
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hj
        exact absurd h0 (z2_zero_ne_succ hZ m)
      · obtain ⟨hij, _⟩ := cantorPair_inj hZ hp hjm
        exact absurd hij.symm (z2_even_ne_odd hZ j i)
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hj
        exact absurd h0 (z2_zero_ne_succ hZ m)
      · obtain ⟨hij, hmm⟩ := cantorPair_inj hZ hp hjm
        rw [z2_two_mul_cancel hZ (z2_succ_inj hZ hij), z2_succ_inj hZ hmm]; exact hsw
    · intro hsw
      obtain ⟨p, hp⟩ := cantorPair_exists hZ (Z.succ (Z.add i i)) (Z.succ m)
      refine ⟨p, hp, (hH' p).mpr ?_⟩
      simp only [f1, f2, f3, f4, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair,
        evalZ2_sliceMem, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
            evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two]
      exact Or.inr (Or.inr ⟨i, m, hp, hsw⟩)
  refine ⟨H', fun X ⟨i, hi0, him⟩ => ⟨Z.add i i, (hEven0 i).mpr hi0,
      fun m => (him m).trans (hEvenS i m).symm⟩,
    fun i X hX => ⟨Z.succ (Z.add i i), hOdd0 i,
      fun m => (hX m).symm.trans (hOddS i m).symm⟩⟩

lemma exists_encodeFin (hZ : ModelsZ2 Z) :
    ∀ {n : ℕ} (ρ : Fin n → Z.S), ∃ H₀ : Z.S, ∀ r : Fin n, MemE Z (ρ r) H₀
  | 0, _ => by
    obtain ⟨E, _⟩ := exists_emptyS hZ
    exact ⟨E, fun r => r.elim0⟩
  | n + 1, ρ => by
    obtain ⟨Ht, hHt⟩ := exists_encodeFin hZ (fun i => ρ i.succ)
    let wForm : Z2Formula 1 1 :=
      z2ExN (z2And (z2IsPair .zero (.var 0) (.var 1)) (.mem (.var 0) 0))
    obtain ⟨W, hW⟩ := hZ.2.2.2.2.2.2.2.2 0 1 wForm Fin.elim0 (Fin.cons (ρ 0) Fin.elim0)
    have hW0 : ∀ m : Z.N, sliceMem Z Z.zero m W ↔ Z.mem m (ρ 0) := by
      intro m
      constructor
      · rintro ⟨p, hp, hpW⟩
        have h := (hW p).mp hpW
        simp only [wForm, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_eqN, evalZ2_mem,
            evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var, evalZ2Term_zero,
            evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one] at h
        rcases h with ⟨m', hm', hmem⟩
        obtain ⟨_, rfl⟩ := cantorPair_inj hZ hp hm'
        exact hmem
      · intro hmem
        obtain ⟨p, hp⟩ := cantorPair_exists hZ Z.zero m
        refine ⟨p, hp, (hW p).mpr ?_⟩
        simp only [wForm, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_eqN, evalZ2_mem,
            evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var, evalZ2Term_zero,
            evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
          Fin.cons_zero, fin_cons_one]
        exact ⟨m, hp, hmem⟩
    obtain ⟨H', h1, h2⟩ := exists_interleave hZ Ht W
    refine ⟨H', fun r => ?_⟩
    cases r using Fin.cases with
    | zero => exact h2 Z.zero (ρ 0) hW0
    | succ j => exact h1 (ρ j.succ) (hHt j)

-- Translation `MemFormula → Z2Formula`

def trMem : ∀ {n : ℕ}, MemFormula n → Z2Formula 0 n
  | _, .eq i j => z2EqS i j
  | _, .mem i j => z2MemE i j
  | _, .bot => .bot
  | _, .imp φ ψ => .imp (trMem φ) (trMem ψ)
  | _, .all φ => .allS (trMem φ)

lemma evalZ2_trMem (hZ : ModelsZ2 Z) {n : ℕ} (φ : MemFormula n) (ρ : Fin n → Z.S) :
    evalZ2 Z (trMem φ) Fin.elim0 ρ ↔ evalMem (MemE Z) φ ρ := by
  induction φ with
  | eq i j =>
    simp only [trMem, evalZ2_eqS, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
    exact ⟨fun h => z2_ext hZ h, fun h m => by rw [h]⟩
  | mem i j => simp [trMem, evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
  | bot => rfl
  | imp φ ψ ih1 ih2 => exact imp_congr (ih1 ρ) (ih2 ρ)
  | all φ ih => exact forall_congr' fun X => ih (Fin.cons X ρ)

lemma hasSeparation_memE (hZ : ModelsZ2 Z) : HasSeparation (MemE Z) := by
  intro n φ A ρ
  let ψ : Z2Formula 1 (n + 1) :=
    z2Or
      (z2ExN (z2And (z2IsPair (.var 0) .zero (.var 1))
        (z2And (z2SliceMem (.var 0) .zero 0)
          (z2ExS (z2And
            (.allN (z2Iff (.mem (.var 0) 0) (z2SliceMem (.var 1) (.succ (.var 0)) 1)))
            (z2Rename Fin.elim0 id (trMem φ)))))))
      (z2ExN (z2ExN (z2And (z2IsPair (.var 1) (.succ (.var 0)) (.var 2))
        (z2SliceMem (.var 1) (.succ (.var 0)) 0))))
  obtain ⟨U, hU⟩ := hZ.2.2.2.2.2.2.2.2 0 (n + 1) ψ Fin.elim0 (Fin.cons A ρ)
  have hU0 : ∀ i : Z.N, sliceMem Z i Z.zero U ↔
      sliceMem Z i Z.zero A ∧
        ∃ X : Z.S, (∀ m, Z.mem m X ↔ sliceMem Z i (Z.succ m) A) ∧
          evalMem (MemE Z) φ (Fin.cons X (Fin.cons A ρ)) := by
    intro i
    constructor
    · rintro ⟨p, hp, hpU⟩
      have h := (hU p).mp hpU
      simp only [ψ, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem,
        evalZ2_exS, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
            evalZ2_iff, evalZ2_rename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
            evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two] at h
      rcases h with ⟨j, hj, hj0, X, hXm, hφ⟩ | ⟨j, m, hjm, _⟩
      · obtain ⟨rfl, _⟩ := cantorPair_inj hZ hp hj
        refine ⟨hj0, X, hXm, (evalZ2_trMem hZ φ _).mp ?_⟩
        rwa [Subsingleton.elim (Fin.cons i (Fin.cons p Fin.elim0) ∘ Fin.elim0) Fin.elim0] at hφ
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hjm
        exact absurd h0.symm (z2_zero_ne_succ hZ m)
    · rintro ⟨hi0, X, hXm, hφ⟩
      obtain ⟨p, hp⟩ := cantorPair_exists hZ i Z.zero
      refine ⟨p, hp, (hU p).mpr ?_⟩
      simp only [ψ, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem,
        evalZ2_exS, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
            evalZ2_iff, evalZ2_rename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
            evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two]
      refine Or.inl ⟨i, hp, hi0, X, hXm, ?_⟩
      have hφ' := (evalZ2_trMem hZ φ (Fin.cons X (Fin.cons A ρ))).mpr hφ
      rwa [Subsingleton.elim (Fin.cons i (Fin.cons p Fin.elim0) ∘ Fin.elim0) Fin.elim0]
  have hUS : ∀ i m : Z.N, sliceMem Z i (Z.succ m) U ↔ sliceMem Z i (Z.succ m) A := by
    intro i m
    constructor
    · rintro ⟨p, hp, hpU⟩
      have h := (hU p).mp hpU
      simp only [ψ, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem,
        evalZ2_exS, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
            evalZ2_iff, evalZ2_rename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
            evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two] at h
      rcases h with ⟨j, hj, _⟩ | ⟨j, m', hjm, hsa⟩
      · obtain ⟨_, h0⟩ := cantorPair_inj hZ hp hj
        exact absurd h0 (z2_zero_ne_succ hZ m)
      · obtain ⟨rfl, hmm⟩ := cantorPair_inj hZ hp hjm
        rw [z2_succ_inj hZ hmm]; exact hsa
    · intro hsa
      obtain ⟨p, hp⟩ := cantorPair_exists hZ i (Z.succ m)
      refine ⟨p, hp, (hU p).mpr ?_⟩
      simp only [ψ, evalZ2_or, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem,
        evalZ2_exS, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
            evalZ2_iff, evalZ2_rename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
            evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two]
      exact Or.inr ⟨i, m, hp, hsa⟩
  refine ⟨U, fun X => ?_⟩
  constructor
  · rintro ⟨i, hi0U, himU⟩
    obtain ⟨hi0A, X', hX'm, hφ⟩ := (hU0 i).mp hi0U
    have hXX' : X = X' := z2_ext hZ fun m => (himU m).trans ((hUS i m).trans (hX'm m).symm)
    subst hXX'
    exact ⟨⟨i, hi0A, fun m => (himU m).trans (hUS i m)⟩, hφ⟩
  · rintro ⟨⟨i, hi0A, himA⟩, hφ⟩
    exact ⟨i, (hU0 i).mpr ⟨hi0A, X, himA, hφ⟩, fun m => (himA m).trans (hUS i m).symm⟩

-- Iterated Cantor pairing for `m`-tuples of `Z.N`

def IsTuple (Z : Z2Struct) : ∀ (m : ℕ), (Fin m → Z.N) → Z.N → Prop
  | 0, _, t => t = Z.zero
  | m + 1, f, t => ∃ t' : Z.N, IsTuple Z m (fun i => f i.succ) t' ∧ IsCantorPair Z (f 0) t' t

lemma isTuple_exists (hZ : ModelsZ2 Z) :
    ∀ (m : ℕ) (f : Fin m → Z.N), ∃ t : Z.N, IsTuple Z m f t
  | 0, _ => ⟨Z.zero, rfl⟩
  | m + 1, f => by
    obtain ⟨t', ht'⟩ := isTuple_exists hZ m (fun i => f i.succ)
    obtain ⟨t, ht⟩ := cantorPair_exists hZ (f 0) t'
    exact ⟨t, t', ht', ht⟩

lemma isTuple_inj (hZ : ModelsZ2 Z) :
    ∀ {m : ℕ} {f g : Fin m → Z.N} {t : Z.N},
      IsTuple Z m f t → IsTuple Z m g t → f = g
  | 0, _, _, _, _, _ => by ext i; exact i.elim0
  | m + 1, f, g, t, ⟨t1, h1, hp1⟩, ⟨t2, h2, hp2⟩ => by
    obtain ⟨h0, ht⟩ := cantorPair_inj hZ hp1 hp2
    subst ht
    have htail := isTuple_inj hZ h1 h2
    ext i
    cases i using Fin.cases with
    | zero => exact h0
    | succ j => exact congrFun htail j

def z2IsTuple : ∀ {n k : ℕ} (m : ℕ), (Fin m → Z2Term n) → Z2Term n → Z2Formula n k
  | _, _, 0, _, t => .eqN t .zero
  | _, _, m + 1, f, t =>
    z2ExN (z2And
      (z2IsTuple m (fun i => z2TermRename Fin.succ (f i.succ)) (.var 0))
      (z2IsPair (z2TermRename Fin.succ (f 0)) (.var 0) (z2TermRename Fin.succ t)))

lemma evalZ2_isTuple (Z : Z2Struct) :
    ∀ {n k : ℕ} (m : ℕ) (f : Fin m → Z2Term n) (t : Z2Term n)
      (ρN : Fin n → Z.N) (ρS : Fin k → Z.S),
      evalZ2 Z (z2IsTuple m f t) ρN ρS ↔
        IsTuple Z m (fun i => evalZ2Term Z (f i) ρN) (evalZ2Term Z t ρN)
  | _, _, 0, _, _, _, _ => by simp [z2IsTuple, IsTuple, evalZ2_eqN, evalZ2_mem, evalZ2_bot,
      evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ,
      evalZ2Term_add, evalZ2Term_mul]
  | _, _, m + 1, f, t, ρN, ρS => by
    simp only [z2IsTuple, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2Term_var, evalZ2Term_zero,
        evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul, evalZ2Term_rename,
      IsTuple]
    have hcomp : ∀ x : Z.N, (Fin.cons x ρN ∘ Fin.succ) = ρN := fun _ => by ext i; rfl
    refine exists_congr fun t' => and_congr ?_ (by simp [hcomp])
    rw [evalZ2_isTuple Z m _ (.var 0) (Fin.cons t' ρN) ρS]
    simp [evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        evalZ2Term_rename, hcomp]

-- Clean vector-quantifier helpers (`consVec`, `idxLeft`, `idxRight`) with zero `Fin.cast`

def consVec {α : Type*} : ∀ {m n : ℕ}, (Fin m → α) → (Fin n → α) → Fin (n + m) → α
  | 0, _, _, ρ => ρ
  | _ + 1, _, f, ρ => Fin.cons (f 0) (consVec (fun i => f i.succ) ρ)

def idxLeft (n : ℕ) : ∀ {m : ℕ}, Fin m → Fin (n + m)
  | 0, r => r.elim0
  | _ + 1, r => Fin.cases 0 (fun j => (idxLeft n j).succ) r

def idxRight (n : ℕ) : ∀ (m : ℕ), Fin n → Fin (n + m)
  | 0, i => i
  | m + 1, i => (idxRight n m i).succ

lemma consVec_idxLeft {α : Type*} {n : ℕ} :
    ∀ {m : ℕ} (f : Fin m → α) (ρ : Fin n → α) (r : Fin m),
      consVec f ρ (idxLeft n r) = f r
  | 0, _, _, r => r.elim0
  | _ + 1, f, ρ, r => by
    cases r using Fin.cases with
    | zero => rfl
    | succ j => exact consVec_idxLeft (fun i => f i.succ) ρ j

lemma consVec_idxRight {α : Type*} {n : ℕ} :
    ∀ (m : ℕ) (f : Fin m → α) (ρ : Fin n → α) (i : Fin n),
      consVec f ρ (idxRight n m i) = ρ i
  | 0, _, _, _ => rfl
  | m + 1, f, ρ, i => consVec_idxRight m (fun j => f j.succ) ρ i

def z2AllNVec : ∀ {n k : ℕ} (m : ℕ), Z2Formula (n + m) k → Z2Formula n k
  | _, _, 0, φ => φ
  | _, _, m + 1, φ => z2AllNVec m (.allN φ)

def z2AllSVec : ∀ {n k : ℕ} (m : ℕ), Z2Formula n (k + m) → Z2Formula n k
  | _, _, 0, φ => φ
  | _, _, m + 1, φ => z2AllSVec m (.allS φ)

lemma evalZ2_allNVec (Z : Z2Struct) :
    ∀ {n k : ℕ} (m : ℕ) (φ : Z2Formula (n + m) k) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S),
      evalZ2 Z (z2AllNVec m φ) ρN ρS ↔
        ∀ f : Fin m → Z.N, evalZ2 Z φ (consVec f ρN) ρS
  | _, _, 0, _, _, _ =>
    ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | _, _, m + 1, φ, ρN, ρS => by
    rw [z2AllNVec, evalZ2_allNVec Z m (.allN φ) ρN ρS]
    constructor
    · intro h f
      exact h (fun i => f i.succ) (f 0)
    · intro h g x
      have := h (Fin.cons x g)
      simpa [consVec] using this

lemma evalZ2_allSVec (Z : Z2Struct) :
    ∀ {n k : ℕ} (m : ℕ) (φ : Z2Formula n (k + m)) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S),
      evalZ2 Z (z2AllSVec m φ) ρN ρS ↔
        ∀ τ : Fin m → Z.S, evalZ2 Z φ ρN (consVec τ ρS)
  | _, _, 0, _, _, _ =>
    ⟨fun h _ => h, fun h => h Fin.elim0⟩
  | _, _, m + 1, φ, ρN, ρS => by
    rw [z2AllSVec, evalZ2_allSVec Z m (.allS φ) ρN ρS]
    constructor
    · intro h τ
      exact h (fun i => τ i.succ) (τ 0)
    · intro h σ X
      have := h (Fin.cons X σ)
      simpa [consVec] using this

def z2ConjFin : ∀ {n k m : ℕ}, (Fin m → Z2Formula n k) → Z2Formula n k
  | _, _, 0, _ => z2Top
  | _, _, _ + 1, F => z2And (F 0) (z2ConjFin (fun i => F i.succ))

lemma evalZ2_conjFin (Z : Z2Struct) :
    ∀ {n k m : ℕ} (F : Fin m → Z2Formula n k) (ρN : Fin n → Z.N) (ρS : Fin k → Z.S),
      evalZ2 Z (z2ConjFin F) ρN ρS ↔ ∀ r : Fin m, evalZ2 Z (F r) ρN ρS
  | _, _, 0, _, _, _ => ⟨fun _ r => r.elim0, fun _ => by simp [z2ConjFin]⟩
  | _, _, _ + 1, F, ρN, ρS => by
    rw [z2ConjFin, evalZ2_and, evalZ2_conjFin]
    constructor
    · rintro ⟨h0, hs⟩ r
      cases r using Fin.cases with
      | zero => exact h0
      | succ j => exact hs j
    · intro h
      exact ⟨h 0, fun j => h j.succ⟩

-- Single-formula Skolem step and finite-list Skolem step

def StepOne (Z : Z2Struct) {m : ℕ} (ψ : MemFormula (m + 1)) (H H' : Z.S) : Prop :=
  (∀ X : Z.S, MemE Z X H → MemE Z X H') ∧
    ∀ τ : Fin m → Z.S, (∀ r : Fin m, MemE Z (τ r) H) →
      (∃ X : Z.S, ¬ evalMem (MemE Z) ψ (Fin.cons X τ)) →
      (∃ X : Z.S, MemE Z X H' ∧ ¬ evalMem (MemE Z) ψ (Fin.cons X τ))

def skolemFormula {m : ℕ} (ψ : MemFormula (m + 1)) : Z2Formula 1 2 :=
  let condTuple : Z2Formula (1 + m) (2 + m) :=
    z2IsTuple m (fun r => .var (idxLeft 1 r)) (.var (idxRight 1 m 0))
  let condEntries : Z2Formula (1 + m) (2 + m) :=
    z2ConjFin fun r : Fin m =>
      z2And (z2SliceMem (.var (idxLeft 1 r)) .zero (idxRight 2 m 1))
        (.allN (z2Iff (.mem (.var 0) (idxLeft 2 r))
          (z2SliceMem (.var (idxLeft 1 r).succ) (.succ (.var 0)) (idxRight 2 m 1))))
  let condEx : Z2Formula (1 + m) (2 + m) :=
    z2ExS (z2Neg (z2Rename Fin.elim0
      (Fin.cases 0 (fun r => (idxLeft 2 r).succ)) (trMem ψ)))
  let concl : Z2Formula (1 + m) (2 + m) :=
    z2Neg (z2Rename Fin.elim0
      (Fin.cases (idxRight 2 m 0) (fun r => idxLeft 2 r)) (trMem ψ))
  z2AllNVec m (z2AllSVec m (.imp condTuple (.imp condEntries (.imp condEx concl))))

lemma exists_stepOne (hZ : ModelsZ2 Z) (hDC : HasDC Z) {m : ℕ} (ψ : MemFormula (m + 1)) (H : Z.S) :
    ∃ H' : Z.S, StepOne Z ψ H H' := by
  have hEval : ∀ (t : Z.N) (Y : Z.S),
      evalZ2 Z (skolemFormula ψ) (Fin.cons t Fin.elim0) (Fin.cons Y (Fin.cons H Fin.elim0)) ↔
        ∀ (f : Fin m → Z.N) (τ : Fin m → Z.S),
          IsTuple Z m f t →
          (∀ r : Fin m, sliceMem Z (f r) Z.zero H ∧
            ∀ k : Z.N, Z.mem k (τ r) ↔ sliceMem Z (f r) (Z.succ k) H) →
          (∃ X : Z.S, ¬ evalMem (MemE Z) ψ (Fin.cons X τ)) →
          ¬ evalMem (MemE Z) ψ (Fin.cons Y τ) := by
    intro t Y
    simp only [skolemFormula, evalZ2_allNVec, evalZ2_allSVec, evalZ2_eqN, evalZ2_mem, evalZ2_bot,
        evalZ2_imp, evalZ2_allN, evalZ2_allS, evalZ2_isTuple,
      evalZ2_conjFin, evalZ2_and, evalZ2_sliceMem, evalZ2_iff, evalZ2_exS, evalZ2_neg,
      evalZ2_rename, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, consVec_idxLeft, consVec_idxRight, Fin.cons_zero, fin_cons_one]
    refine forall_congr' fun f => forall_congr' fun τ =>
      imp_congr Iff.rfl (imp_congr ?_ (imp_congr ?_ ?_))
    · refine forall_congr' fun r => and_congr Iff.rfl (forall_congr' fun k => ?_)
      simp [Fin.cons_succ, consVec_idxLeft]
    · refine exists_congr fun X => not_congr ?_
      have hfn : Fin.cons X (consVec τ (Fin.cons Y (Fin.cons H Fin.elim0))) ∘
          Fin.cases 0 (fun r => (idxLeft 2 r).succ) = Fin.cons X τ := by
        ext i; cases i using Fin.cases with
        | zero => rfl
        | succ r => simp [consVec_idxLeft]
      rw [hfn, Subsingleton.elim (_ ∘ Fin.elim0) Fin.elim0]
      exact evalZ2_trMem hZ ψ (Fin.cons X τ)
    · refine not_congr ?_
      have hfn : consVec τ (Fin.cons Y (Fin.cons H Fin.elim0)) ∘
          Fin.cases (idxRight 2 m 0) (fun r => idxLeft 2 r) = Fin.cons Y τ := by
        ext i; cases i using Fin.cases with
        | zero => simp [consVec_idxRight]
        | succ r => simp [consVec_idxLeft]
      rw [hfn, Subsingleton.elim (_ ∘ Fin.elim0) Fin.elim0]
      exact evalZ2_trMem hZ ψ (Fin.cons Y τ)
  have hTotal : ∀ t : Z.N, ∃ Y : Z.S,
      evalZ2 Z (skolemFormula ψ) (Fin.cons t Fin.elim0) (Fin.cons Y (Fin.cons H Fin.elim0)) := by
    intro t
    by_cases hEx : ∃ (f : Fin m → Z.N) (τ : Fin m → Z.S),
        IsTuple Z m f t ∧
        (∀ r : Fin m, sliceMem Z (f r) Z.zero H ∧
          ∀ k : Z.N, Z.mem k (τ r) ↔ sliceMem Z (f r) (Z.succ k) H) ∧
        (∃ X : Z.S, ¬ evalMem (MemE Z) ψ (Fin.cons X τ))
    · rcases hEx with ⟨f, τ, hft, hτ, X, hX⟩
      refine ⟨X, (hEval t X).mpr fun f' τ' hf't hτ' _ => ?_⟩
      have hff : f' = f := isTuple_inj hZ hf't hft
      subst hff
      have hττ : τ' = τ := by
        ext r
        exact z2_ext hZ fun k => ((hτ' r).2 k).trans ((hτ r).2 k).symm
      rw [hττ]
      exact hX
    · refine ⟨H, (hEval t H).mpr fun f τ hft hτ hX => ?_⟩
      exact absurd ⟨f, τ, hft, hτ, hX⟩ hEx
  obtain ⟨W, hW⟩ := hasAC_of_hasDC hZ hDC (skolemFormula ψ) Fin.elim0 (Fin.cons H Fin.elim0) hTotal
  obtain ⟨H', hH'1, hH'2⟩ := exists_interleave hZ H W
  refine ⟨H', hH'1, fun τ hτ hEx => ?_⟩
  let f : Fin m → Z.N := fun r => Classical.choose (hτ r)
  have hf : ∀ r : Fin m, sliceMem Z (f r) Z.zero H ∧
      ∀ k : Z.N, Z.mem k (τ r) ↔ sliceMem Z (f r) (Z.succ k) H :=
    fun r => Classical.choose_spec (hτ r)
  obtain ⟨t, hft⟩ := isTuple_exists hZ m f
  obtain ⟨Y, hWY, hYsk⟩ := hW t
  exact ⟨Y, hH'2 t Y hWY, (hEval t Y).mp hYsk f τ hft hf hEx⟩

def z2StepOne {m : ℕ} (ψ : MemFormula (m + 1)) : Z2Formula 1 2 :=
  -- set var 0 = H', set var 1 = H (matching HasDC convention: 0 = next, 1 = current)
  let hSub : Z2Formula 1 2 := .allS (.imp (z2MemE 0 2) (z2MemE 0 1))
  let hClose : Z2Formula 1 2 :=
    z2AllSVec m (.imp
      (z2ConjFin fun r : Fin m => z2MemE (idxLeft 2 r) (idxRight 2 m 1))
      (.imp
        (z2ExS (z2Neg (z2Rename Fin.elim0
          (Fin.cases 0 (fun r => (idxLeft 2 r).succ)) (trMem ψ))))
        (z2ExS (z2And (z2MemE 0 (idxRight 2 m 0).succ)
          (z2Neg (z2Rename Fin.elim0
            (Fin.cases 0 (fun r => (idxLeft 2 r).succ)) (trMem ψ)))))))
  z2And hSub hClose

lemma evalZ2_stepOne (hZ : ModelsZ2 Z) {m : ℕ} (ψ : MemFormula (m + 1)) (i : Z.N) (H H' : Z.S) :
    evalZ2 Z (z2StepOne ψ) (Fin.cons i Fin.elim0) (Fin.cons H' (Fin.cons H Fin.elim0)) ↔
      StepOne Z ψ H H' := by
  simp only [z2StepOne, StepOne, evalZ2_and, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp,
      evalZ2_allN, evalZ2_allS, evalZ2_memE, evalZ2_allSVec, evalZ2_conjFin,
    evalZ2_exS, evalZ2_neg, evalZ2_rename, consVec_idxLeft, consVec_idxRight,
    Fin.cons_zero, fin_cons_one, fin_cons_two]
  refine and_congr Iff.rfl (forall_congr' fun τ => imp_congr Iff.rfl (imp_congr ?_ ?_))
  · refine exists_congr fun X => not_congr ?_
    have hfn : Fin.cons X (consVec τ (Fin.cons H' (Fin.cons H Fin.elim0))) ∘
        Fin.cases 0 (fun r => (idxLeft 2 r).succ) = Fin.cons X τ := by
      ext j; cases j using Fin.cases with
      | zero => rfl
      | succ r => simp [consVec_idxLeft]
    rw [hfn, Subsingleton.elim (_ ∘ Fin.elim0) Fin.elim0]
    exact evalZ2_trMem hZ ψ (Fin.cons X τ)
  · refine exists_congr fun X =>
      and_congr (by simp [Fin.cons_succ, consVec_idxRight]) (not_congr ?_)
    have hfn : Fin.cons X (consVec τ (Fin.cons H' (Fin.cons H Fin.elim0))) ∘
        Fin.cases 0 (fun r => (idxLeft 2 r).succ) = Fin.cons X τ := by
      ext j; cases j using Fin.cases with
      | zero => rfl
      | succ r => simp [consVec_idxLeft]
    rw [hfn, Subsingleton.elim (_ ∘ Fin.elim0) Fin.elim0]
    exact evalZ2_trMem hZ ψ (Fin.cons X τ)

def StepList (Z : Z2Struct) (L : List (Σ m : ℕ, MemFormula (m + 1))) (H H' : Z.S) : Prop :=
  (∀ X : Z.S, MemE Z X H → MemE Z X H') ∧ ∀ item ∈ L, StepOne Z item.2 H H'

def z2StepList : List (Σ m : ℕ, MemFormula (m + 1)) → Z2Formula 1 2
  | [] => .allS (.imp (z2MemE 0 2) (z2MemE 0 1))
  | item :: L => z2And (z2StepOne item.2) (z2StepList L)

lemma evalZ2_stepList (hZ : ModelsZ2 Z) :
    ∀ (L : List (Σ m : ℕ, MemFormula (m + 1))) (i : Z.N) (H H' : Z.S),
      evalZ2 Z (z2StepList L) (Fin.cons i Fin.elim0) (Fin.cons H' (Fin.cons H Fin.elim0)) ↔
        StepList Z L H H'
  | [], _, H, H' => by
    simp [z2StepList, StepList, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
        evalZ2_allS]
  | item :: L, i, H, H' => by
    rw [z2StepList, evalZ2_and, evalZ2_stepOne hZ, evalZ2_stepList hZ L]
    simp only [StepList, List.mem_cons]
    constructor
    · rintro ⟨h1, hSub, hRest⟩
      refine ⟨hSub, fun x hx => ?_⟩
      rcases hx with rfl | hmem
      · exact h1
      · exact hRest x hmem
    · rintro ⟨hSub, hAll⟩
      exact ⟨hAll item (Or.inl rfl), hSub, fun x hx => hAll x (Or.inr hx)⟩

lemma exists_stepList (hZ : ModelsZ2 Z) (hDC : HasDC Z) :
    ∀ (L : List (Σ m : ℕ, MemFormula (m + 1))) (H : Z.S), ∃ H' : Z.S, StepList Z L H H'
  | [], H => ⟨H, fun _ h => h, fun _ h => nomatch h⟩
  | item :: L, H => by
    obtain ⟨H₁, h1⟩ := exists_stepOne hZ hDC item.2 H
    obtain ⟨H₂, h2Sub, h2Rest⟩ := exists_stepList hZ hDC L H₁
    refine ⟨H₂, fun X hX => h2Sub X (h1.1 X hX), fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hmem
    · refine ⟨fun X hX => h2Sub X (h1.1 X hX), fun τ hτ hEx => ?_⟩
      obtain ⟨X, hXH1, hXψ⟩ := h1.2 τ hτ hEx
      exact ⟨X, h2Sub X hXH1, hXψ⟩
    · have hS := h2Rest x hmem
      refine ⟨fun X hX => h2Sub X (h1.1 X hX), fun τ hτ hEx => ?_⟩
      exact hS.2 τ (fun r => h1.1 (τ r) (hτ r)) hEx

def subAlls : ∀ {n : ℕ}, MemFormula n → List (Σ m : ℕ, MemFormula (m + 1))
  | _, .eq _ _ => []
  | _, .mem _ _ => []
  | _, .bot => []
  | _, .imp φ ψ => subAlls φ ++ subAlls ψ
  | m, .all φ => ⟨m, φ⟩ :: subAlls φ

lemma hasReflection_memE (hZ : ModelsZ2 Z) (hDC : HasDC Z) : HasReflection (MemE Z) := by
  intro n φ ρ hφ
  obtain ⟨H₀, hH₀⟩ := exists_encodeFin hZ ρ
  let L := subAlls φ
  have hStepTotal : ∀ (i : Z.N) (H : Z.S),
      ∃ H' : Z.S, evalZ2 Z (z2StepList L) (Fin.cons i Fin.elim0)
        (Fin.cons H' (Fin.cons H Fin.elim0)) := by
    intro i H
    obtain ⟨H', hH'⟩ := exists_stepList hZ hDC L H
    exact ⟨H', (evalZ2_stepList hZ L i H H').mpr hH'⟩
  obtain ⟨Seq, hSeq0, hSeqStep⟩ := hDC 0 0 (z2StepList L) Fin.elim0 Fin.elim0 H₀ hStepTotal
  -- Canonical slice function `stage i`
  let stage (i : Z.N) : Z.S := Classical.choose (exists_slice hZ Seq i)
  have hStage : ∀ (i m : Z.N), Z.mem m (stage i) ↔ sliceMem Z i m Seq :=
    fun i => Classical.choose_spec (exists_slice hZ Seq i)
  have hStage0 : stage Z.zero = H₀ :=
    z2_ext hZ fun m => (hStage Z.zero m).trans (hSeq0 m)
  have hStageStep : ∀ i : Z.N, StepList Z L (stage i) (stage (Z.succ i)) := by
    intro i
    obtain ⟨X, Y, hX, hY, hSt⟩ := hSeqStep i
    have hXi : X = stage i := z2_ext hZ fun m => (hX m).symm.trans (hStage i m).symm
    have hYi : Y = stage (Z.succ i) :=
      z2_ext hZ fun m => (hY m).symm.trans (hStage (Z.succ i) m).symm
    subst hXi; subst hYi
    exact (evalZ2_stepList hZ L i (stage i) (stage (Z.succ i))).mp hSt
  -- Monotonicity of `stage` along `leN`
  have hStageMono : ∀ (i d : Z.N) (X : Z.S), MemE Z X (stage i) → MemE Z X (stage (Z.add i d)) := by
    intro i d
    let mForm : Z2Formula 2 1 :=
      .allS (.imp
        (z2ExN (z2And
          (z2ExN (z2And (z2IsPair (.var 1) .zero (.var 0)) (z2SliceMem (.var 3) (.var 0) 1)))
          (.allN (z2Iff (.mem (.var 0) 0)
            (z2ExN (z2And (z2IsPair (.var 2) (.succ (.var 1)) (.var 0))
              (z2SliceMem (.var 4) (.var 0) 1)))))))
        (z2ExN (z2And
          (z2ExN (z2And (z2IsPair (.var 1) .zero (.var 0))
            (z2SliceMem (.add (.var 3) (.var 2)) (.var 0) 1)))
          (.allN (z2Iff (.mem (.var 0) 0)
            (z2ExN (z2And (z2IsPair (.var 2) (.succ (.var 1)) (.var 0))
              (z2SliceMem (.add (.var 4) (.var 3)) (.var 0) 1))))))))
    have hMemStage : ∀ (j : Z.N) (X : Z.S),
        (∃ k : Z.N, (∃ a : Z.N, IsCantorPair Z k Z.zero a ∧ sliceMem Z j a Seq) ∧
          ∀ m : Z.N, Z.mem m X ↔ ∃ a : Z.N, IsCantorPair Z k (Z.succ m) a ∧ sliceMem Z j a Seq) ↔
          MemE Z X (stage j) := by
      intro j X
      simp only [MemE, sliceMem, hStage]
    have hInd := z2_ind hZ mForm (Fin.cons i Fin.elim0) (Fin.cons Seq Fin.elim0)
      (by
        simp only [mForm, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
            evalZ2_allS, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem,
          evalZ2_iff, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
              evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two,
          fin_cons_three, fin_cons_four, z2_add_zero hZ]
        exact fun _ h => h)
      (fun a ih => by
        simp only [mForm, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN,
            evalZ2_allS, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem,
          evalZ2_iff, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
              evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two,
          fin_cons_three, fin_cons_four] at ih ⊢
        intro X hX
        rw [hMemStage] at hX ⊢
        have h1 : MemE Z X (stage (Z.add i a)) := (hMemStage _ X).mp (ih X ((hMemStage _ X).mpr hX))
        rw [z2_add_succ hZ]
        exact (hStageStep (Z.add i a)).1 X h1) d
    simp only [mForm, evalZ2_eqN, evalZ2_mem, evalZ2_bot, evalZ2_imp, evalZ2_allN, evalZ2_allS,
        evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem,
      evalZ2_iff, evalZ2Term_var, evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add,
          evalZ2Term_mul, Fin.cons_zero, fin_cons_one, fin_cons_two,
      fin_cons_three, fin_cons_four] at hInd
    intro X hX
    exact (hMemStage _ X).mp (hInd X ((hMemStage _ X).mpr hX))
  -- Flatten `Seq` into `U : Z.S`
  let uForm : Z2Formula 1 1 :=
    z2ExN (z2ExN (z2And (z2IsPair (.var 1) (.var 0) (.var 2))
      (z2ExN (z2ExN (z2And (z2IsPair (.var 1) (.var 0) (.var 3))
        (z2ExN (z2And (z2IsPair (.var 1) (.var 3) (.var 0))
          (z2SliceMem (.var 2) (.var 0) 0))))))))
  obtain ⟨U, hU⟩ := hZ.2.2.2.2.2.2.2.2 0 1 uForm Fin.elim0 (Fin.cons Seq Fin.elim0)
  have hU_slice : ∀ (i k q r : Z.N), IsCantorPair Z i k q →
      (sliceMem Z q r U ↔ sliceMem Z k r (stage i)) := by
    intro i k q r hikq
    constructor
    · rintro ⟨p, hqrp, hpU⟩
      have h := (hU p).mp hpU
      simp only [uForm, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem, evalZ2Term_var,
          evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three] at h
      rcases h with ⟨q', r', hq'r', i', k', hi'k', a, hka, hia⟩
      obtain ⟨rfl, rfl⟩ := cantorPair_inj hZ hqrp hq'r'
      obtain ⟨rfl, rfl⟩ := cantorPair_inj hZ hikq hi'k'
      exact ⟨a, hka, (hStage i a).mpr hia⟩
    · rintro ⟨a, hka, ha⟩
      obtain ⟨p, hqrp⟩ := cantorPair_exists hZ q r
      refine ⟨p, hqrp, (hU p).mpr ?_⟩
      simp only [uForm, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem, evalZ2Term_var,
          evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three]
      exact ⟨q, r, hqrp, i, k, hikq, a, hka, (hStage i a).mp ha⟩
  have hMemU_iff : ∀ X : Z.S, MemE Z X U ↔ ∃ i : Z.N, MemE Z X (stage i) := by
    intro X
    constructor
    · rintro ⟨q, hq0, hqS⟩
      rcases hq0 with ⟨p, hq0p, hpU⟩
      have h := (hU p).mp hpU
      simp only [uForm, evalZ2_exN, evalZ2_and, evalZ2_isPair, evalZ2_sliceMem, evalZ2Term_var,
          evalZ2Term_zero, evalZ2Term_succ, evalZ2Term_add, evalZ2Term_mul,
        Fin.cons_zero, fin_cons_one, fin_cons_two, fin_cons_three] at h
      rcases h with ⟨q', r', hq'r', i, k, hikq', a, hka, hia⟩
      obtain ⟨rfl, rfl⟩ := cantorPair_inj hZ hq0p hq'r'
      refine ⟨i, k, ⟨a, hka, (hStage i a).mpr hia⟩, fun m => ?_⟩
      exact (hqS m).trans (hU_slice i k q (Z.succ m) hikq')
    · rintro ⟨i, k, hk0, hkS⟩
      obtain ⟨q, hikq⟩ := cantorPair_exists hZ i k
      refine ⟨q, (hU_slice i k q Z.zero hikq).mpr hk0, fun m => ?_⟩
      exact (hkS m).trans (hU_slice i k q (Z.succ m) hikq).symm
  -- Tarski-Vaught induction on subformulas of `φ`
  have hTV : ∀ {m : ℕ} (θ : MemFormula m), (∀ item ∈ subAlls θ, item ∈ L) →
      ∀ (τ : Fin m → Z.S), (∀ r : Fin m, MemE Z (τ r) U) →
        (evalMem (MemE Z) θ τ ↔ evalMemRel (MemE Z) (fun X => MemE Z X U) θ τ) := by
    intro m θ
    induction θ with
    | eq _ _ => intro _ _ _; rfl
    | mem _ _ => intro _ _ _; rfl
    | bot => intro _ _ _; rfl
    | imp θ₁ θ₂ ih1 ih2 =>
      intro hSub τ hτ
      have h1 : ∀ item ∈ subAlls θ₁, item ∈ L := fun item hi =>
        hSub item (List.mem_append_left _ hi)
      have h2 : ∀ item ∈ subAlls θ₂, item ∈ L := fun item hi =>
        hSub item (List.mem_append_right _ hi)
      exact imp_congr (ih1 h1 τ hτ) (ih2 h2 τ hτ)
    | @all m θ₁ ih =>
      intro hSub τ hτ
      have hMemL : (⟨m, θ₁⟩ : Σ k, MemFormula (k + 1)) ∈ L := hSub ⟨m, θ₁⟩ (List.mem_cons_self ..)
      have hSub1 : ∀ item ∈ subAlls θ₁, item ∈ L := fun item hi =>
        hSub item (List.mem_cons_of_mem _ hi)
      constructor
      · intro hall X hXU
        refine (ih hSub1 (Fin.cons X τ) ?_).mp (hall X)
        intro r; cases r using Fin.cases with
        | zero => exact hXU
        | succ j => exact hτ j
      · intro hrel X
        refine Classical.byContradiction fun hnot => ?_
        let idxFn : Fin m → Z.N := fun r => Classical.choose ((hMemU_iff (τ r)).mp (hτ r))
        have hidx : ∀ r : Fin m, MemE Z (τ r) (stage (idxFn r)) :=
          fun r => Classical.choose_spec ((hMemU_iff (τ r)).mp (hτ r))
        obtain ⟨I, hI⟩ := exists_max_fin hZ m idxFn
        have hτI : ∀ r : Fin m, MemE Z (τ r) (stage I) := fun r => by
          rcases hI r with ⟨d, hd⟩
          rw [← hd]
          exact hStageMono (idxFn r) d (τ r) (hidx r)
        have hStep1 : StepOne Z θ₁ (stage I) (stage (Z.succ I)) := (hStageStep I).2 ⟨m, θ₁⟩ hMemL
        obtain ⟨Y, hYI, hYnot⟩ := hStep1.2 τ hτI ⟨X, hnot⟩
        have hYU : MemE Z Y U := (hMemU_iff Y).mpr ⟨Z.succ I, hYI⟩
        have hYyes := hrel Y hYU
        have hYyes' := (ih hSub1 (Fin.cons Y τ) (by
          intro r; cases r using Fin.cases with
          | zero => exact hYU
          | succ j => exact hτ j)).mpr hYyes
        exact hYnot hYyes'
  refine ⟨U, ?_⟩
  rw [evalMem_relativize_weaken0]
  have hρU : ∀ r : Fin n, MemE Z (ρ r) U := fun r =>
    (hMemU_iff (ρ r)).mpr ⟨Z.zero, by rw [hStage0]; exact hH₀ r⟩
  exact (hTV φ (fun _ h => h) ρ hρU).mp hφ

def dir2Interp : InterpTInZ2 where
  dom := z2Top
  mem := z2MemE 0 1

lemma dir2_valid : IsValidTInterp dir2Interp := by
  intro Z hZDC
  have hZ : ModelsZ2 Z := hZDC.1
  have hDC : HasDC Z := hZDC.2
  obtain ⟨E, _⟩ := exists_emptyS hZ
  refine ⟨⟨E, by simp [dir2Interp]⟩, ?_⟩
  let M := {X : Z.S // evalZ2 Z dir2Interp.dom Fin.elim0 (Fin.cons X Fin.elim0)}
  let R : M → M → Prop :=
    fun X Y => evalZ2 Z dir2Interp.mem Fin.elim0 (Fin.cons X.1 (Fin.cons Y.1 Fin.elim0))
  have hR_eq : ∀ X Y : M, R X Y ↔ MemE Z X.1 Y.1 := fun X Y => by
    simp [R, dir2Interp]
  have hEval_eq : ∀ {n : ℕ} (φ : MemFormula n) (ρ : Fin n → M),
      evalMem R φ ρ ↔ evalMem (MemE Z) φ (fun i => (ρ i).1) := by
    intro n φ
    induction φ with
    | eq i j =>
      intro ρ; simp only [evalMem_eq, evalMem_mem, evalMem_bot, evalMem_imp, evalMem_all]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    | mem i j => intro ρ; exact hR_eq (ρ i) (ρ j)
    | bot => intro _; rfl
    | imp φ ψ ih1 ih2 => intro ρ; exact imp_congr (ih1 ρ) (ih2 ρ)
    | all φ ih =>
      intro ρ
      constructor
      · intro h X
        let XM : M := ⟨X, by simp [dir2Interp]⟩
        let ρ' : Fin (_ + 1) → M := Fin.cons XM ρ
        have h' := h XM
        rw [ih ρ'] at h'
        have hc : (fun i => (ρ' i).1) = Fin.cons X (fun i => (ρ i).1) := by
          ext i; cases i using Fin.cases <;> rfl
        rwa [hc] at h'
      · intro h X
        let ρ' : Fin (_ + 1) → M := Fin.cons X ρ
        change evalMem R φ ρ'
        rw [ih ρ']
        have hc : (fun i => (ρ' i).1) = Fin.cons X.1 (fun i => (ρ i).1) := by
          ext i; cases i using Fin.cases <;> rfl
        rw [hc]
        exact h X.1
  change ModelsT R
  constructor
  · intro n φ a ρ
    obtain ⟨u, hu⟩ := hasSeparation_memE hZ n φ a.1 (fun i => (ρ i).1)
    let uM : M := ⟨u, by simp [dir2Interp]⟩
    refine ⟨uM, fun x => ?_⟩
    let ρ' : Fin (n + 2) → M := Fin.cons x (Fin.cons a ρ)
    change R x uM ↔ R x a ∧ evalMem R φ ρ'
    rw [hR_eq, hu x.1, hR_eq, hEval_eq]
    have hc : (fun i => (ρ' i).1) =
        Fin.cons x.1 (Fin.cons a.1 (fun i => (ρ i).1)) := by
      ext i; cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [hc]
  · intro n φ ρ hφ
    rw [hEval_eq] at hφ
    obtain ⟨u, hu⟩ := hasReflection_memE hZ hDC n φ (fun i => (ρ i).1) hφ
    let uM : M := ⟨u, by simp [dir2Interp]⟩
    let ρ' : Fin (n + 1) → M := Fin.cons uM ρ
    refine ⟨uM, ?_⟩
    change evalMem R ((φ.weaken 0).relativize 0) ρ'
    rw [hEval_eq]
    have hc : (fun i => (ρ' i).1) = Fin.cons u (fun i => (ρ i).1) := by
      ext i; cases i using Fin.cases <;> rfl
    rwa [hc]

end Dir2Proof

end Mo483802

theorem OMA.solution : type_of% @OMA.S_mo_483802.main :=
  ⟨⟨Mo483802.dir1Interp, Mo483802.dir1_valid⟩,
   ⟨Mo483802.dir2Interp, Mo483802.dir2_valid⟩⟩
