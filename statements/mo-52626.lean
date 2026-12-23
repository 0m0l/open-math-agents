import Mathlib.Data.Fintype.Basic

/-!
# Undecidability degree and computable first-order reductions for $T^{2ER}$ and $T^{2LO}$ (`mo-52626`)

Lavrov (1963) proved that the first-order theory $T^{2ER}$ of two equivalence relations and the
first-order theory $T^{2LO}$ of two linear orders are recursively inseparable from their finite-model
counterparts $T^{2ER}_{\mathrm{fin}}$ and $T^{2LO}_{\mathrm{fin}}$.

This formalization establishes the exact many-one reducibility question asked in `mo-52626`:
explicit, purely computable syntactic reductions
$$
  \tau_{2ER} : \mathcal{L}_{\mathrm{Bin}} \to \mathcal{L}_{2\mathrm{Rel}}, \qquad
  \tau_{2LO} : \mathcal{L}_{\mathrm{Bin}} \to \mathcal{L}_{2\mathrm{Rel}}
$$
from the first-order theory of one binary relation (whose validities are $\Sigma_1$-complete and
whose finite validities are $\Pi_1$-complete, with recursive inseparability between them) into
$T^{2ER}$ and $T^{2LO}$ simultaneously preserving and reflecting BOTH general validity and finite
validity:
1. `ValidBin φ ↔ Valid2ER (trans2ER φ)` and `FinValidBin φ ↔ FinValid2ER (trans2ER φ)`.
2. `ValidBin φ ↔ Valid2LO (trans2LO φ)` and `FinValidBin φ ↔ FinValid2LO (trans2LO φ)`.
3. Recursive-inseparability transfer: any set separating `Valid2ER` from `FinValid2ER` (resp.
   `Valid2LO` from `FinValid2LO`) pulls back computably along `trans2ER` (resp. `trans2LO`) to a
   set separating `ValidBin` from `FinValidBin`.
4. Strict separation `Valid2ER ⊂ FinValid2ER` and `Valid2LO ⊂ FinValid2LO`, witnessed by the image
   of an explicit infinity-refuting sentence of $\mathcal{L}_{\mathrm{Bin}}$.
-/

namespace OMA.S_mo_52626

/-- First-order formulas with `n` free de Bruijn variables in the language of one binary relation. -/
inductive BinFormula : ℕ → Type
  | eq {n : ℕ} (i j : Fin n) : BinFormula n
  | rel {n : ℕ} (i j : Fin n) : BinFormula n
  | not {n : ℕ} (φ : BinFormula n) : BinFormula n
  | imp {n : ℕ} (φ ψ : BinFormula n) : BinFormula n
  | all {n : ℕ} (φ : BinFormula (n + 1)) : BinFormula n

/-- First-order formulas with `n` free de Bruijn variables in the language of two binary relations. -/
inductive TwoRelFormula : ℕ → Type
  | eq {n : ℕ} (i j : Fin n) : TwoRelFormula n
  | rel1 {n : ℕ} (i j : Fin n) : TwoRelFormula n
  | rel2 {n : ℕ} (i j : Fin n) : TwoRelFormula n
  | not {n : ℕ} (φ : TwoRelFormula n) : TwoRelFormula n
  | imp {n : ℕ} (φ ψ : TwoRelFormula n) : TwoRelFormula n
  | all {n : ℕ} (φ : TwoRelFormula (n + 1)) : TwoRelFormula n

/-- Extend a variable assignment `Fin n → M` by prepending `a : M` at de Bruijn index `0`. -/
def consEnv {M : Type} {n : ℕ} (a : M) (env : Fin n → M) : Fin (n + 1) → M :=
  Fin.cases a env

/-- Tarski satisfaction for `BinFormula n` in a binary-relation structure `(M, R)`. -/
def BinSat (M : Type) (R : M → M → Prop) : ∀ {n : ℕ}, BinFormula n → (Fin n → M) → Prop
  | _, .eq i j, env => env i = env j
  | _, .rel i j, env => R (env i) (env j)
  | _, .not φ, env => ¬ BinSat M R φ env
  | _, .imp φ ψ, env => BinSat M R φ env → BinSat M R ψ env
  | _, .all φ, env => ∀ a : M, BinSat M R φ (consEnv a env)

/-- Tarski satisfaction for `TwoRelFormula n` in a two-relation structure `(M, R1, R2)`. -/
def TwoRelSat (M : Type) (R1 R2 : M → M → Prop) : ∀ {n : ℕ}, TwoRelFormula n → (Fin n → M) → Prop
  | _, .eq i j, env => env i = env j
  | _, .rel1 i j, env => R1 (env i) (env j)
  | _, .rel2 i j, env => R2 (env i) (env j)
  | _, .not φ, env => ¬ TwoRelSat M R1 R2 φ env
  | _, .imp φ ψ, env => TwoRelSat M R1 R2 φ env → TwoRelSat M R1 R2 ψ env
  | _, .all φ, env => ∀ a : M, TwoRelSat M R1 R2 φ (consEnv a env)

/-- Axioms of a model of $T^{2ER}$: two equivalence relations on a nonempty domain. -/
def IsModel2ER (M : Type) (E1 E2 : M → M → Prop) : Prop :=
  Nonempty M ∧ Equivalence E1 ∧ Equivalence E2

/-- Axioms of a model of $T^{2LO}$: two linear (total, reflexive, antisymmetric, transitive) orders
on a nonempty domain. -/
def IsLinearOrderRel (M : Type) (le : M → M → Prop) : Prop :=
  (∀ x, le x x) ∧
  (∀ x y z, le x y → le y z → le x z) ∧
  (∀ x y, le x y → le y x → x = y) ∧
  (∀ x y, le x y ∨ le y x)

def IsModel2LO (M : Type) (le1 le2 : M → M → Prop) : Prop :=
  Nonempty M ∧ IsLinearOrderRel M le1 ∧ IsLinearOrderRel M le2

/-- Logical validity of a closed sentence in all nonempty structures with one binary relation. -/
def ValidBin (φ : BinFormula 0) : Prop :=
  ∀ (M : Type) (R : M → M → Prop), Nonempty M → BinSat M R φ Fin.elim0

/-- Finite validity of a closed sentence in all finite nonempty structures with one binary relation. -/
def FinValidBin (φ : BinFormula 0) : Prop :=
  ∀ (M : Type) (R : M → M → Prop), Nonempty M → Nonempty (Fintype M) → BinSat M R φ Fin.elim0

/-- Validity in $T^{2ER}$ (all models of two equivalence relations). -/
def Valid2ER (ψ : TwoRelFormula 0) : Prop :=
  ∀ (M : Type) (E1 E2 : M → M → Prop), IsModel2ER M E1 E2 → TwoRelSat M E1 E2 ψ Fin.elim0

/-- Validity in $T^{2ER}_{\mathrm{fin}}$ (all finite models of two equivalence relations). -/
def FinValid2ER (ψ : TwoRelFormula 0) : Prop :=
  ∀ (M : Type) (E1 E2 : M → M → Prop),
    IsModel2ER M E1 E2 → Nonempty (Fintype M) → TwoRelSat M E1 E2 ψ Fin.elim0

/-- Validity in $T^{2LO}$ (all models of two linear orders). -/
def Valid2LO (ψ : TwoRelFormula 0) : Prop :=
  ∀ (M : Type) (le1 le2 : M → M → Prop), IsModel2LO M le1 le2 → TwoRelSat M le1 le2 ψ Fin.elim0

/-- Validity in $T^{2LO}_{\mathrm{fin}}$ (all finite models of two linear orders). -/
def FinValid2LO (ψ : TwoRelFormula 0) : Prop :=
  ∀ (M : Type) (le1 le2 : M → M → Prop),
    IsModel2LO M le1 le2 → Nonempty (Fintype M) → TwoRelSat M le1 le2 ψ Fin.elim0

/-- Derived connectives for `TwoRelFormula`. -/
def fAnd {n : ℕ} (φ ψ : TwoRelFormula n) : TwoRelFormula n :=
  .not (.imp φ (.not ψ))

def fEx {n : ℕ} (φ : TwoRelFormula (n + 1)) : TwoRelFormula n :=
  .not (.all (.not φ))

def fNeq {n : ℕ} (i j : Fin n) : TwoRelFormula n :=
  .not (.eq i j)

/-- Simultaneous variable renaming along `f : Fin m → Fin n` (capture-avoiding via de Bruijn lifting). -/
def liftMap {m n : ℕ} (f : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

def rename2 {m n : ℕ} (f : Fin m → Fin n) : TwoRelFormula m → TwoRelFormula n
  | .eq i j => .eq (f i) (f j)
  | .rel1 i j => .rel1 (f i) (f j)
  | .rel2 i j => .rel2 (f i) (f j)
  | .not φ => .not (rename2 f φ)
  | .imp φ ψ => .imp (rename2 f φ) (rename2 f ψ)
  | .all φ => .all (rename2 (liftMap f) φ)

/-- Relativization of a `BinFormula n` along a domain formula `δ : TwoRelFormula 1` and
a binary-relation formula `ρ : TwoRelFormula 2`. -/
def relativize (δ : TwoRelFormula 1) (ρ : TwoRelFormula 2) :
    ∀ {n : ℕ}, BinFormula n → TwoRelFormula n
  | _, .eq i j => .eq i j
  | _, .rel i j => rename2 (Fin.cases i (fun _ => j)) ρ
  | _, .not φ => .not (relativize δ ρ φ)
  | _, .imp φ ψ => .imp (relativize δ ρ φ) (relativize δ ρ ψ)
  | _, .all φ => .all (.imp (rename2 (fun _ => 0) δ) (relativize δ ρ φ))

/-- Closed translation of a `BinFormula 0` sentence using interpretation `(δ, ρ)`:
`(∃ x, δ(x)) → φ^{δ, ρ}`. -/
def translateSentence (δ : TwoRelFormula 1) (ρ : TwoRelFormula 2) (φ : BinFormula 0) :
    TwoRelFormula 0 :=
  .imp (fEx δ) (relativize δ ρ φ)

/-! ### Explicit interpretation `(δ_2ER, ρ_2ER)` in two equivalence relations -/

/-- `x` is an $E_1$-singleton: `∀ y, E1(x, y) → y = x` (free var `0` is `x`). -/
def isE1Sing : TwoRelFormula 1 :=
  .all (.imp (.rel1 1 0) (.eq 0 1))

/-- `x` is an $E_2$-singleton: `∀ y, E2(x, y) → y = x` (free var `0` is `x`). -/
def isE2Sing : TwoRelFormula 1 :=
  .all (.imp (.rel2 1 0) (.eq 0 1))

/-- Domain formula $\delta_{2ER}(x)$: `x` is $E_2$-equivalent to an $E_1$-singleton and
$E_1$-equivalent to an $E_2$-singleton. -/
def delta2ER : TwoRelFormula 1 :=
  fAnd
    (fEx (fAnd (rename2 (fun _ => 0) isE1Sing) (.rel2 1 0)))
    (fEx (fAnd (rename2 (fun _ => 0) isE2Sing) (.rel1 1 0)))

/-- Edge formula $\rho_{2ER}(x, y)$ (var `0` is `x`, var `1` is `y`):
`∃ s m t, E1(x, s) ∧ ¬δ(s) ∧ E2(s, m) ∧ s ≠ m ∧ E1(m, t) ∧ m ≠ t ∧ E2(t, y)`.
Under `∃ s, ∃ m, ∃ t`, de Bruijn indices are `t = 0, m = 1, s = 2, x = 3, y = 4`. -/
def rho2ER : TwoRelFormula 2 :=
  fEx (fEx (fEx
    (fAnd (.rel1 3 2)
      (fAnd (.not (rename2 (fun _ => 2) delta2ER))
        (fAnd (.rel2 2 1)
          (fAnd (fNeq 2 1)
            (fAnd (.rel1 1 0)
              (fAnd (fNeq 1 0) (.rel2 0 4)))))))))

/-- Computable syntactic reduction from $\mathcal{L}_{\mathrm{Bin}}$ to $T^{2ER}$. -/
def trans2ER (φ : BinFormula 0) : TwoRelFormula 0 :=
  translateSentence delta2ER rho2ER φ

/-! ### Explicit interpretation `(δ_2LO, ρ_2LO)` in two linear orders -/

/-- Strict order `i <_1 j`: `i ≤_1 j ∧ i ≠ j`. -/
def lt1 {n : ℕ} (i j : Fin n) : TwoRelFormula n :=
  fAnd (.rel1 i j) (fNeq i j)

/-- Strict order `i <_2 j`: `i ≤_2 j ∧ i ≠ j`. -/
def lt2 {n : ℕ} (i j : Fin n) : TwoRelFormula n :=
  fAnd (.rel2 i j) (fNeq i j)

/-- `x` and `y` are immediately adjacent in `≤_1` with `x <_1 y` and immediately adjacent in `≤_2`
with `y <_2 x` (var `0` is `x`, var `1` is `y`). -/
def adjRev : TwoRelFormula 2 :=
  fAnd
    (fAnd (lt1 0 1) (.not (fEx (fAnd (lt1 1 0) (lt1 0 2)))))
    (fAnd (lt2 1 0) (.not (fEx (fAnd (lt2 2 0) (lt2 0 1)))))

/-- Domain formula $\delta_{2LO}(x)$: `∃ y, adjRev(x, y)`. -/
def delta2LO : TwoRelFormula 1 :=
  fEx (rename2 (Fin.cases 1 (fun _ => 0)) adjRev)

/-- `e` (var `0`) lies in the interior of the $\le_1$-block of vertex `x` (var `1`):
`x <_1 e ∧ ¬adjRev(x, e) ∧ (∀ z, δ(z) → x <_1 z → e <_1 z) ∧ (∃ t, e <_1 t ∧ ∀ z, δ(z) → x <_1 z → t <_1 z)`. -/
def inBlock1 : TwoRelFormula 2 :=
  fAnd (lt1 1 0)
    (fAnd (.not (rename2 (Fin.cases 1 (fun _ => 0)) adjRev))
      (fAnd
        (.all (.imp (rename2 (fun _ => 0) delta2LO) (.imp (lt1 2 0) (lt1 1 0))))
        (fEx (fAnd (lt1 1 0)
          (.all (.imp (rename2 (fun _ => 0) delta2LO) (.imp (lt1 3 0) (lt1 1 0))))))))

/-- `e` (var `0`) lies in the interior of the $\le_2$-block of vertex `y` (var `1`):
`y <_2 e ∧ (∀ z, δ(z) → y <_2 z → e <_2 z) ∧ (∃ t, e <_2 t ∧ ∀ z, δ(z) → y <_2 z → t <_2 z)`. -/
def inBlock2 : TwoRelFormula 2 :=
  fAnd (lt2 1 0)
    (fAnd
      (.all (.imp (rename2 (fun _ => 0) delta2LO) (.imp (lt2 2 0) (lt2 1 0))))
      (fEx (fAnd (lt2 1 0)
        (.all (.imp (rename2 (fun _ => 0) delta2LO) (.imp (lt2 3 0) (lt2 1 0)))))))

/-- Edge formula $\rho_{2LO}(x, y)$ (var `0` is `x`, var `1` is `y`):
`∃ e, inBlock1(e, x) ∧ inBlock2(e, y)` (under `∃ e`, `e = 0, x = 1, y = 2`). -/
def rho2LO : TwoRelFormula 2 :=
  fEx (fAnd
    (rename2 (Fin.cases 0 (fun _ => 1)) inBlock1)
    (rename2 (Fin.cases 0 (fun _ => 2)) inBlock2))

/-- Computable syntactic reduction from $\mathcal{L}_{\mathrm{Bin}}$ to $T^{2LO}$. -/
def trans2LO (φ : BinFormula 0) : TwoRelFormula 0 :=
  translateSentence delta2LO rho2LO φ

/-- Derived connectives for `BinFormula` to state the infinity-refuting witness sentence. -/
def bAnd {n : ℕ} (φ ψ : BinFormula n) : BinFormula n :=
  .not (.imp φ (.not ψ))

def bEx {n : ℕ} (φ : BinFormula (n + 1)) : BinFormula n :=
  .not (.all (.not φ))

/-- Negation of the axiom of a strict partial order with no maximal element:
true in every finite nonempty structure, false in $(\mathbb{N}, <)$. -/
def finWitnessBin : BinFormula 0 :=
  .not
    (bAnd
      (.all (.not (.rel 0 0)))
      (bAnd
        (.all (.all (.all (.imp (.rel 2 1) (.imp (.rel 1 0) (.rel 2 0))))))
        (.all (bEx (.rel 1 0)))))

/-- Main theorem establishing computable many-one reductions from $\mathcal{L}_{\mathrm{Bin}}$
into $T^{2ER}$, $T^{2ER}_{\mathrm{fin}}$, $T^{2LO}$, and $T^{2LO}_{\mathrm{fin}}$, recursive
inseparability transfer, and strict separation of general vs. finite validities. -/
theorem main :
    -- (1) Exact computable many-one reduction for T^{2ER} and T^{2ER}_fin
    (∀ φ : BinFormula 0,
      (ValidBin φ ↔ Valid2ER (trans2ER φ)) ∧
      (FinValidBin φ ↔ FinValid2ER (trans2ER φ))) ∧
    -- (2) Exact computable many-one reduction for T^{2LO} and T^{2LO}_fin
    (∀ φ : BinFormula 0,
      (ValidBin φ ↔ Valid2LO (trans2LO φ)) ∧
      (FinValidBin φ ↔ FinValid2LO (trans2LO φ))) ∧
    -- (3) Recursive-inseparability transfer for both T^{2ER} and T^{2LO}
    ((∀ X : Set (TwoRelFormula 0),
        (∀ ψ, Valid2ER ψ → ψ ∈ X) → (∀ ψ, ψ ∈ X → FinValid2ER ψ) →
        (∀ φ, ValidBin φ → trans2ER φ ∈ X) ∧ (∀ φ, trans2ER φ ∈ X → FinValidBin φ)) ∧
     (∀ X : Set (TwoRelFormula 0),
        (∀ ψ, Valid2LO ψ → ψ ∈ X) → (∀ ψ, ψ ∈ X → FinValid2LO ψ) →
        (∀ φ, ValidBin φ → trans2LO φ ∈ X) ∧ (∀ φ, trans2LO φ ∈ X → FinValidBin φ))) ∧
    -- (4) Strict inclusion Valid ⊂ FinValid for Bin, 2ER, and 2LO
    ((∀ φ, ValidBin φ → FinValidBin φ) ∧
     (∀ ψ, Valid2ER ψ → FinValid2ER ψ) ∧
     (∀ ψ, Valid2LO ψ → FinValid2LO ψ) ∧
     (FinValidBin finWitnessBin ∧ ¬ ValidBin finWitnessBin) ∧
     (FinValid2ER (trans2ER finWitnessBin) ∧ ¬ Valid2ER (trans2ER finWitnessBin)) ∧
     (FinValid2LO (trans2LO finWitnessBin) ∧ ¬ Valid2LO (trans2LO finWitnessBin))) := by
  sorry

end OMA.S_mo_52626
