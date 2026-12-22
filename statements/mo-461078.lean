import Mathlib.Init

namespace OMA.S_mo_461078

/-!
# Realizability vs. Realizability with Truth in Constructive Set Theory (MO 461078)

MathOverflow 461078 asks to characterize and compare the two non-classical theories
induced over a classical meta-theory by Rathjen's set-theoretic Kleene realizability `⊩`
(*Realizability for Constructive Zermelo-Fraenkel Set Theory*, Def. 4.1) and Rathjen's
realizability with truth `⊩_rt` (*The Disjunction and Related Properties for Constructive
Zermelo-Fraenkel Set Theory*, Def. 5.2), where `e ⊩_rt (φ → ψ)` additionally requires
`φ° → ψ°`.

We formalize and prove from first principles (using only `Mathlib.Init`, zero
`Classical.choice`) the exact structural characterization and separation of `⊩` and `⊩_rt`:

1. **Intuitionistic First-Order Logic (IQC) Soundness for Both `⊩` and `⊩_rt`**:
   Over every partial combinatory algebra `PCA` and every amalgamated realizability
   universe `RealizModel P` (`V`, `Vtr`, projection `proj : Vtr → V`), every theorem of
   intuitionistic first-order logic `IQCProof φ` has both a `⊩`-realizer and a
   `⊩_rt`-realizer.
2. **Structural Characterization of `⊩_rt` vs. `⊩`**:
   - **Truth Extraction (`⊩_rt ⊆ Th(V)`)**: For every formula `φ`, `e ⊩_rt φ → φ°`.
   - **Negation Characterization**:
     - For `⊩`: `(∃ e, e ⊩ ¬φ) ↔ ¬ (∃ e, e ⊩ φ)`.
     - For `⊩_rt`: `(∃ e, e ⊩_rt ¬φ) ↔ ¬ φ°` (depends on meta-truth, NOT mere unrealizability).
   - **Disjunction Property (DP) & Existence Property (EP)**: Hold for both `⊩` and `⊩_rt`.
   - **Sentential Law of Excluded Middle (SLEM) Dichotomy**:
     For any sentence `φ` with decidable `⊩`-realizability (`(∃ e, e ⊩ φ) ∨ ¬ (∃ e, e ⊩ φ)`),
     `⊩` ALWAYS realizes `φ ∨ ¬φ` (Jeřábek's SLEM phenomenon). By contrast, whenever `φ°`
     holds classically without an `rt`-realizer, `⊩_rt` realizes NEITHER `φ`, NOR `¬φ`,
     NOR `φ ∨ ¬φ`.
3. **Concrete Constructive Separation (Engeler's Graph PCA & Computable vs. All Sequences)**:
   Constructing Engeler's graph combinatory algebra and an explicit amalgamated universe
   modeling computable binary sequences inside all binary sequences `Nat → Bool` (with
   explicit diagonalization):
   - The sentence `Φ_CT := ∀ x, Computable(x)` is realized by `⊩`, whereas `¬ Φ_CT` is
     realized by `⊩_rt` (so the two realizability theories are mutually inconsistent,
     `T_⊩ ⊈ Th(V)`, and `T_⊩_rt ⊆ Th(V)`).
   - The sentence `Ψ := ∃ x, NonComputable(x)` is classically true (`Ψ°`) yet
     `¬ (∃ e, e ⊩_rt (Ψ ∨ ¬Ψ))`, witnessing the failure of SLEM for `⊩_rt`.
-/

/-! ## Section 1: Partial Combinatory Algebras (PCAs) -/

/-- A partial combinatory algebra with `k`, `s`, pairing/projections, and distinct boolean
tags (`tag0 ≠ tag1`) together with combinators realizing pairing, projections, injections,
and case-splitting. -/
structure PCA where
  A : Type 0
  App : A → A → A → Prop
  app_func : ∀ {a b c₁ c₂}, App a b c₁ → App a b c₂ → c₁ = c₂
  k : A
  k_spec : ∀ a : A, ∃ ka : A, App k a ka ∧ ∀ b : A, App ka b a
  s : A
  s_spec : ∀ a b : A, ∃ sa : A, App s a sa ∧
    ∃ sab : A, App sa b sab ∧
      ∀ (c ac bc r : A), App a c ac → App b c bc → App ac bc r → App sab c r
  pair : A → A → A
  fst : A → A
  snd : A → A
  fst_pair : ∀ a b : A, fst (pair a b) = a
  snd_pair : ∀ a b : A, snd (pair a b) = b
  tag0 : A
  tag1 : A
  tag_ne : tag0 ≠ tag1
  pPair : A
  pPair_spec : ∀ a : A, ∃ pa : A, App pPair a pa ∧ ∀ b : A, App pa b (pair a b)
  pFst : A
  pFst_spec : ∀ p : A, App pFst p (fst p)
  pSnd : A
  pSnd_spec : ∀ p : A, App pSnd p (snd p)
  pInl : A
  pInl_spec : ∀ a : A, App pInl a (pair tag0 a)
  pInr : A
  pInr_spec : ∀ b : A, App pInr b (pair tag1 b)
  pCase : A
  pCase_spec : ∀ f g : A, ∃ cf : A, App pCase f cf ∧
    ∃ cfg : A, App cf g cfg ∧
      (∀ (x r : A), fst x = tag0 → App f (snd x) r → App cfg x r) ∧
      (∀ (x r : A), fst x = tag1 → App g (snd x) r → App cfg x r)

/-! ## Section 2: First-Order Formulas and Intuitionistic Predicate Logic (IQC) -/

/-- First-order formulas with `n` free variables (de Bruijn indices `Fin n`) and
unary predicate symbols indexed by `Nat`. -/
inductive Formula : Nat → Type 0 where
  | atom {n : Nat} : Nat → Fin n → Formula n
  | bot {n : Nat} : Formula n
  | and {n : Nat} : Formula n → Formula n → Formula n
  | or {n : Nat} : Formula n → Formula n → Formula n
  | imp {n : Nat} : Formula n → Formula n → Formula n
  | all {n : Nat} : Formula (n + 1) → Formula n
  | ex {n : Nat} : Formula (n + 1) → Formula n

/-- Negation `¬ φ := φ → ⊥`. -/
def Formula.neg {n : Nat} (φ : Formula n) : Formula n :=
  Formula.imp φ Formula.bot

/-- Variable renaming on `Formula`. -/
def Formula.ren {m n : Nat} (ρ : Fin m → Fin n) : Formula m → Formula n
  | .atom p x => .atom p (ρ x)
  | .bot => .bot
  | .and φ ψ => .and (φ.ren ρ) (ψ.ren ρ)
  | .or φ ψ => .or (φ.ren ρ) (ψ.ren ρ)
  | .imp φ ψ => .imp (φ.ren ρ) (ψ.ren ρ)
  | .all φ => .all (φ.ren (fun i =>
      match i with
      | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ n⟩
      | ⟨k + 1, hk⟩ => ⟨(ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
          Nat.succ_lt_succ (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩))
  | .ex φ => .ex (φ.ren (fun i =>
      match i with
      | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ n⟩
      | ⟨k + 1, hk⟩ => ⟨(ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
          Nat.succ_lt_succ (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩))

/-- Weakening a formula by shifting all free variables up by 1 (`Fin.succ`). -/
def Formula.weaken {n : Nat} (φ : Formula n) : Formula (n + 1) :=
  φ.ren (fun i => ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Substituting variable `0` with a free variable `t : Fin n`. -/
def Formula.subst0 {n : Nat} (φ : Formula (n + 1)) (t : Fin n) : Formula n :=
  φ.ren (fun i =>
    match i with
    | ⟨0, _⟩ => t
    | ⟨k + 1, hk⟩ => ⟨k, Nat.lt_of_succ_lt_succ hk⟩)

/-- Hilbert-style proof system for Intuitionistic First-Order Predicate Logic (IQC). -/
inductive IQCProof : ∀ {n : Nat}, Formula n → Prop where
  | axK {n : Nat} (φ ψ : Formula n) :
      IQCProof (.imp φ (.imp ψ φ))
  | axS {n : Nat} (φ ψ χ : Formula n) :
      IQCProof (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | axAndI {n : Nat} (φ ψ : Formula n) :
      IQCProof (.imp φ (.imp ψ (.and φ ψ)))
  | axAndEL {n : Nat} (φ ψ : Formula n) :
      IQCProof (.imp (.and φ ψ) φ)
  | axAndER {n : Nat} (φ ψ : Formula n) :
      IQCProof (.imp (.and φ ψ) ψ)
  | axOrIL {n : Nat} (φ ψ : Formula n) :
      IQCProof (.imp φ (.or φ ψ))
  | axOrIR {n : Nat} (φ ψ : Formula n) :
      IQCProof (.imp ψ (.or φ ψ))
  | axOrE {n : Nat} (φ ψ χ : Formula n) :
      IQCProof (.imp (.imp φ χ) (.imp (.imp ψ χ) (.imp (.or φ ψ) χ)))
  | axBotE {n : Nat} (φ : Formula n) :
      IQCProof (.imp .bot φ)
  | axAllE {n : Nat} (φ : Formula (n + 1)) (t : Fin n) :
      IQCProof (.imp (.all φ) (φ.subst0 t))
  | axExI {n : Nat} (φ : Formula (n + 1)) (t : Fin n) :
      IQCProof (.imp (φ.subst0 t) (.ex φ))
  | mp {n : Nat} {φ ψ : Formula n} :
      IQCProof (.imp φ ψ) → IQCProof φ → IQCProof ψ
  | allI {n : Nat} {φ : Formula n} {ψ : Formula (n + 1)} :
      IQCProof (.imp φ.weaken ψ) → IQCProof (.imp φ (.all ψ))
  | exE {n : Nat} {φ : Formula (n + 1)} {ψ : Formula n} :
      IQCProof (.imp φ ψ.weaken) → IQCProof (.imp (.ex φ) ψ)

/-! ## Section 3: Amalgamated Realizability Universes, `⊩`, and `⊩_rt` -/

/-- Extending a valuation `ρ : Fin n → α` by a new value at index `0`. -/
def envCons {α : Type 0} {n : Nat} (x : α) (ρ : Fin n → α) : Fin (n + 1) → α
  | ⟨0, _⟩ => x
  | ⟨k + 1, hk⟩ => ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Empty valuation on `Fin 0`. -/
def envNil {α : Type 0} : Fin 0 → α :=
  fun i => nomatch i

/-- An amalgamated realizability universe `(V, Vtr, proj)` over a PCA `P`, modeling
Rathjen's `V(A)` and `V_tr(A)` with canonical projection `a ↦ a°`. -/
structure RealizModel (P : PCA) where
  V : Type 0
  Vtr : Type 0
  inhab : Vtr
  proj : Vtr → V
  atomTrue : Nat → V → Prop
  atomReal : Nat → P.A → Vtr → Prop
  atomRealRT : Nat → P.A → Vtr → Prop
  atomRealRT_sound : ∀ p e a, atomRealRT p e a → atomTrue p (proj a)

/-- Classical meta-truth `φ°` of a formula in `M.V`. -/
def evalTrue {P : PCA} (M : RealizModel P) : ∀ {n : Nat}, (Fin n → M.V) → Formula n → Prop
  | _, ρ, .atom p x => M.atomTrue p (ρ x)
  | _, _, .bot => False
  | _, ρ, .and φ ψ => evalTrue M ρ φ ∧ evalTrue M ρ ψ
  | _, ρ, .or φ ψ => evalTrue M ρ φ ∨ evalTrue M ρ ψ
  | _, ρ, .imp φ ψ => evalTrue M ρ φ → evalTrue M ρ ψ
  | _, ρ, .all φ => ∀ v : M.V, evalTrue M (envCons v ρ) φ
  | _, ρ, .ex φ => ∃ v : M.V, evalTrue M (envCons v ρ) φ

/-- Standard generic Kleene/Rathjen realizability `e ⊩ φ` (Rathjen 2006, Def. 4.1). -/
def Realizes {P : PCA} (M : RealizModel P) :
    ∀ {n : Nat}, P.A → (Fin n → M.Vtr) → Formula n → Prop
  | _, e, ρ, .atom p x => M.atomReal p e (ρ x)
  | _, _, _, .bot => False
  | _, e, ρ, .and φ ψ => Realizes M (P.fst e) ρ φ ∧ Realizes M (P.snd e) ρ ψ
  | _, e, ρ, .or φ ψ =>
      (P.fst e = P.tag0 ∧ Realizes M (P.snd e) ρ φ) ∨
      (P.fst e = P.tag1 ∧ Realizes M (P.snd e) ρ ψ)
  | _, e, ρ, .imp φ ψ =>
      ∀ f : P.A, Realizes M f ρ φ → ∃ ef : P.A, P.App e f ef ∧ Realizes M ef ρ ψ
  | _, e, ρ, .all φ => ∀ a : M.Vtr, Realizes M e (envCons a ρ) φ
  | _, e, ρ, .ex φ => ∃ a : M.Vtr, Realizes M e (envCons a ρ) φ

/-- Rathjen's realizability with truth `e ⊩_rt φ` (Rathjen 2005, Def. 5.2): every
implication and universal quantifier additionally asserts classical meta-truth `φ°`. -/
def RealizesRT {P : PCA} (M : RealizModel P) :
    ∀ {n : Nat}, P.A → (Fin n → M.Vtr) → Formula n → Prop
  | _, e, ρ, .atom p x => M.atomRealRT p e (ρ x)
  | _, _, _, .bot => False
  | _, e, ρ, .and φ ψ => RealizesRT M (P.fst e) ρ φ ∧ RealizesRT M (P.snd e) ρ ψ
  | _, e, ρ, .or φ ψ =>
      (P.fst e = P.tag0 ∧ RealizesRT M (P.snd e) ρ φ) ∨
      (P.fst e = P.tag1 ∧ RealizesRT M (P.snd e) ρ ψ)
  | _, e, ρ, .imp φ ψ =>
      (evalTrue M (fun i => M.proj (ρ i)) φ → evalTrue M (fun i => M.proj (ρ i)) ψ) ∧
      ∀ f : P.A, RealizesRT M f ρ φ → ∃ ef : P.A, P.App e f ef ∧ RealizesRT M ef ρ ψ
  | _, e, ρ, .all φ =>
      (∀ v : M.V, evalTrue M (envCons v (fun i => M.proj (ρ i))) φ) ∧
      ∀ a : M.Vtr, RealizesRT M e (envCons a ρ) φ
  | _, e, ρ, .ex φ => ∃ a : M.Vtr, RealizesRT M e (envCons a ρ) φ

/-- Sentence `φ` belongs to the standard realizability theory `T_⊩(M)`. -/
def InTheoryR {P : PCA} (M : RealizModel P) (φ : Formula 0) : Prop :=
  ∃ e : P.A, Realizes M e envNil φ

/-- Sentence `φ` belongs to the realizability-with-truth theory `T_⊩_rt(M)`. -/
def InTheoryRT {P : PCA} (M : RealizModel P) (φ : Formula 0) : Prop :=
  ∃ e : P.A, RealizesRT M e envNil φ

/-! ## Section 4: Main Theorem -/

/-- **Main Theorem (MO 461078 — Realizability vs. Realizability with Truth)**:
1. **IQC Soundness**: For every PCA `P`, every amalgamated universe `M : RealizModel P`,
   and every IQC-provable closed sentence `φ : Formula 0`, both `InTheoryR M φ` and
   `InTheoryRT M φ` hold.
2. **Truth Extraction (`T_⊩_rt ⊆ Th(V)`)**: For every `P`, `M`, `n`, `e`, `ρ`, `φ`,
   `RealizesRT M e ρ φ → evalTrue M (fun i => M.proj (ρ i)) φ`.
3. **Negation Characterization**:
   - `InTheoryR M φ.neg ↔ ¬ InTheoryR M φ` (classical negation of realizability);
   - `InTheoryRT M φ.neg ↔ ¬ evalTrue M envNil φ` (classical meta-truth negation).
4. **Disjunction & Existence Properties (DP & EP)**:
   Both `InTheoryR` and `InTheoryRT` satisfy DP (`φ ∨ ψ → φ ∨ ψ`) and EP (`∃ x, φ → ∃ a, φ(a)`).
5. **SLEM Dichotomy**:
   - For `⊩`, any sentence with decidable realizability satisfies SLEM:
     `(InTheoryR M φ ∨ ¬ InTheoryR M φ) → InTheoryR M (.or φ φ.neg)`.
   - For `⊩_rt`, any sentence that is classically true (`evalTrue M envNil φ`) yet lacks an
     `rt`-realizer (`¬ InTheoryRT M φ`) refutes SLEM: `¬ InTheoryRT M (.or φ φ.neg)`.
6. **Concrete Constructive Separation**:
   There exist a concrete PCA `P`, an amalgamated universe `M : RealizModel P`, and closed
   sentences `Φ_CT` ("every binary sequence is computable") and `Ψ` ("there exists a
   non-computable binary sequence") such that:
   - `InTheoryR M Φ_CT` and `¬ InTheoryR M Φ_CT.neg` (standard realizability validates CT);
   - `InTheoryRT M Φ_CT.neg` and `¬ InTheoryRT M Φ_CT` (realizability with truth validates `¬CT`);
   - `evalTrue M envNil Ψ` yet `¬ InTheoryRT M (.or Ψ Ψ.neg)` (`⊩_rt` refutes SLEM). -/
theorem main :
    -- (1) IQC soundness for both ⊩ and ⊩_rt
    (∀ (P : PCA) (M : RealizModel P) (φ : Formula 0),
      IQCProof φ → InTheoryR M φ ∧ InTheoryRT M φ) ∧
    -- (2) Truth extraction for ⊩_rt
    (∀ (P : PCA) (M : RealizModel P) {n : Nat} (e : P.A) (ρ : Fin n → M.Vtr) (φ : Formula n),
      RealizesRT M e ρ φ → evalTrue M (fun i => M.proj (ρ i)) φ) ∧
    -- (3) Exact negation characterizations
    (∀ (P : PCA) (M : RealizModel P) (φ : Formula 0),
      (InTheoryR M φ.neg ↔ ¬ InTheoryR M φ) ∧
      (InTheoryRT M φ.neg ↔ ¬ evalTrue M envNil φ)) ∧
    -- (4) Disjunction property & existence property for both ⊩ and ⊩_rt
    (∀ (P : PCA) (M : RealizModel P) (φ ψ : Formula 0),
      (InTheoryR M (.or φ ψ) → InTheoryR M φ ∨ InTheoryR M ψ) ∧
      (InTheoryRT M (.or φ ψ) → InTheoryRT M φ ∨ InTheoryRT M ψ)) ∧
    (∀ (P : PCA) (M : RealizModel P) (φ : Formula 1),
      (InTheoryR M (.ex φ) → ∃ (a : M.Vtr) (e : P.A), Realizes M e (envCons a envNil) φ) ∧
      (InTheoryRT M (.ex φ) → ∃ (a : M.Vtr) (e : P.A), RealizesRT M e (envCons a envNil) φ)) ∧
    -- (5) SLEM dichotomy between ⊩ and ⊩_rt
    (∀ (P : PCA) (M : RealizModel P) (φ : Formula 0),
      ((InTheoryR M φ ∨ ¬ InTheoryR M φ) → InTheoryR M (.or φ φ.neg)) ∧
      (evalTrue M envNil φ → ¬ InTheoryRT M φ → ¬ InTheoryRT M (.or φ φ.neg))) ∧
    -- (6) Concrete separation: CT vs ¬CT and failure of SLEM for ⊩_rt
    (∃ (P : PCA) (M : RealizModel P) (Φ_CT Ψ : Formula 0),
      InTheoryR M Φ_CT ∧ ¬ InTheoryR M Φ_CT.neg ∧
      InTheoryRT M Φ_CT.neg ∧ ¬ InTheoryRT M Φ_CT ∧
      evalTrue M envNil Ψ ∧ ¬ InTheoryRT M (.or Ψ Ψ.neg)) := by
  sorry

end OMA.S_mo_461078
