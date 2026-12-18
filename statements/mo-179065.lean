import Mathlib.Logic.Basic

/-!
# Statement for MathOverflow 179065:
Is there a "hereditary" construction for `L`?

We formalize from first principles:
1. **Universal characterization of the hereditary operator `H(C) = { y | TC({y}) ⊆ C }`**:
   In any extensional membership structure `(U, ∈)`, `Hereditary C` is the unique largest
   transitive subclass of `C` (deflationary, transitive, idempotent, monotone, Galois
   characterization). Consequently, for any transitive class `T`, `Hereditary C = T` holds
   if and only if `T ⊆ C` and every transitive subclass of `C` is contained in `T`.
2. **First-order definability `Def1`, constructible hierarchy `L_n`, and automorphisms**:
   Using a genuine first-order language of set theory (`FOFormula` with de Bruijn indices)
   and Tarski satisfaction `Satisfies`, we define parametric first-order definability
   `Def1 M`, parameter-free global definability `GlobalOD`, and the finite-stage
   constructible hierarchy `LStage n` with union `LOmega = ⋃_n L_n`. We prove transitivity
   and cumulativity of `L_n`, `Hereditary LOmega = LOmega`, bottom-up minimality of `LOmega`,
   and invariance of `LOmega` and `GlobalOD` under all membership automorphisms.
3. **Concrete hereditarily finite universe `hfModel` (`V_ω` via Ackermann coding)**:
   Extensional and well-founded, with strict hierarchy ascent `L_0 ⊂neq L_1 ⊂neq L_2 ⊂neq L_3`
   and exhaustion `∀ x, LOmega hfModel x`.
4. **Concrete extensional well-founded universe `omegaModel` (`V_ω ∪ {ω, {ω}}`)**:
   - Exact identification `LOmega omegaModel x ↔ ∃ n, x = Sum.inl n`.
   - Sharp separation `L_ω ⊂neq HOD = Hereditary GlobalOD`: both `ω` and `{ω}` belong to
     `Hereditary (GlobalOD omegaModel)` yet lie outside `LOmega omegaModel`.
   - Positive hereditary construction strictly above `L_ω`: the class `FinDef` of sets
     first-order definable over a finite domain strictly contains `LOmega omegaModel`
     (witnessed by `{ω}`), yet its hereditary subclass recovers `LOmega omegaModel` exactly.
-/

namespace OMA.S_mo_179065

/-! ## Section 1: Membership Structures, Transitive Closure, and the Hereditary Operator -/

/-- An extensional membership structure `(U, ∈)`. -/
structure MemStruct where
  U : Type
  mem : U → U → Prop
  ext : ∀ x y : U, (∀ z : U, mem z x ↔ mem z y) → x = y

/-- A class `M` is transitive if every member of an element of `M` belongs to `M`. -/
def IsTransitive (S : MemStruct) (M : S.U → Prop) : Prop :=
  ∀ x y : S.U, M y → S.mem x y → M x

/-- Strict transitive closure `x ∈ TC(y)` of the membership relation. -/
inductive InTC (S : MemStruct) : S.U → S.U → Prop
  | base {x y : S.U} : S.mem x y → InTC S x y
  | step {x z y : S.U} : S.mem x z → InTC S z y → InTC S x y

/-- Reflexive-transitive closure `x ∈ TC({y})`. -/
def InTCRefl (S : MemStruct) (x y : S.U) : Prop :=
  x = y ∨ InTC S x y

/-- The hereditary subclass `H(C) = { y | TC({y}) ⊆ C }`. -/
def Hereditary (S : MemStruct) (C : S.U → Prop) : S.U → Prop :=
  fun y => ∀ x : S.U, InTCRefl S x y → C x

/-- An automorphism of an extensional membership structure. -/
structure MemAut (S : MemStruct) where
  toFun : S.U → S.U
  invFun : S.U → S.U
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  map_mem : ∀ x y, S.mem (toFun x) (toFun y) ↔ S.mem x y

/-! ## Section 2: First-Order Language of Set Theory, `Def1`, `LStage`, and `GlobalOD` -/

/-- First-order formulas in the language of set theory `{=, ∈}` with free variables in `Fin n`. -/
inductive FOFormula : Nat → Type
  | eq {n : Nat} : Fin n → Fin n → FOFormula n
  | mem {n : Nat} : Fin n → Fin n → FOFormula n
  | bot {n : Nat} : FOFormula n
  | imp {n : Nat} : FOFormula n → FOFormula n → FOFormula n
  | all {n : Nat} : FOFormula (n + 1) → FOFormula n

/-- Extend a variable assignment `Fin n → α` by prepending a value at index `0`. -/
def envCons {α : Type} {n : Nat} (a : α) (env : Fin n → α) : Fin (n + 1) → α :=
  fun i => match i with
    | ⟨0, _⟩ => a
    | ⟨k + 1, hk⟩ => env ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Tarski satisfaction `(M, ∈) ⊨ φ[env]` relativized to a class `M ⊆ U`. -/
def Satisfies (S : MemStruct) (M : S.U → Prop) :
    ∀ {n : Nat}, (Fin n → S.U) → FOFormula n → Prop
  | _, env, .eq i j => env i = env j
  | _, env, .mem i j => S.mem (env i) (env j)
  | _, _, .bot => False
  | _, env, .imp φ ψ => Satisfies S M env φ → Satisfies S M env ψ
  | _, env, .all φ => ∀ a : S.U, M a → Satisfies S M (envCons a env) φ

/-- First-order definability with parameters over `(M, ∈)`:
`x ∈ Def1(M)` iff `x ⊆ M` and `x = { z ∈ M | (M, ∈) ⊨ φ(z, p_0, ..., p_{k-1}) }`. -/
def Def1 (S : MemStruct) (M : S.U → Prop) (x : S.U) : Prop :=
  (∀ z : S.U, S.mem z x → M z) ∧
  ∃ (k : Nat) (p : Fin k → S.U) (φ : FOFormula (k + 1)),
    (∀ i : Fin k, M (p i)) ∧
    ∀ z : S.U, M z → (S.mem z x ↔ Satisfies S M (envCons z p) φ)

/-- Finite stages of Gödel's constructible hierarchy: `L_0 = ∅`, `L_{n+1} = Def1(L_n)`. -/
def LStage (S : MemStruct) : Nat → (S.U → Prop)
  | 0 => fun _ => False
  | n + 1 => Def1 S (LStage S n)

/-- Union of all finite constructible stages `L_ω = ⋃_{n : Nat} L_n`. -/
def LOmega (S : MemStruct) (x : S.U) : Prop :=
  ∃ n : Nat, LStage S n x

/-- Parameter-free global definability (`OD` in `(U, ∈)`):
`x` is the unique element of `U` satisfying a parameter-free first-order formula `φ(v_0)`. -/
def GlobalOD (S : MemStruct) (x : S.U) : Prop :=
  ∃ φ : FOFormula 1,
    Satisfies S (fun _ => True) (fun _ => x) φ ∧
    ∀ y : S.U, Satisfies S (fun _ => True) (fun _ => y) φ → y = x

/-- Sets that are first-order definable over some finite domain `l : List U`. -/
def FinDef (S : MemStruct) (x : S.U) : Prop :=
  ∃ l : List S.U, Def1 S (fun z => z ∈ l) x

/-! ## Section 3: Concrete Models `hfModel` (`V_ω`) and `omegaModel` (`V_ω ∪ {ω, {ω}}`) -/

/-- Ackermann bit-membership on `Nat`: `a ∈_Ack b` iff bit `a` of `b` is `1`. -/
def ackMem (a b : Nat) : Prop :=
  (b / 2 ^ a) % 2 = 1

/-- Von Neumann finite ordinals encoded inside `Nat` under Ackermann membership. -/
def vnOrd : Nat → Nat
  | 0 => 0
  | k + 1 => vnOrd k + 2 ^ (vnOrd k)

/-- The standard hereditarily finite set universe `V_ω` (Ackermann coding on `Nat`). -/
def hfModel : MemStruct where
  U := Nat
  mem := ackMem
  ext := fun x y h => by
    induction x using Nat.strongRecOn generalizing y with
    | ind x ih =>
      by_cases hx0 : x = 0
      · subst hx0
        by_cases hy0 : y = 0
        · exact hy0.symm
        · exfalso
          have hpos : 0 < y := Nat.pos_of_ne_zero hy0
          have hex : ∀ m : Nat, 0 < m → ∃ a : Nat, ackMem a m := by
            intro m
            induction m using Nat.strongRecOn with
            | ind m ihm =>
              intro hm
              by_cases hmod : m % 2 = 1
              · exact ⟨0, by unfold ackMem; simp [hmod]⟩
              · have hm2 : 0 < m / 2 := by omega
                have hlt : m / 2 < m := by omega
                rcases ihm (m / 2) hlt hm2 with ⟨a, ha⟩
                refine ⟨a + 1, ?_⟩
                unfold ackMem at ha ⊢
                rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
                exact ha
          rcases hex y hpos with ⟨a, ha⟩
          have h0 := (h a).mpr ha
          unfold ackMem at h0
          simp at h0
      · have hdiv_lt : x / 2 < x := by omega
        have hdiv_eq : x / 2 = y / 2 := ih (x / 2) hdiv_lt (y / 2) (fun a => by
          have ha := h (a + 1)
          unfold ackMem at ha ⊢
          rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul,
            ← Nat.div_div_eq_div_mul] at ha
          exact ha)
        have hmod_iff : x % 2 = 1 ↔ y % 2 = 1 := by
          have h0 := h 0
          unfold ackMem at h0
          simp at h0
          exact h0
        have hmod_eq : x % 2 = y % 2 := by omega
        omega

/-- Membership relation on `V_ω ∪ {ω, {ω}}` represented by `Nat ⊕ Bool`
(`Sum.inl n` = Ackermann HF set `n`, `Sum.inr false` = `ω`, `Sum.inr true` = `{ω}`). -/
def omegaMem : (Nat ⊕ Bool) → (Nat ⊕ Bool) → Prop
  | Sum.inl a, Sum.inl b => ackMem a b
  | Sum.inl a, Sum.inr false => ∃ k : Nat, a = vnOrd k
  | Sum.inr false, Sum.inr true => True
  | _, _ => False

/-- Concrete extensional well-founded universe `V_ω ∪ {ω, {ω}}`. -/
def omegaModel : MemStruct where
  U := Nat ⊕ Bool
  mem := omegaMem
  ext := fun x y h => by
    have hvn_ge : ∀ k : Nat, k ≤ vnOrd k := by
      intro k
      induction k with
      | zero => exact Nat.le_refl 0
      | succ k ih =>
        have hpow : 0 < 2 ^ (vnOrd k) := Nat.two_pow_pos (vnOrd k)
        dsimp only [vnOrd]
        omega
    have hpow_gt : ∀ m : Nat, m < 2 ^ m := by
      intro m
      induction m with
      | zero => exact Nat.zero_lt_one
      | succ m ihm => rw [Nat.pow_succ]; omega
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        exact congrArg Sum.inl (hfModel.ext a b (fun z => h (Sum.inl z)))
      | inr flag =>
        cases flag with
        | false =>
          exfalso
          have hmem : omegaMem (Sum.inl (vnOrd (a + 1))) (Sum.inr false) := ⟨a + 1, rfl⟩
          have ha := (h (Sum.inl (vnOrd (a + 1)))).mpr hmem
          dsimp only [omegaMem, ackMem] at ha
          have hlt : a < 2 ^ vnOrd (a + 1) := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (hvn_ge (a + 1)))
            (Nat.le_of_lt (hpow_gt (vnOrd (a + 1))))
          rw [Nat.div_eq_of_lt hlt] at ha
          simp at ha
        | true =>
          exfalso
          have hmem : omegaMem (Sum.inr false) (Sum.inr true) := trivial
          exact (h (Sum.inr false)).mpr hmem
    | inr fx =>
      cases y with
      | inl b =>
        cases fx with
        | false =>
          exfalso
          have hmem : omegaMem (Sum.inl (vnOrd (b + 1))) (Sum.inr false) := ⟨b + 1, rfl⟩
          have hb := (h (Sum.inl (vnOrd (b + 1)))).mp hmem
          dsimp only [omegaMem, ackMem] at hb
          have hlt : b < 2 ^ vnOrd (b + 1) := Nat.lt_of_lt_of_le (Nat.lt_of_succ_le (hvn_ge (b + 1)))
            (Nat.le_of_lt (hpow_gt (vnOrd (b + 1))))
          rw [Nat.div_eq_of_lt hlt] at hb
          simp at hb
        | true =>
          exfalso
          have hmem : omegaMem (Sum.inr false) (Sum.inr true) := trivial
          exact (h (Sum.inr false)).mp hmem
      | inr fy =>
        cases fx <;> cases fy
        · rfl
        · exfalso; exact (h (Sum.inr false)).mpr trivial
        · exfalso; exact (h (Sum.inr false)).mp trivial
        · rfl

/-! ## Section 4: Main Theorem -/

/-- Complete first-principles characterization of hereditary constructions of `L` (mo-179065). -/
theorem main :
    -- Part 1: Universal properties of the hereditary operator `H(C)`
    (∀ (S : MemStruct) (C : S.U → Prop),
      (∀ x, Hereditary S C x → C x) ∧
      IsTransitive S (Hereditary S C) ∧
      (∀ T : S.U → Prop, IsTransitive S T →
        ((∀ x, T x → C x) ↔ (∀ x, T x → Hereditary S C x))) ∧
      (∀ x, Hereditary S (Hereditary S C) x ↔ Hereditary S C x) ∧
      (∀ C2 : S.U → Prop, (∀ x, C x → C2 x) →
        ∀ x, Hereditary S C x → Hereditary S C2 x) ∧
      (∀ T : S.U → Prop, IsTransitive S T →
        ((∀ x, Hereditary S C x ↔ T x) ↔
          (∀ x, T x → C x) ∧
          (∀ R : S.U → Prop, IsTransitive S R → (∀ x, R x → C x) → ∀ x, R x → T x)))) ∧
    -- Part 2: First-order definability `Def1`, constructible hierarchy `L_n`, minimality, & automorphisms
    (∀ (S : MemStruct),
      (∀ M : S.U → Prop, IsTransitive S M →
        (∀ x, M x → Def1 S M x) ∧ IsTransitive S (Def1 S M)) ∧
      (∀ n : Nat, IsTransitive S (LStage S n)) ∧
      (∀ m n : Nat, m ≤ n → ∀ x, LStage S m x → LStage S n x) ∧
      IsTransitive S (LOmega S) ∧
      (∀ x, Hereditary S (LOmega S) x ↔ LOmega S x) ∧
      (∀ T : S.U → Prop,
        (∀ M : S.U → Prop, (∀ y, M y → T y) → ∀ x, Def1 S M x → T x) →
        ∀ x, LOmega S x → T x) ∧
      (∀ (σ : MemAut S),
        (∀ x, LOmega S x → σ.toFun x = x) ∧
        (∀ x, GlobalOD S x → σ.toFun x = x))) ∧
    -- Part 3: Concrete hereditarily finite universe `hfModel = V_ω`
    ((∀ x : hfModel.U, Acc hfModel.mem x) ∧
     (¬ LStage hfModel 0 (0 : Nat) ∧ LStage hfModel 1 (0 : Nat)) ∧
     (¬ LStage hfModel 1 (1 : Nat) ∧ LStage hfModel 2 (1 : Nat)) ∧
     (¬ LStage hfModel 2 (2 : Nat) ∧ LStage hfModel 3 (2 : Nat)) ∧
     (∀ x : hfModel.U, LOmega hfModel x)) ∧
    -- Part 4: Concrete universe `omegaModel = V_ω ∪ {ω, {ω}}` (separation from HOD + positive hereditary construction)
    ((∀ x : omegaModel.U, Acc omegaModel.mem x) ∧
     (∀ x : omegaModel.U, LOmega omegaModel x ↔ ∃ n : Nat, x = Sum.inl n) ∧
     Hereditary omegaModel (GlobalOD omegaModel) (Sum.inr false) ∧
     Hereditary omegaModel (GlobalOD omegaModel) (Sum.inr true) ∧
     ¬ LOmega omegaModel (Sum.inr false) ∧
     ¬ LOmega omegaModel (Sum.inr true) ∧
     FinDef omegaModel (Sum.inr true) ∧
     (∀ x : omegaModel.U, Hereditary omegaModel (FinDef omegaModel) x ↔ LOmega omegaModel x)) := by
  sorry

end OMA.S_mo_179065
