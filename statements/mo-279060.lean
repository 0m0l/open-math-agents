import Mathlib.Init

/-!
An example for the question about teaching E-recursion before introducing
Normann schemes. In the uniform Σ₁ presentation a partial computation
that converges in an admissible set cannot change value in a larger one.
This even holds between arbitrary end-extensions when the same formula
defines partial functions in both structures. No admissibility axioms
are needed in that argument, and there is no totality assumption.
The proof uses bounded absoluteness and upward persistence, independently
of any list of basic schemes. We also give a uniform composition operation.
-/
namespace OMA.S_mo_279060

/-! ### Part 1: Set-Theoretic Structures, End-Extensions, and $\Delta_0 / \Sigma_1$ Syntax -/

/-- A set-theoretic structure `(Dom, mem)` satisfying extensionality. -/
structure SetModel where
  Dom : Type
  mem : Dom → Dom → Prop
  ext : ∀ x y : Dom, (∀ z : Dom, mem z x ↔ mem z y) → x = y

/-- A transitive end-extension `M ⊆_end N` between set models. -/
structure EndExtension (M N : SetModel) where
  emb : M.Dom → N.Dom
  inj : ∀ x y : M.Dom, emb x = emb y → x = y
  pres_mem : ∀ x y : M.Dom, M.mem x y ↔ N.mem (emb x) (emb y)
  end_ext : ∀ (a : M.Dom) (z : N.Dom), N.mem z (emb a) → ∃ z₀ : M.Dom, emb z₀ = z ∧ M.mem z₀ a

/-- Prepend a newly bound variable value to a de Bruijn environment `Nat → Dom`. -/
def consEnv {D : Type} (v : D) (env : Nat → D) : Nat → D
  | 0 => v
  | n + 1 => env n

/-- Standard 2-argument environment `(x, y)` with `env 0 = x` and `env (k + 1) = y`. -/
def env2 {D : Type} (x y : D) : Nat → D
  | 0 => x
  | _ + 1 => y

/-- Inductive syntax of bounded ($\Delta_0$) set-theoretic formulas with de Bruijn indices. -/
inductive Delta0Formula : Type where
  | eq : Nat → Nat → Delta0Formula
  | mem : Nat → Nat → Delta0Formula
  | not : Delta0Formula → Delta0Formula
  | and : Delta0Formula → Delta0Formula → Delta0Formula
  | or : Delta0Formula → Delta0Formula → Delta0Formula
  | bExists : Nat → Delta0Formula → Delta0Formula
  | bForall : Nat → Delta0Formula → Delta0Formula

/-- Inductive syntax of $\Sigma_1$ set-theoretic formulas (closing $\Delta_0$ under `∧`, `∨`,
bounded quantifiers, and unbounded existential quantification `uExists`). -/
inductive Sigma1Formula : Type where
  | ofDelta0 : Delta0Formula → Sigma1Formula
  | and : Sigma1Formula → Sigma1Formula → Sigma1Formula
  | or : Sigma1Formula → Sigma1Formula → Sigma1Formula
  | bExists : Nat → Sigma1Formula → Sigma1Formula
  | bForall : Nat → Sigma1Formula → Sigma1Formula
  | uExists : Sigma1Formula → Sigma1Formula

/-- Semantics of $\Delta_0$ formulas in a set model `M`. -/
def evalDelta0 (M : SetModel) : (Nat → M.Dom) → Delta0Formula → Prop
  | env, .eq i j => env i = env j
  | env, .mem i j => M.mem (env i) (env j)
  | env, .not φ => ¬ evalDelta0 M env φ
  | env, .and φ ψ => evalDelta0 M env φ ∧ evalDelta0 M env ψ
  | env, .or φ ψ => evalDelta0 M env φ ∨ evalDelta0 M env ψ
  | env, .bExists b φ => ∃ z : M.Dom, M.mem z (env b) ∧ evalDelta0 M (consEnv z env) φ
  | env, .bForall b φ => ∀ z : M.Dom, M.mem z (env b) → evalDelta0 M (consEnv z env) φ

/-- Semantics of $\Sigma_1$ formulas in a set model `M`. -/
def evalSigma1 (M : SetModel) : (Nat → M.Dom) → Sigma1Formula → Prop
  | env, .ofDelta0 φ => evalDelta0 M env φ
  | env, .and φ ψ => evalSigma1 M env φ ∧ evalSigma1 M env ψ
  | env, .or φ ψ => evalSigma1 M env φ ∨ evalSigma1 M env ψ
  | env, .bExists b φ => ∃ z : M.Dom, M.mem z (env b) ∧ evalSigma1 M (consEnv z env) φ
  | env, .bForall b φ => ∀ z : M.Dom, M.mem z (env b) → evalSigma1 M (consEnv z env) φ
  | env, .uExists φ => ∃ z : M.Dom, evalSigma1 M (consEnv z env) φ

/-- Lift a variable renaming under one binder. -/
def upRen (σ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => σ n + 1

/-- Parallel variable renaming on $\Delta_0$ formulas. -/
def substDelta0 (σ : Nat → Nat) : Delta0Formula → Delta0Formula
  | .eq i j => .eq (σ i) (σ j)
  | .mem i j => .mem (σ i) (σ j)
  | .not φ => .not (substDelta0 σ φ)
  | .and φ ψ => .and (substDelta0 σ φ) (substDelta0 σ ψ)
  | .or φ ψ => .or (substDelta0 σ φ) (substDelta0 σ ψ)
  | .bExists b φ => .bExists (σ b) (substDelta0 (upRen σ) φ)
  | .bForall b φ => .bForall (σ b) (substDelta0 (upRen σ) φ)

/-- Parallel variable renaming on $\Sigma_1$ formulas. -/
def substSigma1 (σ : Nat → Nat) : Sigma1Formula → Sigma1Formula
  | .ofDelta0 φ => .ofDelta0 (substDelta0 σ φ)
  | .and φ ψ => .and (substSigma1 σ φ) (substSigma1 σ ψ)
  | .or φ ψ => .or (substSigma1 σ φ) (substSigma1 σ ψ)
  | .bExists b φ => .bExists (σ b) (substSigma1 (upRen σ) φ)
  | .bForall b φ => .bForall (σ b) (substSigma1 (upRen σ) φ)
  | .uExists φ => .uExists (substSigma1 (upRen σ) φ)

/-- Syntactic composition of two binary $\Sigma_1$ graph formulas: `∃ z, ΦF(x, z) ∧ ΦG(z, y)`. -/
def compSigma1 (ΦF ΦG : Sigma1Formula) : Sigma1Formula :=
  .uExists (.and
    (substSigma1 (fun i => if i = 0 then 1 else 0) ΦF)
    (substSigma1 (fun i => if i = 0 then 0 else 2) ΦG))

def Graph (M : SetModel) (φ : Sigma1Formula) (x y : M.Dom) : Prop :=
  evalSigma1 M (env2 x y) φ

def Functional (M : SetModel) (φ : Sigma1Formula) : Prop :=
  ∀ x y z : M.Dom, Graph M φ x y → Graph M φ x z → y = z

theorem main :
    (∀ (M N : SetModel) (E : EndExtension M N) (φ : Sigma1Formula),
      Functional N φ → ∀ x y : M.Dom, Graph M φ x y →
      ∀ z : N.Dom, Graph N φ (E.emb x) z ↔ z = E.emb y) ∧
    (∀ φ ψ : Sigma1Formula, ∃ χ : Sigma1Formula, ∀ M : SetModel,
      (∀ x y : M.Dom, Graph M χ x y ↔ ∃ z : M.Dom, Graph M φ x z ∧ Graph M ψ z y) ∧
      (Functional M φ → Functional M ψ → Functional M χ)) := by
  sorry

end OMA.S_mo_279060
