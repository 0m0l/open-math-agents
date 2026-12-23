import OMAReductions.R_mo_483443_R2
import Mathlib.Computability.RE
import Mathlib.ModelTheory.Satisfiability

-- Reduction mo-483443.R2.H2.R1 of mo-483443.R2.H2
-- Splits the construction of a decidable expansion of (ℕ; +) with a non-collapsing
-- quantifier-alternation hierarchy into two independent halves:
--   H1: a purely relational complete r.e. expansion of (ℕ; <) with nonstandard
--       (n - 1)-block EF-indistinguishable witnesses separated at quantifier-block rank n.
--   H2: the Cégielski–Semenov super-sparse transfer theorem lifting any such relational
--       expansion of (ℕ; <) to a complete r.e. expansion of (ℕ; +) via k ↦ (k + 1)!,
--       preserving the non-collapsing quantifier-alternation hierarchy.

namespace OMA.R_mo_483443_R2_H2_R1

open FirstOrder OMA.S_mo_483443 OMA.R_mo_483443_R2

/-- Existence of a finite purely relational expansion of `(ℕ; <)` with a complete r.e.
axiomatization `T₀` such that, for every `n : ℕ`, some prenex unary formula of exact
quantifier-block rank `n` (with free variable `0`) separates two nonstandard elements `a, b`
(strictly above strictly increasing `<`-chains of every finite length) of some model `N ⊨ T₀`
that are indistinguishable in the `(n - 1)`-block alternation Ehrenfeucht-Fraïssé game
(both `∀`-first and `∃`-first directions `a → b`). -/
def H1 : Prop :=
  ∃ (L₀ : FirstOrder.Language.{0, 0}) (lt : L₀.Relations 2) (M₀ : L₀.Structure ℕ),
    letI : L₀.Structure ℕ := M₀
    (∀ k, IsEmpty (L₀.Functions k)) ∧
    Finite (Σ k, L₀.Relations k) ∧
    (∀ a : Fin 2 → ℕ, M₀.RelMap lt a ↔ a 0 < a 1) ∧
    ∃ (T₀ : L₀.Theory)
      (functionId : (k : ℕ) → L₀.Functions k → ℕ)
      (relationId : (k : ℕ) → L₀.Relations k → ℕ),
      (∀ k, Function.Injective (functionId k)) ∧
      (∀ k, Function.Injective (relationId k)) ∧
      ℕ ⊨ T₀ ∧
      T₀.IsComplete ∧
      REPred (fun code : List ℕ => ∃ φ ∈ T₀, sentenceCode functionId relationId φ = code) ∧
      ∀ n : ℕ, ∃ (φ : L₀.Formula (Fin 1)) (X : Type) (N : L₀.Structure X) (a b : X),
        letI : L₀.Structure X := N
        (0 : Fin 1) ∈ φ.freeVarFinset ∧ φ.IsPrenex ∧ quantifierBlocks none φ = n ∧
        X ⊨ T₀ ∧ (φ.Realize fun _ => a) ∧ ¬ (φ.Realize fun _ => b) ∧
        (∀ m : ℕ, ∃ chain : Fin (m + 1) → X,
          (∀ i j : Fin (m + 1), i < j → N.RelMap lt ![chain i, chain j]) ∧
          N.RelMap lt ![chain ⟨m, Nat.lt_succ_self m⟩, a] ∧
          N.RelMap lt ![chain ⟨m, Nat.lt_succ_self m⟩, b]) ∧
        ∀ r : ℕ, n = r + 1 →
          let atEq := fun {k : ℕ} (u v : Fin k → X) =>
            (∀ t₁ t₂ : L₀.Term (Fin 1 ⊕ Fin k),
              t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
              t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
            (∀ (m : ℕ) (rel : L₀.Relations m) (ts : Fin m → L₀.Term (Fin 1 ⊕ Fin k)),
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v)))
          let game := Nat.rec
            (motive := fun _ => Bool → ∀ k : ℕ, (Fin k → X) → (Fin k → X) → Prop)
            (fun _ _ u v => atEq u v)
            (fun _ ih startAll k u v =>
              if startAll then
                ∀ (m : ℕ) (w : Fin m → X), ∃ z : Fin m → X,
                  ih false (k + m) (Fin.append u z) (Fin.append v w)
              else
                ∀ (m : ℕ) (z : Fin m → X), ∃ w : Fin m → X,
                  ih true (k + m) (Fin.append u z) (Fin.append v w))
          game r true 0 Fin.elim0 Fin.elim0 ∧ game r false 0 Fin.elim0 Fin.elim0

/-- Super-sparse factorial transfer theorem: any finite purely relational expansion of
`(ℕ; <)` with a complete r.e. theory `T₀` and nonstandard `(n - 1)`-block alternation
EF-indistinguishable witnesses separated at quantifier-block rank `n` transfers (by
embedding `ℕ` onto the super-sparse set `{ (k + 1)! : k ∈ ℕ }` inside `(ℕ; +)`) to a
finite-language expansion of `(ℕ; +)` with a complete r.e. theory `T` and `(n - 1)`-block
alternation EF-indistinguishable witnesses separated at quantifier-block rank `n`. -/
def H2 : Prop :=
  ∀ (L₀ : FirstOrder.Language.{0, 0}) (lt : L₀.Relations 2) (M₀ : L₀.Structure ℕ),
    letI : L₀.Structure ℕ := M₀
    (∀ k, IsEmpty (L₀.Functions k)) →
    Finite (Σ k, L₀.Relations k) →
    (∀ a : Fin 2 → ℕ, M₀.RelMap lt a ↔ a 0 < a 1) →
    ∀ (T₀ : L₀.Theory)
      (functionId : (k : ℕ) → L₀.Functions k → ℕ)
      (relationId : (k : ℕ) → L₀.Relations k → ℕ),
      (∀ k, Function.Injective (functionId k)) →
      (∀ k, Function.Injective (relationId k)) →
      ℕ ⊨ T₀ →
      T₀.IsComplete →
      REPred (fun code : List ℕ => ∃ φ ∈ T₀, sentenceCode functionId relationId φ = code) →
      (∀ n : ℕ, ∃ (φ : L₀.Formula (Fin 1)) (X : Type) (N : L₀.Structure X) (a b : X),
        letI : L₀.Structure X := N
        (0 : Fin 1) ∈ φ.freeVarFinset ∧ φ.IsPrenex ∧ quantifierBlocks none φ = n ∧
        X ⊨ T₀ ∧ (φ.Realize fun _ => a) ∧ ¬ (φ.Realize fun _ => b) ∧
        (∀ m : ℕ, ∃ chain : Fin (m + 1) → X,
          (∀ i j : Fin (m + 1), i < j → N.RelMap lt ![chain i, chain j]) ∧
          N.RelMap lt ![chain ⟨m, Nat.lt_succ_self m⟩, a] ∧
          N.RelMap lt ![chain ⟨m, Nat.lt_succ_self m⟩, b]) ∧
        ∀ r : ℕ, n = r + 1 →
          let atEq := fun {k : ℕ} (u v : Fin k → X) =>
            (∀ t₁ t₂ : L₀.Term (Fin 1 ⊕ Fin k),
              t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
              t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
            (∀ (m : ℕ) (rel : L₀.Relations m) (ts : Fin m → L₀.Term (Fin 1 ⊕ Fin k)),
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
              N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v)))
          let game := Nat.rec
            (motive := fun _ => Bool → ∀ k : ℕ, (Fin k → X) → (Fin k → X) → Prop)
            (fun _ _ u v => atEq u v)
            (fun _ ih startAll k u v =>
              if startAll then
                ∀ (m : ℕ) (w : Fin m → X), ∃ z : Fin m → X,
                  ih false (k + m) (Fin.append u z) (Fin.append v w)
              else
                ∀ (m : ℕ) (z : Fin m → X), ∃ w : Fin m → X,
                  ih true (k + m) (Fin.append u z) (Fin.append v w))
          game r true 0 Fin.elim0 Fin.elim0 ∧ game r false 0 Fin.elim0 Fin.elim0) →
      ∃ (L : FirstOrder.Language.{0, 0}) (add : L.Functions 2) (M : L.Structure ℕ),
        letI : L.Structure ℕ := M
        Finite (Σ k, L.Functions k) ∧
        Finite (Σ k, L.Relations k) ∧
        (∀ a : Fin 2 → ℕ, M.funMap add a = a 0 + a 1) ∧
        ∃ (T : L.Theory)
          (fId : (k : ℕ) → L.Functions k → ℕ)
          (rId : (k : ℕ) → L.Relations k → ℕ),
          (∀ k, Function.Injective (fId k)) ∧
          (∀ k, Function.Injective (rId k)) ∧
          ℕ ⊨ T ∧
          T.IsComplete ∧
          REPred (fun code : List ℕ => ∃ φ ∈ T, sentenceCode fId rId φ = code) ∧
          ∀ n : ℕ, ∃ (φ : L.Formula (Fin 1)) (X : Type) (N : L.Structure X) (a b : X),
            letI : L.Structure X := N
            (0 : Fin 1) ∈ φ.freeVarFinset ∧ φ.IsPrenex ∧ quantifierBlocks none φ = n ∧
            X ⊨ T ∧ (φ.Realize fun _ => a) ∧ ¬ (φ.Realize fun _ => b) ∧
            ∀ r : ℕ, n = r + 1 →
              let atEq := fun {k : ℕ} (u v : Fin k → X) =>
                (∀ t₁ t₂ : L.Term (Fin 1 ⊕ Fin k),
                  t₁.realize (Sum.elim (fun _ => a) u) = t₂.realize (Sum.elim (fun _ => a) u) ↔
                  t₁.realize (Sum.elim (fun _ => b) v) = t₂.realize (Sum.elim (fun _ => b) v)) ∧
                (∀ (m : ℕ) (rel : L.Relations m) (ts : Fin m → L.Term (Fin 1 ⊕ Fin k)),
                  N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => a) u)) ↔
                  N.RelMap rel (fun i => (ts i).realize (Sum.elim (fun _ => b) v)))
              let game := Nat.rec
                (motive := fun _ => Bool → ∀ k : ℕ, (Fin k → X) → (Fin k → X) → Prop)
                (fun _ _ u v => atEq u v)
                (fun _ ih startAll k u v =>
                  if startAll then
                    ∀ (m : ℕ) (w : Fin m → X), ∃ z : Fin m → X,
                      ih false (k + m) (Fin.append u z) (Fin.append v w)
                  else
                    ∀ (m : ℕ) (z : Fin m → X), ∃ w : Fin m → X,
                      ih true (k + m) (Fin.append u z) (Fin.append v w))
              game r true 0 Fin.elim0 Fin.elim0 ∧ game r false 0 Fin.elim0 Fin.elim0

theorem main : H1 → H2 → OMA.R_mo_483443_R2.H2 := by
  intro hRel hTransfer
  obtain ⟨L₀, lt, M₀, hFun, hRelFin, hLt, T₀, fId, rId, hfInj, hrInj, hMT, hTComp, hTRE, hLevels⟩ := hRel
  exact hTransfer L₀ lt M₀ hFun hRelFin hLt T₀ fId rId hfInj hrInj hMT hTComp hTRE hLevels

end OMA.R_mo_483443_R2_H2_R1
