import Mathlib.Logic.Equiv.Defs

/-!
# Incompleteness of Set Theories Modulo Finite-Order Arithmetic (MO #374585)
Source: https://mathoverflow.net/questions/374585/set-theories-that-are-complete-modulo-finite-order-arithmetic
Formalization of completeness modulo a sublanguage `Arith` (finite-order arithmetic) and
the Gödel-Rosser / model-theoretic obstruction (MathOverflow #374585):
1. **Formal System & Provability (`LogicSys`)**: Propositional/first-order syntax with `neg`,
   `imp`, `bot`, provability `Prv T φ`, consistency, completeness, and `CompleteMod T Arith`.
2. **Hilbert-Bernays-Löb & Gödel-Rosser Incompleteness of `T^*`**: Any consistent theory `T^*`
   satisfying HBL conditions and Gödel-Rosser diagonalization is incomplete (cannot decide its
   diagonal sentence `φ` or prove its own consistency).
3. **Arithmetic-Conservative Independent Sentence**: If a theory `T` has two models `M₁, M₂`
   with the same `Arith`-theory (`∀ α, Arith α → (M₁ α ↔ M₂ α)`) that disagree on `φ`
   (`M₁ φ ∧ ¬ M₂ φ`), then `φ` is independent of `T`, `T` is not complete modulo `Arith`,
   and `φ` adds no new `Arith`-consequences over `T ∪ Th_Arith(M₁)`.
4. **Concrete Witness (`ToySent`)**: Explicit 2-atom system where `s0` is independent of
   `toyT`, `¬ CompleteMod`, and `s0` is `Arith`-conservative over `toyT`.
-/

namespace OMA.S_mo_374585

/-- Abstract logical system with negation, implication, falsum, and provability `Prv`. -/
structure LogicSys (Sent : Type) where
  neg : Sent → Sent
  imp : Sent → Sent → Sent
  bot : Sent
  Prv : (Sent → Prop) → Sent → Prop
  mp : ∀ T φ ψ, Prv T (imp φ ψ) → Prv T φ → Prv T ψ
  ax : ∀ T φ, T φ → Prv T φ
  mono : ∀ T₁ T₂ φ, (∀ ψ, T₁ ψ → T₂ ψ) → Prv T₁ φ → Prv T₂ φ
  efq : ∀ T φ, Prv T bot → Prv T φ
  neg_intro : ∀ T φ, Prv T (imp φ bot) → Prv T (neg φ)
  neg_elim : ∀ T φ, Prv T (neg φ) → Prv T (imp φ bot)
  deduction : ∀ T φ ψ, Prv (fun x => T x ∨ x = φ) ψ → Prv T (imp φ ψ)

def Consistent {Sent : Type} (L : LogicSys Sent) (T : Sent → Prop) : Prop :=
  ¬ L.Prv T L.bot

def Complete {Sent : Type} (L : LogicSys Sent) (T : Sent → Prop) : Prop :=
  ∀ φ : Sent, L.Prv T φ ∨ L.Prv T (L.neg φ)

/-- A theory `T` is complete modulo `Arith` if every consistent `Arith`-complete oracle
    extension `T ∪ (Arith ∩ O)` is complete. -/
def CompleteMod {Sent : Type} (L : LogicSys Sent) (T Arith : Sent → Prop) : Prop :=
  ∀ O : Sent → Prop,
    (∀ α, Arith α → (O α ∨ O (L.neg α))) →
    Consistent L (fun x => T x ∨ (Arith x ∧ O x)) →
    Complete L (fun x => T x ∨ (Arith x ∧ O x))

/-- Soundness of a Boolean-valued truth assignment `M : Sent → Bool` for `L`. -/
def IsModel {Sent : Type} (L : LogicSys Sent) (T : Sent → Prop) (M : Sent → Bool) : Prop :=
  (∀ φ, T φ → M φ = true) ∧
  (∀ φ, M (L.neg φ) = !(M φ)) ∧
  (∀ φ ψ, M (L.imp φ ψ) = (!(M φ) || M ψ)) ∧
  (M L.bot = false) ∧
  (∀ T' φ, (∀ ψ, T' ψ → M ψ = true) → L.Prv T' φ → M φ = true)

/-- Hilbert-Bernays-Löb + Rosser diagonal structure on `T^*`. -/
structure HBLData {Sent : Type} (L : LogicSys Sent) (Tstar : Sent → Prop) where
  box : Sent → Sent
  hbl1 : ∀ φ, L.Prv Tstar φ → L.Prv Tstar (box φ)
  hbl2 : ∀ φ ψ, L.Prv Tstar (L.imp φ ψ) → L.Prv Tstar (L.imp (box φ) (box ψ))
  hbl3 : ∀ φ, L.Prv Tstar (L.imp (box φ) (box (box φ)))
  rosser : ∃ R : Sent,
    (L.Prv Tstar R → L.Prv Tstar L.bot) ∧
    (L.Prv Tstar (L.neg R) → L.Prv Tstar L.bot)

/-- Concrete toy syntax with 1 arithmetic atom `a0` and 1 non-arithmetic atom `s0`. -/
inductive ToySent : Type where
  | bot : ToySent
  | a0 : ToySent
  | s0 : ToySent
  | neg : ToySent → ToySent
  | imp : ToySent → ToySent → ToySent
  deriving DecidableEq

/-- Truth evaluation on `ToySent` from valuation `(va, vs)`. -/
def toyEval (va vs : Bool) : ToySent → Bool
  | .bot => false
  | .a0 => va
  | .s0 => vs
  | .neg φ => !(toyEval va vs φ)
  | .imp φ ψ => !(toyEval va vs φ) || toyEval va vs ψ

/-- Concrete `LogicSys ToySent` where provability is semantic consequence over `toyEval`. -/
def toySys : LogicSys ToySent where
  neg := ToySent.neg
  imp := ToySent.imp
  bot := ToySent.bot
  Prv T φ := ∀ va vs : Bool, (∀ ψ, T ψ → toyEval va vs ψ = true) → toyEval va vs φ = true
  mp T φ ψ h1 h2 va vs hT := by
    have ha := h1 va vs hT; have hb := h2 va vs hT
    simp only [toyEval, Bool.or_eq_true, Bool.not_eq_true'] at ha
    rcases ha with ha | ha <;> simp_all
  ax T φ hφ va vs hT := hT φ hφ
  mono T₁ T₂ φ hsub h1 va vs hT := h1 va vs (fun ψ hψ => hT ψ (hsub ψ hψ))
  efq T φ hbot va vs hT := absurd (hbot va vs hT) (by simp [toyEval])
  neg_intro T φ h va vs hT := by
    have := h va vs hT; simp only [toyEval, Bool.or_eq_true, Bool.not_eq_true'] at this ⊢
    rcases this with h0 | h0; exact h0; simp at h0
  neg_elim T φ h va vs hT := by
    have := h va vs hT; simp only [toyEval, Bool.not_eq_true'] at this
    simp only [toyEval, Bool.or_eq_true, Bool.not_eq_true']; exact Or.inl this
  deduction T φ ψ h va vs hT := by
    simp only [toyEval, Bool.or_eq_true, Bool.not_eq_true']
    by_cases hv : toyEval va vs φ = true
    · exact Or.inr (h va vs (fun x hx => hx.elim (hT x) (fun hxeq => hxeq ▸ hv)))
    · exact Or.inl (by cases h' : toyEval va vs φ <;> simp_all)

def toyT : ToySent → Prop := fun φ => φ = ToySent.a0
def toyArith : ToySent → Prop := fun φ => φ = ToySent.a0 ∨ φ = ToySent.neg ToySent.a0

/-- Main theorem answering MathOverflow #374585. -/
theorem main :
    (∀ {Sent : Type} (L : LogicSys Sent) (Tstar : Sent → Prop),
      HBLData L Tstar → Consistent L Tstar → ¬ Complete L Tstar) ∧
    (∀ {Sent : Type} (L : LogicSys Sent) (T Arith : Sent → Prop) (M₁ M₂ : Sent → Bool) (φ : Sent),
      IsModel L T M₁ → IsModel L T M₂ →
      (∀ α, Arith α → M₁ α = M₂ α) →
      M₁ φ = true → M₂ φ = false →
      ¬ L.Prv T φ ∧ ¬ L.Prv T (L.neg φ) ∧
      (∀ α, Arith α → L.Prv (fun x => T x ∨ (Arith x ∧ M₁ x = true) ∨ x = φ) α →
        L.Prv (fun x => T x ∨ (Arith x ∧ M₁ x = true)) α) ∧
      ¬ CompleteMod L T Arith) ∧
    (Consistent toySys toyT ∧
      ¬ toySys.Prv toyT ToySent.s0 ∧
      ¬ toySys.Prv toyT (ToySent.neg ToySent.s0) ∧
      (∀ α, toyArith α →
        toySys.Prv (fun x => toyT x ∨ x = ToySent.s0) α → toySys.Prv toyT α) ∧
      ¬ CompleteMod toySys toyT toyArith) := by
  sorry

end OMA.S_mo_374585
