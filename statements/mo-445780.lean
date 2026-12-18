import Mathlib
/-! # Forking in the p-adic field with valuation
https://mathoverflow.net/questions/445780 -/
namespace OMA.S_mo_445780
open FirstOrder FirstOrder.Language Filter
inductive Fn : ℕ → Type
| neg : Fn 1
| add : Fn 2
| mul : Fn 2
inductive Rel : ℕ → Type
| integral : Rel 1
def L : Language := ⟨Fn, Rel⟩
noncomputable instance (p : ℕ) [Fact p.Prime] : L.Structure ℚ_[p] where
  funMap := fun f v => match f with
    | Fn.neg => -v 0
    | Fn.add => v 0 + v 1
    | Fn.mul => v 0 * v 1
  RelMap := fun r v => match r with
    | Rel.integral => ‖v 0‖ ≤ 1
/-- A unary formula instance, with a finite tuple of parameters. -/
structure Instance (M : Type) where
  n : ℕ
  phi : L.Formula (Option (Fin n))
  b : Fin n → M
def holds {M : Type} [L.Structure M] (f : Instance M) (x : M) : Prop :=
  f.phi.Realize (fun i => i.elim x f.b)
/-- Necessary witness data for dividing: even just the one-tuple part of indiscernibility over the base suffices. -/
def obstruction {A M : Type} [L.Structure M] (e : A → M) (f : Instance M) : Prop :=
  ∃ s : ℕ → Fin f.n → M, s 0 = f.b ∧
    (∀ (i : ℕ) (a : A) (ψ : L.Formula (Option (Fin f.n))),
      ψ.Realize (fun j => j.elim (e a) (s 0)) ↔ ψ.Realize (fun j => j.elim (e a) (s i))) ∧
    ¬ ∃ x : M, ∀ i, f.phi.Realize (fun j => j.elim x (s i))
/-- Restrict a free ultrafilter to unary formula traces. In every ambient elementary extension its selected formulas cannot be covered by finitely many dividing instances. -/
theorem main : ∀ (p : ℕ) [Fact p.Prime], ∃ U : Ultrafilter ℚ_[p],
    (∀ r : ℝ, 0 < r → {x : ℚ_[p] | x ≠ 0 ∧ ‖x‖ < r} ∈ U) ∧
    (∀ a : ℚ_[p], ({a}ᶜ : Set ℚ_[p]) ∈ U) ∧
    ∀ (M : Type) [L.Structure M] (e : L.ElementaryEmbedding ℚ_[p] M)
      (f : Instance M), {a | holds f (e a)} ∈ U →
      ∀ (k : ℕ) (g : Fin k → Instance M), (∀ i, obstruction (fun a => e a) (g i)) →
        ¬ ∀ x, holds f x → ∃ i, holds (g i) x := by sorry
end OMA.S_mo_445780
