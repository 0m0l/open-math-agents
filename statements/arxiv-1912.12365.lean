import Mathlib

/-!
# Extension of positive definite functions and Connes’ embedding conjecture

Source: https://arxiv.org/abs/1912.12365
Authors: Peter Burton and Kate Juschenko
Credit: @marcusbuffett

Conjecture 2.1 (v2), existence of extensions with low energy gain.
The paper quantifies over `ω > 0` and asks for equality of relative
energies. Instead of naming the energy by a supremum, we require the
same real upper bounds on the squared transport norms. On a ball the
tests are finite Gram matrices whose differences lie in that ball.
-/

open Matrix
open scoped ComplexOrder

namespace OMA.S_arxiv_1912_12365

abbrev F := FreeGroup (Fin 2)
abbrev Kernel (d : ℕ) := F → Matrix (Fin d) (Fin d) ℂ

/-- The Gram test on a finite set of group elements. -/
def kernelGram {d : ℕ} (C : Kernel d) (s : Finset F) :
    Matrix (s × Fin d) (s × Fin d) ℂ :=
  fun i j => C (i.1.val⁻¹ * j.1.val) i.2 j.2

def Admissible (r : ℕ) (s : Finset F) : Prop :=
  ∀ g ∈ s, ∀ h ∈ s, (g⁻¹ * h).norm ≤ r

def LocalStrict {d : ℕ} (r : ℕ) (C : Kernel d) : Prop :=
  C 1 = 1 ∧ ∀ s, Admissible r s → (kernelGram C s).PosDef

def GlobalStrict {d : ℕ} (C : Kernel d) : Prop :=
  ∀ s, (kernelGram C s).PosDef

def DominatedOn {d : ℕ} (C D : Kernel d) (t : ℝ) (s : Finset F) : Prop :=
  ((t : ℂ) • kernelGram C s - kernelGram D s).PosSemidef

def SameRelativeEnergy {d : ℕ} (r : ℕ) (C D C' D' : Kernel d) : Prop :=
  ∀ t : ℝ, (∀ s, Admissible r s → DominatedOn C D t s) ↔
    ∀ s, DominatedOn C' D' t s

theorem main :
    ∀ (r d n : ℕ) (ω : ℝ), 0 < ω →
      ∀ C : Fin n → Kernel d,
      (∀ i, LocalStrict r (C i)) →
      ∃ C' : Fin n → Kernel d,
        (∀ i, GlobalStrict (C' i) ∧ ∀ g : F, g.norm ≤ r → C' i g = C i g) ∧
        ∀ i j, SameRelativeEnergy r (C i) (C j) (C' i) (C' j) := by
  sorry

end OMA.S_arxiv_1912_12365
