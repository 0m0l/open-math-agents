import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# Automorphism towers of finite groups at the first limit stage
Source: Hamkins, https://arxiv.org/abs/math/9808014, fourth closing question;
https://mathoverflow.net/questions/311696/open-questions-about-automorphism-tower-theorem.
-/
namespace OMA.S_mo_311696

/-- The finite stages of the tower; each successor is the automorphism group. -/
def stage (G : GrpCat.{0}) : ℕ → GrpCat.{0}
  | 0 => G
  | n + 1 => GrpCat.of (MulAut (stage G n))

/-- The canonical conjugation map; not assumed injective. -/
def next (G : GrpCat.{0}) (n : ℕ) : stage G n →* stage G (n + 1) :=
  MulAut.conj

/-- The underlying set of the directed colimit at omega: freely identify an
element at one stage with its image at the next. -/
def omegaStage (G : GrpCat.{0}) : Type :=
  Quot (fun x y : Σ n : ℕ, stage G n =>
    ∃ (n : ℕ) (g : stage G n), x = ⟨n, g⟩ ∧ y = ⟨n + 1, next G n g⟩)

/-- Positive formulation of Hamkins's question: can a finite starting group
have an infinite group at the first limit stage? -/
theorem main : ∃ G : GrpCat.{0}, Finite G ∧ Infinite (omegaStage G) := by
  sorry

end OMA.S_mo_311696
