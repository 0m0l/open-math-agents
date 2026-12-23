import Mathlib

/-!
# Exceptional characters in blocks with cyclic defect groups

Source: MathOverflow question 490165, https://mathoverflow.net/questions/490165

Let `B` be a `p`-block of a finite group `G` with respect to an algebraically closed field of
characteristic `p`. Suppose that `B` has an abelian defect group `D`, and let `b` be a Brauer
correspondent of `B` in the centralizer `C_G(D)`. All irreducible characters in `b` have the same
degree `d`. When `G` is `p`-solvable one has `d ∣ χ(1)` for all `χ ∈ Irr(B)`; this fails in
general. The asker checked the following conjecture in many examples:

Conjecture. If `D` is cyclic, then `d ∣ χ(1)` for all exceptional characters `χ ∈ Irr(B)`,
where `χ` is exceptional when it is not `p`-rational, i.e. the restriction `χ_D` is not a
rational character.

Formalization.
* Characters are those of finite dimensional complex representations (`FDRep ℂ`), irreducible
  ones are the simple objects, and `χ(1)` is the dimension.
* Blocks are taken with respect to a maximal ideal `P` of the ring of algebraic integers
  `integralClosure ℤ ℂ` containing `p` (residue field algebraically closed of characteristic
  `p`, the standard setup). The central character of `χ` on the class sum of `g` is
  `ω_χ(g) = (∑ x ∈ cl_G(g), χ(x)) / χ(1)`.
* The block `b` and its Brauer correspondent are parametrized by `D` and `θ`: put
  `H = C_G(D)` (it contains `D`, as `D` is abelian), and let `θ` be an irreducible character of
  `H` with `D` in its kernel whose degree is divisible by the full `p`-part of `|H : D|`, i.e.
  the inflation of a defect zero character of `H/D`. Since `D` is central in `H`, the blocks of
  `H` with defect group `D` are exactly the blocks containing such a `θ`, all characters of that
  block `b` have degree `θ(1)`, so `d = θ(1)`, and `B = b^G` has defect group `D` (Brauer's first
  main theorem). Conversely every block with defect group `D` is `b^G` for such a `b`.
* `χ ∈ Irr(G)` lies in `b^G` iff `ω_χ(g) ≡ λ_b((cl_G(g) ∩ H)^)` modulo `P` for all `g`, where
  `λ_b((cl_G(g) ∩ H)^) = (∑ h ∈ cl_G(g) ∩ H, θ(h)) / θ(1)`; this is the definition of the
  induced block via its central character.
* `χ` is exceptional when `χ(x) ∉ ℚ` for some `x ∈ D`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_mo_490165

open CategoryTheory

noncomputable def omegaG {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) (g : G) : ℂ := by
  classical
  exact (∑ x ∈ Finset.univ.filter (fun x => IsConj g x), V.character x) / V.character 1

noncomputable def omegaH {G : Type} [Group G] [Fintype G] (H : Subgroup G) (W : FDRep ℂ H)
    (g : G) : ℂ := by
  classical
  exact (∑ h ∈ Finset.univ.filter (fun h : H => IsConj g (h : G)), W.character h) /
    W.character 1

def CongrModP (P : Ideal (integralClosure ℤ ℂ)) (z w : ℂ) : Prop :=
  ∃ y : integralClosure ℤ ℂ, y ∈ P ∧ (y : ℂ) = z - w

def InInducedBlock {G : Type} [Group G] [Fintype G] (P : Ideal (integralClosure ℤ ℂ))
    (H : Subgroup G) (W : FDRep ℂ H) (V : FDRep ℂ G) : Prop :=
  ∀ g : G, CongrModP P (omegaG V g) (omegaH H W g)

theorem main :
    ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Fintype G]
      (P : Ideal (integralClosure ℤ ℂ)), P.IsMaximal → (p : integralClosure ℤ ℂ) ∈ P →
      ∀ (D : Subgroup G), IsCyclic D → IsPGroup p D →
      ∀ (W : FDRep ℂ (Subgroup.centralizer (D : Set G))), Simple W →
      (∀ h : Subgroup.centralizer (D : Set G), (h : G) ∈ D → W.ρ h = 1) →
      p ^ (Nat.card (Subgroup.centralizer (D : Set G)) / Nat.card D).factorization p ∣
        Module.finrank ℂ W →
      ∀ (V : FDRep ℂ G), Simple V → InInducedBlock P (Subgroup.centralizer (D : Set G)) W V →
      (∃ x ∈ D, ∀ q : ℚ, V.character x ≠ (q : ℂ)) →
      Module.finrank ℂ W ∣ Module.finrank ℂ V := by
  sorry

end OMA.S_mo_490165
