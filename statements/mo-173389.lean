import Mathlib
/-! # Invariants of the symmetric group
https://mathoverflow.net/questions/173389

A rank algorithm for each Hilbert-series coefficient. In coordinates on the dual representation, `act` is linear substitution on polynomials; `keep` is preservation of degree. In any basis of degree `k` forms (e.g. monomials), sum the substitution matrices and take the rank. This works without requiring irreducibility.
-/
namespace OMA.S_mo_173389
abbrev P (d : ℕ) := MvPolynomial (Fin d) ℂ
abbrev H (d k : ℕ) := MvPolynomial.homogeneousSubmodule (Fin d) ℂ k
abbrev G (n : ℕ) := Equiv.Perm (Fin n)
theorem main : ∀ (n d k : ℕ) (act : G n →* (P d →ₐ[ℂ] P d))
    (keep : ∀ g (p : H d k), act g p.val ∈ H d k)
    {ι : Type} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι ℂ (H d k)),
    let L : G n → H d k →ₗ[ℂ] H d k := fun g => (act g).toLinearMap.restrict (fun x hx => keep g ⟨x,hx⟩)
    Module.finrank ℂ ↥(⨅ g, LinearMap.ker (L g - LinearMap.id)) =
      (∑ g, LinearMap.toMatrix b b (L g)).rank := by sorry
end OMA.S_mo_173389
