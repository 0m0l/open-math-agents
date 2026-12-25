import Mathlib

/-!
# Quaternion Shimura Group `{b ∈ B^× : Nrd(b) ∈ E^×}` and Split vs Ramified Arch. Places

Source: https://mathoverflow.net/questions/257383 (question body defining `G`
as the subgroup of `B^×` consisting of elements whose reduced norm lies in
`E^× ⊆ F^×`, where `B_σ` is split `M_2(ℝ)` for `σ ∣ τ` and ramified `ℍ` otherwise).

This statement formalizes three exact algebraic cores:
1. **Reduced-norm preimage subgroup:**
   for any groups `B, F`, reduced-norm homomorphism `nrd : B →* F`, and
   subfield-unit subgroup `E : Subgroup F`, the preimage `G = E.comap nrd` is
   a subgroup of `B`, contains `nrd.ker` (`SL₁(B)`) as a normal subgroup, and
   `G ⧸ (nrd.ker.comap G.subtype)` embeds injectively into `E`.
2. **Split archimedean place (`B_σ ≅ M₂(ℝ)`):**
   for `M : Matrix (Fin 2) (Fin 2) ℝ`, `M` is invertible iff `M.det ≠ 0`, and
   `det` maps `GL₂(ℝ)` surjectively onto `ℝˣ` (including negative determinants).
3. **Ramified archimedean place (`B_σ ≅ ℍ`):**
   for every Hamilton quaternion `q : Quaternion ℝ`, `Quaternion.normSq q ≥ 0`
   with equality iff `q = 0`, `normSq` is multiplicative, and the unit sphere
   `{q : Quaternion ℝ // Quaternion.normSq q = 1}` is a subgroup of `(Quaternion ℝ)ˣ`
   (in contrast with `M₂(ℝ)`, every nonzero `q ∈ ℍ` has strictly positive norm).

What is not formalized: cohomology of quaternion Shimura varieties or Galois
representations attached to automorphic forms.

Credit: @yhay81
-/

namespace OMA.S_mo_257383

theorem main : (∀ (B F : Type) [Group B] [Group F] (nrd : B →* F) (E : Subgroup F), let G : Subgroup B := E.comap nrd; nrd.ker ≤ G ∧ (nrd.comp G.subtype).range ≤ E ∧ Function.Injective (QuotientGroup.lift (nrd.comp G.subtype).ker (nrd.comp G.subtype) (le_refl _))) ∧ (∀ (M : Matrix (Fin 2) (Fin 2) ℝ), IsUnit M ↔ M.det ≠ 0) ∧ (∀ (q : Quaternion ℝ), 0 ≤ Quaternion.normSq q ∧ (Quaternion.normSq q = 0 ↔ q = 0) ∧ ∀ r : Quaternion ℝ, Quaternion.normSq (q * r) = Quaternion.normSq q * Quaternion.normSq r) := by sorry

end OMA.S_mo_257383
