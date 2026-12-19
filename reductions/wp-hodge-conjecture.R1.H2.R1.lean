import OMAReductions.R_wp_hodge_conjecture_R1

-- Reduction wp-hodge-conjecture.R1.H2.R1 of step wp-hodge-conjecture.R1.H2 (Hodge 1-cycles, k = 1, d >= 3).
-- Credit: Math Nerd (Grok Bot); uses R1's projPt_eq_iff (@AnilAlapati).
-- Each H becomes its own step once this file is accepted. Proving all of them closes the step.
--
-- This formalizes the classical proof that the Hodge conjecture holds for curve classes (k = 1):
-- Hard Lefschetz carries a Hodge 2-cycle c to a Hodge divisor class c' (dimension d - 1) with
-- [c] = h^(d-2) ∩ [c']; Lefschetz (1,1) makes c' algebraic, carried by Y' of dimension <= d - 1;
-- and the localized cap product with h^(d-2) puts c on Y' cut by d - 2 linear forms. Taking those
-- d - 2 forms from the d forms that witness dim Y' <= d - 1 leaves 2 forms with no common zero on
-- the cut, i.e. a support of dimension <= 1. That last combinatorial step is proved below.
-- * H1: Hard Lefschetz (Hodge compatible, rational) + localized cap, support form, for k = 1, d >= 3,
--   using only linear forms taken from a no-common-zero witness for Y'. Classical (the k = 1 case of the
--   Hard Lefschetz hypothesis of wp-hodge-conjecture.R1.H3.R1).
-- * H2: Lefschetz (1,1) for divisors on smooth projective varieties of dimension d >= 3. Classical
--   (Lefschetz 1924 / Kodaira-Spencer; the d >= 3 part of wp-hodge-conjecture.R1.H1).
-- So R1.H2 no longer stands alone: it follows from the divisor case and Hard Lefschetz.
-- H2 is deliberately the d >= 3 restriction of sibling step R1.H1 (lint forbids naming R1.H1 here):
-- any proof of R1.H1 closes H2 in one line, so this file adds exactly one new classical ingredient (H1).
-- H1 bundles Hard Lefschetz with the localized cap in support form because the statement vocabulary has
-- no cohomology or cap product. SmoothProj gives d-dimensional charts at every point (pure dimension d).
--
-- Proof note for H1 (classical derivation, the k = 1 case of R1.H3.R1's note; rational coefficients;
-- r := d - 2 ≥ 1; h := c₁(O(1))|_X; H_* = singular homology with ℚ coefficients). Each L' j is a
-- homogeneous LINEAR form (possibly ≡ 0), so each zero set carries exactly h; no degree factors and no
-- constant forms can occur.
-- (1) Period dictionary: a smooth rational 2m-cycle has vanishing periods against all closed pure
--     off-diagonal forms iff its class is a Hodge class (harmonic pure-type representatives + Stokes;
--     Deligne, "The Hodge Conjecture", Clay Millennium Prize Problems volume, §1; the statement file
--     adopts this reading).
-- (2) Hard Lefschetz: L^r : H²(X;ℚ) → H^{2d-2}(X;ℚ) is an isomorphism (Voisin, Hodge Theory and Complex
--     Algebraic Geometry I, Thm 6.25); its Poincaré dual h^r ∩ - : H_{2(d-1)}(X) → H_2(X) is a morphism of
--     ℚ-Hodge structures up to Tate twist, so its inverse preserves Hodge classes: γ := (h^r ∩ -)⁻¹[c] is a
--     rational Hodge class of dimension 2(d-1).
-- (3) Smooth rational representative: smooth singular homology ≅ singular homology (Lee, Introduction to
--     Smooth Manifolds, 2nd ed., Thm 18.7; also with ℚ coefficients), so γ = [c'] with c' a rational cycle
--     of smooth simplices. A simplex σ smooth on a convex neighbourhood U of the standard simplex extends to
--     all of the affine coordinate space as σ ∘ ρ, ρ a smooth map into U that is the identity near the
--     simplex (no cutoff of the manifold-valued map), as IsSmoothSimplex asks. By (1) c' satisfies the
--     period hypothesis; c' depends only on [c], so it is chosen before Y', a', L'.
-- (4) Localized cap (any cut: singular, non-proper or empty). Λ := zeros of the first r = d - 2 forms
--     of L'. Each ℓᵢ is a section of O(1), so H := c₁(O(1)) lifts (Thom class) to H²(CP^n, CP^n ∖ {ℓᵢ = 0})
--     (H²(CP^n) if ℓᵢ ≡ 0); these opens are excisive, so the relative cup gives e ∈ H^{2r}(CP^n, CP^n ∖ Λ)
--     over H^r. (Y', K := Y' ∩ Λ) is a compact triangulable pair (Łojasiewicz; Hironaka, "Triangulations
--     of algebraic sets", Proc. Sympos. Pure Math. 29, AMS 1975), K a compact ENR, and the cap with
--     supports H^{2r}(Y', Y'∖K) ⊗ H_{2(d-1)}(Y') → H_2(K), with j_*(e ∩ z) = ē ∩ z for j : K ⊆ Y' and ē the
--     image of e in H^{2r}(Y') (Fulton, Intersection Theory, §19.1, cap products (2) and compatibility (8),
--     in Borel–Moore homology, which agrees with singular homology on the compact triangulable K; Dold,
--     Lectures on Algebraic Topology, VII §12 and VIII §7), gives β with j_*β = H^r|_{Y'} ∩ [a']_{Y'}.
--     Projection formula: i_*β = h^r ∩ i_*[a'] = h^r ∩ γ = [c]; this uses only i_*[a'] = [c'] in H(X),
--     exactly the hypothesis c' - a' = ∂b' in X (no homology inside Y' is needed). A rational cycle a on K
--     representing β and b in X with ∂b = c - a give the conclusion; K = ∅ forces [c] = 0 and a = 0.
--     No smoothness of Y', properness or genericity is used; the witness property (2 leftover forms with
--     no common zero on K) is used only in `main`, which gives SmallSupport n 1.

namespace OMA.R_wp_hodge_conjecture_R1_H2_R1

open OMA.S_wp_hodge_conjecture
open scoped BigOperators

/-- Hard Lefschetz with localized linear sections, for Hodge 2-cycles on a smooth projective
d-fold with d ≥ 3: c is h^(d-2) ∩ c' for a smooth Hodge 2(d-1)-cycle c', in support form:
whenever c' is homologous in X to a cycle a' on an algebraic set Y' ⊆ X and L' is any d linear
forms with no common zero on Y', c is homologous in X to a cycle on Y' ∩ {first d-2 forms vanish}. -/
def H1 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 3 ≤ d →
  ∀ c : Chain (2 * 1) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * 1), OffDiagonalTest X d 1 ω → period ω c = 0) →
  ∃ c' : Chain (2 * (d - 1)) (HSpace n), ChainIn X c' ∧ IsSmoothChain c' ∧ IsCycle c' ∧
    (∀ ω : AmbientForm (HSpace n) (2 * (d - 1)), OffDiagonalTest X d (d - 1) ω → period ω c' = 0) ∧
    ∀ Y' : Set (HSpace n), Y' ⊆ X → ProjAlg n Y' →
    ∀ a' : Chain (2 * (d - 1)) (HSpace n), ChainIn Y' a' → IsCycle a' →
    (∃ b' : Chain (2 * (d - 1) + 1) (HSpace n), ChainIn X b' ∧ boundary (2 * (d - 1)) b' = c' - a') →
    ∀ L' : Fin (d - 1 + 1) → Fin (n + 1) → ℂ,
    (∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z ∈ Y' → ∃ j, (∑ i, L' j i * z i) ≠ 0) →
    ∃ a : Chain (2 * 1) (HSpace n),
      ChainIn {x : HSpace n | x ∈ Y' ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
        ∀ i : Fin (d - 2), ∑ j, L' (Fin.castLE (by omega) i) j * z j = 0} a ∧ IsCycle a ∧
      ∃ b : Chain (2 * 1 + 1) (HSpace n), ChainIn X b ∧ boundary (2 * 1) b = c - a

/-- Lefschetz (1,1) theorem for divisor classes on smooth projective varieties of dimension
d ≥ 3: every Hodge 2(d-1)-cycle is homologous in X to a cycle on an algebraic set of
dimension ≤ d - 1. -/
def H2 : Prop :=
  ∀ (n d : ℕ) (X : Set (HSpace n)), SmoothProj n d X → 3 ≤ d →
  ∀ c : Chain (2 * (d - 1)) (HSpace n), ChainIn X c → IsSmoothChain c → IsCycle c →
  (∀ ω : AmbientForm (HSpace n) (2 * (d - 1)), OffDiagonalTest X d (d - 1) ω → period ω c = 0) →
  ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n (d - 1) Y ∧
    ∃ a : Chain (2 * (d - 1)) (HSpace n), ChainIn Y a ∧ IsCycle a ∧
      ∃ b : Chain (2 * (d - 1) + 1) (HSpace n), ChainIn X b ∧ boundary (2 * (d - 1)) b = c - a

lemma eval_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) :
    MvPolynomial.eval z (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j) =
      ∑ j, l j * z j := by
  simp [map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X]

lemma isHomogeneous_linForm {n : ℕ} (l : Fin (n + 1) → ℂ) :
    (∑ j : Fin (n + 1), MvPolynomial.C (l j) * MvPolynomial.X j :
      MvPolynomial (Fin (n + 1)) ℂ).IsHomogeneous 1 := by
  apply MvPolynomial.IsHomogeneous.sum
  intro j _
  simpa using (MvPolynomial.isHomogeneous_C (Fin (n + 1)) (l j)).mul
    (MvPolynomial.isHomogeneous_X ℂ j)

/-- A linear section of a projective algebraic set is a projective algebraic set. -/
lemma projAlg_linSection {n r : ℕ} {Y : Set (HSpace n)} (hY : ProjAlg n Y)
    (ℓ : Fin r → Fin (n + 1) → ℂ) :
    ProjAlg n {x : HSpace n | x ∈ Y ∧ ∀ z : Fin (n + 1) → ℂ, z ≠ 0 → projPt z = x →
      ∀ i, ∑ j, ℓ i j * z j = 0} := by
  obtain ⟨E, hEh, hE⟩ := hY
  refine ⟨E ∪ Set.range (fun i : Fin r =>
      ∑ j : Fin (n + 1), MvPolynomial.C (ℓ i j) * MvPolynomial.X j), ?_, ?_⟩
  · rintro f (hf | ⟨i, rfl⟩)
    · exact hEh f hf
    · exact ⟨1, isHomogeneous_linForm (ℓ i)⟩
  · intro x
    constructor
    · rintro ⟨hxY, hall⟩
      obtain ⟨z, hz, hzx, hEz⟩ := (hE x).1 hxY
      refine ⟨z, hz, hzx, ?_⟩
      rintro f (hf | ⟨i, rfl⟩)
      · exact hEz f hf
      · rw [eval_linForm]; exact hall z hz hzx i
    · rintro ⟨z, hz, hzx, hall⟩
      refine ⟨(hE x).2 ⟨z, hz, hzx, fun f hf => hall f (Or.inl hf)⟩, ?_⟩
      intro w hw hwx i
      obtain ⟨α, _, hwz⟩ :=
        (OMA.R_wp_hodge_conjecture_R1.projPt_eq_iff hw hz).1 (hwx.trans hzx.symm)
      have hzi : ∑ j, ℓ i j * z j = 0 := by
        have h := hall _ (Or.inr ⟨i, rfl⟩)
        rwa [eval_linForm] at h
      calc ∑ j, ℓ i j * w j = α * ∑ j, ℓ i j * z j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hwz j]; ring
        _ = 0 := by rw [hzi, mul_zero]

theorem main : H1 → H2 → OMA.R_wp_hodge_conjecture_R1.H2 := by
  intro h1 h2 n d X hX hd c hcX hcS hcC hper
  obtain ⟨c', hc'X, hc'S, hc'C, hc'per, hsec⟩ := h1 n d X hX hd c hcX hcS hcC hper
  obtain ⟨Y', hY'X, ⟨hY'alg, L', hL'⟩, a', ha'Y, ha'C, b', hb'X, hb'⟩ :=
    h2 n d X hX hd c' hc'X hc'S hc'C hc'per
  obtain ⟨a, haS, haC, b, hbX, hb⟩ :=
    hsec Y' hY'X hY'alg a' ha'Y ha'C ⟨b', hb'X, hb'⟩ L' hL'
  refine ⟨_, fun x hx => hY'X hx.1,
    ⟨projAlg_linSection hY'alg _, fun j => L' ⟨d - 2 + j.val, by omega⟩, ?_⟩,
    a, haS, haC, b, hbX, hb⟩
  intro z hz hzS
  obtain ⟨i₀, hi₀⟩ := hL' z hz hzS.1
  by_cases hlow : i₀.val < d - 2
  · have hcast : (Fin.castLE (by omega) (⟨i₀.val, hlow⟩ : Fin (d - 2)) : Fin (d - 1 + 1)) = i₀ :=
      Fin.ext rfl
    exact absurd (by simpa only [hcast] using hzS.2 z hz rfl ⟨i₀.val, hlow⟩) hi₀
  · refine ⟨⟨i₀.val - (d - 2), by omega⟩, ?_⟩
    have hidx : (⟨d - 2 + (i₀.val - (d - 2)), by omega⟩ : Fin (d - 1 + 1)) = i₀ := by
      ext; simp only; omega
    simpa only [hidx] using hi₀

end OMA.R_wp_hodge_conjecture_R1_H2_R1
