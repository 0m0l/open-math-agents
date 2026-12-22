import Mathlib

/-!
# P-stabilization of Siegel modular forms

Source: https://mathoverflow.net/questions/142069
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls the genus 1 lemma: for the two degeneracy maps
  `pi_1, pi_2 : Y_1(Np) -> Y_1(N)` (`p` prime to `N`) given by
  `z |-> z` and `z |-> pz`, one has
  `pi_1 o U_p = T_p o pi_1 - <p> pi_2` and `pi_2 o U_p = p pi_1` as
  correspondences, whence for a weight 2 newform `f` of level `N` the
  characteristic polynomial of `U_p` on the oldform space spanned by
  `pi_1^*(f)` and `pi_2^*(f)` is the local L-factor of `f` at `p`. It
  then asks for the analogue for genus 2 Siegel modular forms, noting
  that Taylor's thesis proves, by local representation theory, that
  for a Siegel eigenform `f` of level prime to `p` the corresponding
  oldform space at level `Gamma cap Gamma_0(p)` is 4-dimensional and
  the characteristic polynomial of `U_p` there is the degree 4 spin
  L-factor of `f` at `p`, but gives no explicit basis by degeneracy
  pullbacks; the question asks for an explicit classical proof via
  commutation relations between Hecke operators and degeneracy maps,
  in the style of the genus 1 lemma. The page has no answers or
  comments.
* Literature context: explicit level-raising operators spanning the
  oldforms do exist in the local theory (Schmidt, Siegel modular
  forms of degree 2 with square-free level: an unramified principal
  series has a 4-dimensional space of `P_1`-invariants, spanned by
  the images of four operators `T_0, ..., T_3`), and an explicit
  `p`-stabilization by a polynomial in `U_{p,g}` is known for Siegel
  Eisenstein series (Kawamura, arXiv:1207.0198), but no explicit
  commutation matrix for a general cuspidal eigenform is recorded in
  the source. The main statement below therefore asserts existence of
  the explicit matrix of `U_p` in a degeneracy-pullback basis with
  characteristic polynomial the spin factor, which is the precise
  genus 2 analogue of the genus 1 consequence quoted in the source.
* Encoding: Mathlib has no Siegel modular forms, no genus 2 Hecke
  operators, no Satake parameters and no spin L-factor
  (grep-verified; its modular forms are genus 1). The oldform spaces
  are therefore encoded as finite-dimensional complex vector spaces
  `W` (level `Gamma`) and `V` (level `Gamma cap Gamma_0(p)`), with
  `f` a nonzero eigenform, `pi` the four degeneracy/level-raising
  maps (intended as the Schmidt operators / degeneracy pullbacks),
  `U` the `U_p` operator on `V`, and `spinPoly` the degree 4 spin
  characteristic polynomial at `p`. The fields record Taylor's
  4-dimensionality in the form that the four pullbacks of `f` are a
  basis, and the eigenform equation. Degenerate data with an arbitrary
  endomorphism `U` and arbitrary `spinPoly` satisfy those fields while
  violating the conclusion: tying `U` and `spinPoly` to the Hecke and
  Satake data of `f` is precisely the missing Siegel modular form
  theory, and exhibiting the matrix is the explicit content asked
  for. This is therefore a statement-only formalization, with the
  body of `main` staying `sorry` by design.
-/

namespace OMA.S_mo_142069

/-- Genus 2 oldform data at a prime `p`: the level `Gamma` space `W`
and the level `Gamma_0(p)` space `V`, a nonzero eigenform `f`, four
degeneracy/level-raising maps `pi` whose pulls of `f` form a basis of
`V`, the `U_p` operator on `V`, and the intended spin characteristic
polynomial. -/
structure SiegelOldData (p : ℕ) [Fact p.Prime]
    (V W : Type) [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] where
  /-- The Siegel eigenform of level prime to `p`. -/
  f : W
  /-- The eigenform is nonzero. -/
  f_ne_zero : f ≠ 0
  /-- The four degeneracy/level-raising maps from level `Gamma` to
  level `Gamma_0(p)`. -/
  π : Fin 4 → (W →ₗ[ℂ] V)
  /-- The four pullbacks of `f` are linearly independent. -/
  basis_independent : LinearIndependent ℂ (fun i => π i f)
  /-- The four pullbacks of `f` span `V`. -/
  basis_span : Submodule.span ℂ (Set.range fun i => π i f) = ⊤
  /-- The oldform space corresponding to `f` is 4-dimensional
  (Taylor). -/
  finrank_eq : Module.finrank ℂ V = 4
  /-- The Hecke operator `T_p` at level `Gamma`. -/
  T : Module.End ℂ W
  /-- The `T_p` eigenvalue of `f`. -/
  a_p : ℂ
  /-- `f` is a `T_p` eigenform. -/
  eigen : T f = a_p • f
  /-- The `U_p` operator on the oldform space at level
  `Gamma cap Gamma_0(p)`. -/
  U : Module.End ℂ V
  /-- The degree 4 spin characteristic polynomial of `f` at `p`,
  normalized as a characteristic polynomial. -/
  spinPoly : Polynomial ℂ

/-- The genus 2 analogue of the genus 1 degeneracy lemma: in the
explicit degeneracy-pullback basis of the oldform space, the matrix
of `U_p` has characteristic polynomial the degree 4 spin L-factor of
`f` at `p`. -/
theorem main :
    ∀ {p : ℕ} [Fact p.Prime] {V W : Type}
      [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (D : SiegelOldData p V W),
      ∃ M : Matrix (Fin 4) (Fin 4) ℂ,
        (∀ i, D.U (D.π i D.f) = ∑ j, M i j • D.π j D.f) ∧
          M.charpoly = D.spinPoly := by
  sorry

end OMA.S_mo_142069
