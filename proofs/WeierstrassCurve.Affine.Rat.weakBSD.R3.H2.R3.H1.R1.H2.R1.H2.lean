import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1
import Mathlib

/-!
# Kummer coordinate on the Sha fibres (step `R3.H2.R3.H1.R1.H2.R1.H2`)

Fix in each Sha fibre a representative `r c` (chosen from the value `toSha c`, so it is the same
for the whole fibre). Exactness gives `T c` with `c σ - r c σ = σ (T c) - T c`. Both cocycles take
`2^n`-torsion values, so `2^n • T c` is fixed by the absolute Galois group, hence (Galois descent,
`InfiniteGalois.mem_range_algebraMap_iff_fixed`) it is a rational point; this point is the Kummer
coordinate. Two cocycles in one fibre with the same coordinate differ by the coboundary of the
`2^n`-torsion point `T c - T d`, so the separation hypothesis makes them equal.
-/

namespace OMA.P_weakBSD_R3_H2_R3_H1_R1_H2_R1_H2

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

/-- Rational points as points over `ℚ̄`. -/
noncomputable def incl (E : WeierstrassCurve.Affine ℚ) :
    E.Point → (E⁄(AlgebraicClosure ℚ)).Point
  | .zero => .zero
  | .some x y h => .some _ _
      ((E.map_nonsingular (algebraMap ℚ (AlgebraicClosure ℚ)).injective x y).mpr h)

/-- Galois descent for elements: an element of `k̄` fixed by the absolute Galois group lies in `k`. -/
lemma fixed_range {k : Type*} [Field k] [CharZero k] (x : AlgebraicClosure k)
    (h : ∀ σ : Field.absoluteGaloisGroup k, σ.toAlgHom x = x) :
    ∃ q : k, algebraMap k (AlgebraicClosure k) q = x :=
  (InfiniteGalois.mem_range_algebraMap_iff_fixed x).mpr fun σ => h σ

lemma fixed_rat (x : AlgebraicClosure ℚ)
    (h : ∀ σ : Field.absoluteGaloisGroup ℚ, σ.toAlgHom x = x) :
    ∃ q : ℚ, algebraMap ℚ (AlgebraicClosure ℚ) q = x := by
  obtain ⟨q, hq⟩ := fixed_range x h
  refine ⟨q, ?_⟩
  rw [eq_ratCast] at hq ⊢
  exact hq

/-- Galois descent for points: a point over `ℚ̄` fixed by every `σ` is rational. -/
lemma descent (E : WeierstrassCurve.Affine ℚ) (Q : (E⁄(AlgebraicClosure ℚ)).Point)
    (hQ : ∀ σ : Field.absoluteGaloisGroup ℚ, Affine.Point.map (W' := E) σ.toAlgHom Q = Q) :
    ∃ P : E.Point, incl E P = Q := by
  rcases Q with _ | ⟨x, y, h⟩
  · exact ⟨.zero, rfl⟩
  · have hxy : ∀ σ : Field.absoluteGaloisGroup ℚ, σ.toAlgHom x = x ∧ σ.toAlgHom y = y := by
      intro σ
      have h1 := hQ σ
      rw [Affine.Point.map_some] at h1
      exact Affine.Point.some.inj h1
    obtain ⟨x', hx'⟩ := fixed_rat x fun σ => (hxy σ).1
    obtain ⟨y', hy'⟩ := fixed_rat y fun σ => (hxy σ).2
    subst hx' hy'
    exact ⟨.some x' y'
      ((E.map_nonsingular (algebraMap ℚ (AlgebraicClosure ℚ)).injective x' y').mp h), rfl⟩

end OMA.P_weakBSD_R3_H2_R3_H1_R1_H2_R1_H2

open scoped Classical in
open WeierstrassCurve WeierstrassCurve.Affine OMA.P_weakBSD_R3_H2_R3_H1_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R3_H2_R3_H1_R1_H2_R1.H2 := by
  intro E _ _ _ n S hsel hsep toSha hto
  classical
  by_cases hne : Nonempty {c // c ∈ S}
  swap
  · exact ⟨fun c => (hne ⟨c⟩).elim, fun c _ _ _ => (hne ⟨c⟩).elim⟩
  -- a representative of each fibre, depending only on the Sha value
  let r : {c // c ∈ S} → {c // c ∈ S} := fun c => Classical.epsilon (fun d => toSha d = toSha c)
  have hr : ∀ c, toSha (r c) = toSha c := fun c =>
    Classical.epsilon_spec (p := fun d => toSha d = toSha c) ⟨c, rfl⟩
  have hrr : ∀ c d, toSha c = toSha d → r c = r d := by
    intro c d h
    simp only [r, h]
  -- the trivializing point
  have hT : ∀ c : {c // c ∈ S}, ∃ T : (E⁄(AlgebraicClosure ℚ)).Point,
      ∀ σ : Field.absoluteGaloisGroup ℚ,
        c.1 σ - (r c).1 σ = Affine.Point.map (W' := E) σ.toAlgHom T - T := by
    intro c
    exact (hto c (r c)).mp (hr c).symm
  choose T hTc using hT
  have htors : ∀ c ∈ S, ∀ σ, 2 ^ n • c σ = 0 := fun c hc => (hsel c hc).2.2.1
  have hfix : ∀ c : {c // c ∈ S}, ∀ σ : Field.absoluteGaloisGroup ℚ,
      Affine.Point.map (W' := E) σ.toAlgHom (2 ^ n • T c) = 2 ^ n • T c := by
    intro c σ
    have h1 : 2 ^ n • (c.1 σ - (r c).1 σ) = 0 := by
      rw [nsmul_sub, htors c.1 c.2 σ, htors (r c).1 (r c).2 σ, sub_zero]
    have h2 : 2 ^ n • (Affine.Point.map (W' := E) σ.toAlgHom (T c) - T c) = 0 := by
      rw [← hTc c σ]; exact h1
    have h3 : 2 ^ n • Affine.Point.map (W' := E) σ.toAlgHom (T c) - 2 ^ n • T c = 0 :=
      (nsmul_sub _ _ _).symm.trans h2
    exact (map_nsmul _ _ _).trans (sub_eq_zero.mp h3)
  have hdesc : ∀ c : {c // c ∈ S}, ∃ P : E.Point, incl E P = 2 ^ n • T c :=
    fun c => descent E _ (hfix c)
  choose K hK using hdesc
  refine ⟨K, ?_⟩
  intro c d hcd hKcd
  have hrcd : r c = r d := hrr c d hcd
  have h2 : 2 ^ n • T c = 2 ^ n • T d := by
    rw [← hK c, ← hK d, hKcd]
  apply Subtype.ext
  apply hsep c.1 c.2 d.1 d.2
  refine ⟨T c - T d, ?_, ?_⟩
  · rw [nsmul_sub, h2, sub_self]
  · intro σ
    have e1 := hTc c σ
    have e2 := hTc d σ
    rw [hrcd] at e1
    rw [map_sub]
    calc c.1 σ - d.1 σ = (c.1 σ - (r d).1 σ) - (d.1 σ - (r d).1 σ) := by abel
      _ = _ := by rw [e1, e2]; abel
