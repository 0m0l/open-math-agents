import Mathlib

/-!
# Stolz conjecture

Source: https://mathoverflow.net/questions/503553/stolz-conjecture
Credit: @qadmium
Conventions: Positive dimension. Nash embeddings with the induced metric. A string structure is a lift to the 7-connected cover of BO (Morava, arXiv:0807.1911, §1.1). Test stable triviality on all finite complexes of dimension ≤ 4. The Witten genus uses Bunke–Naumann, arXiv:0912.4875, (15)–(20). Top-degree exactness is tested one coefficient at a time, omitting a common nonzero scalar.
-/

namespace OMA.S_mo_503553

open scoped ContDiff InnerProductSpace Topology

noncomputable section

abbrev E (m : ℕ) := EuclideanSpace ℝ (Fin m)
abbrev EndE (m : ℕ) := E m →L[ℝ] E m

variable {m : ℕ}

def TangentProjection (d : ℕ) (M : Set (E m)) (P : E m → EndE m) : Prop :=
  ContDiff ℝ ∞ P ∧ ∀ x ∈ M, ∃ f : E d → E m,
    f 0 = x ∧ Isometry (fderiv ℝ f 0) ∧
    P x = (fderiv ℝ f 0).comp (ContinuousLinearMap.adjoint (fderiv ℝ f 0)) ∧
    ∃ U : Set (E d), IsOpen U ∧ 0 ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      Topology.IsEmbedding (U.domRestrict f) ∧ f '' U ⊆ M ∧ f '' U ∈ 𝓝[M] x

def StringTangent (d : ℕ) (M : Set (E m)) (P : E m → EndE m) : Prop :=
  ∀ (r : ℕ) (K : Geometry.SimplicialComplex ℝ (E r)), K.faces.Finite →
    (∀ s ∈ K.faces, s.card ≤ 5) → ∀ f : C(↥K.space, M),
      ∃ v : Fin (d + 1) → C(↥K.space, E m × ℝ), ∀ y : K.space,
        LinearIndependent ℝ (fun i => v i y) ∧
        ∀ i, P (f y) (v i y).1 = (v i y).1

def curvature (P : E m → EndE m) (x u v : E m) : EndE m :=
  let D := fderiv ℝ P x
  P x * (D u * D v - D v * D u) * P x

def PositiveRicci (M : Set (E m)) (P : E m → EndE m) : Prop :=
  ∀ x ∈ M, ∀ u : E m, P x u = u → u ≠ 0 →
    0 < ∑ i : Fin m,
      let w := P x (EuclideanSpace.single i 1)
      ⟪curvature P x w u u, w⟫_ℝ

def eisenstein (j n : ℕ) : ℚ :=
  if n = 0 then -bernoulli (2 * j) / (4 * j : ℚ)
  else ∑ a ∈ n.divisors, (a : ℚ) ^ (2 * j - 1)

def tracePower (R : E m → E m → EndE m) (j : ℕ) (v : ℕ → E m) : ℝ :=
  let A := ((List.range (2 * j)).map fun i => R (v (2 * i)) (v (2 * i + 1))).prod
  LinearMap.trace ℝ (E m) A.toLinearMap

def witTensor (R : E m → E m → EndE m) (k n : ℕ) (v : ℕ → E m) : ℝ :=
  match k with
  | 0 => if n = 0 then 1 else 0
  | a + 1 =>
    (∑ b ∈ Finset.range (a + 1),
      let j := b + 1
      ∑ t ∈ Finset.range (n + 1),
        (j : ℝ) * (eisenstein j t : ℝ) / (Nat.factorial (2 * j) : ℝ) *
        tracePower R j v *
        witTensor R (a - b) (n - t) (fun i => v (4 * j + i))) / (a + 1 : ℝ)
termination_by k
decreasing_by omega

def alt (d : ℕ) (T : (ℕ → E m) → ℝ) (v : Fin d → E m) : ℝ :=
  ∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℤ) •
    T (fun i => if h : i < d then v (σ ⟨i, h⟩) else 0)

def VanishingWittenGenus (k : ℕ) (M : Set (E m)) (P : E m → EndE m) : Prop :=
  ∀ n : ℕ, ∃ B : E m → ContinuousMultilinearMap ℝ (fun _ : Fin (4 * k - 1) => E m) ℝ,
    ContDiff ℝ ∞ B ∧ ∀ x ∈ M, ∀ v : Fin (4 * k) → E m, (∀ i, P x (v i) = v i) →
      alt (4 * k) (witTensor (curvature P x) k n) v =
      alt (4 * k) (fun w => fderiv ℝ B x (w 0) (fun i => w (i.val + 1))) v

theorem main :
    ∀ k : ℕ, 0 < k → ∀ (m : ℕ) (M : Set (E m)) (P : E m → EndE m),
      IsCompact M → TangentProjection (4 * k) M P → StringTangent (4 * k) M P →
      PositiveRicci M P → VanishingWittenGenus k M P := by
  sorry

end

end OMA.S_mo_503553
