import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

/-
Real psi^3 on S^(2N), 4 | N, is multiplication by 3^N: reduction to real Clifford bundles.

1. By H1 every real bundle e on S^(2N) has a stable complement b + t, where b is the positive eigenbundle
   of a real linear Clifford map.
2. Let A e be the invariant part of the third tensor power under the rotations, and let B e be the image
   of an idempotent of the group algebra of S3 for the two dimensional representation. Then
   A (e + f) = A e + A f + C and B (e + f) = B e + B f + C with the same mixed part C = e e f + e f f.
   So psi^3 = A - B is additive. No cube root of unity is necessary.
3. H2 gives the relation for b. The bundle e + b + t is trivial, so the relation for e follows in the
   monoid of isomorphism classes. The ranks fix the trivial summands.

Remaining hypotheses:
* H1: Bott generation of KO(S^(2N)), 4 | N, by real Clifford bundles.
* H2: real psi^3 on real Clifford bundles.
-/
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1

open scoped BigOperators ContinuousMap Kronecker
open Matrix

section
section iso
variable {r : ℕ} {α β γ α' β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

lemma iso_symm {D : Matrix α α ℝ} {T : Matrix β β ℝ} {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℝ}
    {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℝ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℝ) * u c * (T : Matrix β β ℝ) ∧
        v c₂ = (T : Matrix β β ℝ) * v c * (D : Matrix α α ℝ))) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ (∀ c, v c * u c = e c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (T : Matrix β β ℝ) * u c * (D : Matrix α α ℝ) ∧
        v c₂ = (D : Matrix α α ℝ) * v c * (T : Matrix β β ℝ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  exact ⟨v, u, hv, hu, h2, h1, fun a b h => ⟨(h3 a b h).2, (h3 a b h).1⟩⟩

lemma conj_mul (D : Matrix α α ℝ) (T : Matrix β β ℝ) (W : Matrix γ γ ℝ) (u : Matrix α β ℝ)
    (v : Matrix β γ ℝ) (h : T * T = 1) : (D * u * T) * (T * v * W) = D * (u * v) * W := by
  calc _ = D * u * (T * T) * v * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma iso_trans {D : Matrix α α ℝ} {T : Matrix β β ℝ} {W : Matrix γ γ ℝ}
    {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℝ} {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℝ} {g : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix γ γ ℝ}
    (he : ∀ a, e a * e a = e a) (hT : T * T = 1) (hg : ∀ a, g a * g a = g a)
    (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℝ) * u c * (T : Matrix β β ℝ) ∧
        v c₂ = (T : Matrix β β ℝ) * v c * (D : Matrix α α ℝ))) (h' : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β γ ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix γ β ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ (∀ c, v c * u c = g c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (T : Matrix β β ℝ) * u c * (W : Matrix γ γ ℝ) ∧
        v c₂ = (W : Matrix γ γ ℝ) * v c * (T : Matrix β β ℝ))) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α γ ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix γ α ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = g c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℝ) * u c * (W : Matrix γ γ ℝ) ∧
        v c₂ = (W : Matrix γ γ ℝ) * v c * (D : Matrix α α ℝ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  obtain ⟨u', v', hu', hv', h1', h2', h3'⟩ := h'
  refine ⟨fun a => u a * u' a, fun a => v' a * v a, hu.matrix_mul hu', hv'.matrix_mul hv,
    fun a => ?_, fun a => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · calc u a * u' a * (v' a * v a) = u a * (u' a * v' a) * v a := by simp only [Matrix.mul_assoc]
      _ = (u a * v a) * (u a * v a) := by rw [h1', ← h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, he]
  · calc v' a * v a * (u a * u' a) = v' a * (v a * u a) * u' a := by simp only [Matrix.mul_assoc]
      _ = (v' a * u' a) * (v' a * u' a) := by rw [h2, ← h1']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2', hg]
  · beta_reduce
    rw [(h3 a b h).1, (h3' a b h).1, conj_mul _ _ _ _ _ hT]
  · beta_reduce
    rw [(h3 a b h).2, (h3' a b h).2, conj_mul _ _ _ _ _ hT]

lemma iso_sum {D : Matrix α α ℝ} {T : Matrix β β ℝ} {D' : Matrix α' α' ℝ} {T' : Matrix β' β' ℝ}
    {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℝ} {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℝ} {e' : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α' α' ℝ}
    {f' : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β' β' ℝ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℝ) * u c * (T : Matrix β β ℝ) ∧
        v c₂ = (T : Matrix β β ℝ) * v c * (D : Matrix α α ℝ))) (h' : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α' β' ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β' α' ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e' c) ∧ (∀ c, v c * u c = f' c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D' : Matrix α' α' ℝ) * u c * (T' : Matrix β' β' ℝ) ∧
        v c₂ = (T' : Matrix β' β' ℝ) * v c * (D' : Matrix α' α' ℝ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (α ⊕ α') (β ⊕ β') ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (β ⊕ β') (α ⊕ α') ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (e c) 0 0 (e' c))) ∧ (∀ c, v c * u c = (fromBlocks (f c) 0 0 (f' c))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks D 0 0 D') : Matrix (α ⊕ α') (α ⊕ α') ℝ) * u c * ((fromBlocks T 0 0 T') : Matrix (β ⊕ β') (β ⊕ β') ℝ) ∧
        v c₂ = ((fromBlocks T 0 0 T') : Matrix (β ⊕ β') (β ⊕ β') ℝ) * v c * ((fromBlocks D 0 0 D') : Matrix (α ⊕ α') (α ⊕ α') ℝ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  obtain ⟨u', v', hu', hv', h1', h2', h3'⟩ := h'
  refine ⟨fun a => fromBlocks (u a) 0 0 (u' a), fun a => fromBlocks (v a) 0 0 (v' a),
    hu.matrix_fromBlocks continuous_const continuous_const hu',
    hv.matrix_fromBlocks continuous_const continuous_const hv',
    fun a => ?_, fun a => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [← h1, ← h1']
    exact (fromBlocks_multiply _ _ _ _ _ _ _ _).trans (by simp)
  · beta_reduce
    rw [← h2, ← h2']
    exact (fromBlocks_multiply _ _ _ _ _ _ _ _).trans (by simp)
  · beta_reduce
    rw [(h3 a b h).1, (h3' a b h).1]
    simp [fromBlocks_multiply]
  · beta_reduce
    rw [(h3 a b h).2, (h3' a b h).2]
    simp [fromBlocks_multiply]

lemma iso_ten {D : Matrix α α ℝ} {T : Matrix β β ℝ} {D' : Matrix α' α' ℝ} (hD' : D' * D' = 1)
    {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℝ} {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℝ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℝ) * u c * (T : Matrix β β ℝ) ∧
        v c₂ = (T : Matrix β β ℝ) * v c * (D : Matrix α α ℝ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (α × α') (β × α') ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (β × α') (α × α') ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (e c ⊗ₖ (1 : Matrix α' α' ℝ))) ∧ (∀ c, v c * u c = (f c ⊗ₖ (1 : Matrix α' α' ℝ))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((D ⊗ₖ D') : Matrix (α × α') (α × α') ℝ) * u c * ((T ⊗ₖ D') : Matrix (β × α') (β × α') ℝ) ∧
        v c₂ = ((T ⊗ₖ D') : Matrix (β × α') (β × α') ℝ) * v c * ((D ⊗ₖ D') : Matrix (α × α') (α × α') ℝ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  refine ⟨fun a => u a ⊗ₖ (1 : Matrix α' α' ℝ), fun a => v a ⊗ₖ (1 : Matrix α' α' ℝ),
    continuous_matrix fun i j => (hu.matrix_elem _ _).mul continuous_const,
    continuous_matrix fun i j => (hv.matrix_elem _ _).mul continuous_const,
    fun a => ?_, fun a => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [← h1, ← mul_kronecker_mul, Matrix.one_mul]
  · beta_reduce
    rw [← h2, ← mul_kronecker_mul, Matrix.one_mul]
  · beta_reduce
    rw [(h3 a b h).1, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hD']
  · beta_reduce
    rw [(h3 a b h).2, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, hD']

lemma iso_refl_one {D : Matrix α α ℝ} (hD : D * D = 1) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((1 : Matrix α α ℝ))) ∧ (∀ c, v c * u c = ((1 : Matrix α α ℝ))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℝ) * u c * (D : Matrix α α ℝ) ∧
        v c₂ = (D : Matrix α α ℝ) * v c * (D : Matrix α α ℝ)) :=
  ⟨fun _ => 1, fun _ => 1, continuous_const, continuous_const, by simp, by simp, by simp [hD]⟩

end iso

section cube
variable {κ μ ν τ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ν] [DecidableEq ν]

lemma cube_mul (u : Matrix κ μ ℝ) (v : Matrix μ ν ℝ) : (u ⊗ₖ (u ⊗ₖ u)) * (v ⊗ₖ (v ⊗ₖ v)) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) := by
  simp only [← mul_kronecker_mul]

lemma cube_cont {X : Type} [TopologicalSpace X] {u : X → Matrix κ μ ℝ} (h : Continuous u) :
    Continuous fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) := by
  refine continuous_matrix fun i j => ?_
  exact (h.matrix_elem _ _).mul ((h.matrix_elem _ _).mul (h.matrix_elem _ _))

lemma mul_rot (M : Matrix τ (κ × κ × κ) ℝ) : M * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = M.submatrix id (fun x => (x.2.1, x.2.2, x.1)) :=
  mul_submatrix_one (Equiv.refl _) (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) M

lemma rot_mul (M : Matrix (κ × κ × κ) τ ℝ) :
    ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * M = M.submatrix (fun x => (x.2.2, x.1, x.2.1)) id := by
  have h : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = (1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix
      (fun x => (x.2.2, x.1, x.2.1)) (Equiv.refl _) := by
    ext ⟨x, y, z⟩ ⟨x', y', z'⟩
    simp only [submatrix_apply, Matrix.one_apply, id, Equiv.refl_apply, Prod.mk.injEq]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [h]
  exact one_submatrix_mul _ (Equiv.refl _) M

lemma rot_cube (u : Matrix κ μ ℝ) : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * (u ⊗ₖ (u ⊗ₖ u)) = (u ⊗ₖ (u ⊗ₖ u)) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) := by
  rw [rot_mul, mul_rot]
  ext x y
  change u x.2.2 y.1 * (u x.1 y.2.1 * u x.2.1 y.2.2) = u x.1 y.2.1 * (u x.2.1 y.2.2 * u x.2.2 y.1)
  ring

lemma rot3 : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = 1 := by
  rw [mul_rot, mul_rot]
  rfl

lemma eig_cube (x : ℝ) (u : Matrix κ μ ℝ) : ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) * (u ⊗ₖ (u ⊗ₖ u)) = (u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))) := by
  have h := rot_cube u
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = R at *
  generalize ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) = R' at *
  generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma eig_idem (x : ℝ) (hx : x ^ 3 = 1) : ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) := by
  have h := rot3 (κ := κ)
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = R at *
  have h4 : R * R * (R * R) = R := by rw [← mul_assoc, h, one_mul]
  have h' : R * (R * R) = 1 := by rw [← mul_assoc, h]
  have hx4 : x ^ 2 * x ^ 2 = x := by linear_combination x * hx
  have hx3 : x * x ^ 2 = 1 := by linear_combination hx
  have hx3' : x ^ 2 * x = 1 := by linear_combination hx
  have e : (1 + x • R + x ^ 2 • (R * R)) * (1 + x • R + x ^ 2 • (R * R))
      = (3 : ℝ) • (1 + x • R + x ^ 2 • (R * R)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, h, h', h4, hx4, hx3, hx3']
    rw [show x * x = x ^ 2 by ring]
    module
  rw [smul_mul_smul_comm, e, smul_smul]
  congr 1
  norm_num

lemma iso_eig {r : ℕ} {D : Matrix κ κ ℝ} {T : Matrix μ μ ℝ} {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ}
    {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix μ μ ℝ} (x : ℝ) (hx : x ^ 3 = 1) (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ μ ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix μ κ ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix κ κ ℝ) * u c * (T : Matrix μ μ ℝ) ∧
        v c₂ = (T : Matrix μ μ ℝ) * v c * (D : Matrix κ κ ℝ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (κ × κ × κ) (μ × μ × μ) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (μ × μ × μ) (κ × κ × κ) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (((e c) ⊗ₖ ((e c) ⊗ₖ (e c))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) ∧ (∀ c, v c * u c = (((f c) ⊗ₖ ((f c) ⊗ₖ (f c))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((D ⊗ₖ (D ⊗ₖ D)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * u c * ((T ⊗ₖ (T ⊗ₖ T)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) ∧
        v c₂ = ((T ⊗ₖ (T ⊗ₖ T)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * v c * ((D ⊗ₖ (D ⊗ₖ D)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (u : Matrix α β ℝ) (v : Matrix β α ℝ),
      (u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))) * ((v ⊗ₖ (v ⊗ₖ v)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) + x ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) * ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ))))) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) + x ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) * ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ)))) := by
    intro α β _ _ _ _ u v
    have a1 := eig_cube x v
    have a2 := eig_idem (κ := α) x hx
    have a3 := cube_mul u v
    rw [← a3]
    generalize ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) + x ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) * ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ)))) = P at *
    generalize ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))) = P' at *
    generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
    generalize (v ⊗ₖ (v ⊗ₖ v)) = C' at *
    calc _ = C * (P' * C') * P := by simp only [Matrix.mul_assoc]
      _ = C * C' * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [a2]
  have key2 : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (D : Matrix α α ℝ) (T : Matrix β β ℝ) (u : Matrix α β ℝ),
      ((D * u * T) ⊗ₖ ((D * u * T) ⊗ₖ (D * u * T))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))) = (D ⊗ₖ (D ⊗ₖ D)) * ((u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ))))) * (T ⊗ₖ (T ⊗ₖ T)) := by
    intro α β _ _ _ _ D T u
    rw [← cube_mul, ← cube_mul]
    have a1 := eig_cube x T
    generalize ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))) = P at *
    generalize (D ⊗ₖ (D ⊗ₖ D)) = C at *
    generalize (u ⊗ₖ (u ⊗ₖ u)) = C' at *
    generalize (T ⊗ₖ (T ⊗ₖ T)) = C'' at *
    simp only [Matrix.mul_assoc, a1]
  refine ⟨fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))), fun a => ((v a) ⊗ₖ ((v a) ⊗ₖ (v a))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))),
    (cube_cont hu).matrix_mul continuous_const, (cube_cont hv).matrix_mul continuous_const,
    fun a => ?_, fun a => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [← h1]
    exact key _ _
  · beta_reduce
    rw [← h2]
    exact key _ _
  · beta_reduce
    rw [(h3 a b h).1]
    exact key2 _ _ _
  · beta_reduce
    rw [(h3 a b h).2]
    exact key2 _ _ _

lemma tr_eig (s : κ → ℝ) (hs : ∀ i, s i * (s i * s i) = s i) (x : ℝ) :
    trace (((diagonal s) ⊗ₖ ((diagonal s) ⊗ₖ (diagonal s))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))) =
      (1 / 3) * ((∑ i, s i) ^ 3 + (x + x ^ 2) * ∑ i, s i) := by
  rw [diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
  have t0 : trace (diagonal (fun i : κ × κ × κ => s i.1 * (s i.2.1 * s i.2.2))) = (∑ i, s i) ^ 3 := by
    rw [trace_diagonal, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have t1 : trace (diagonal (fun i : κ × κ × κ => s i.1 * (s i.2.1 * s i.2.2)) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) =
      ∑ i, s i := by
    simp only [trace, diag_apply, diagonal_mul, submatrix_apply, Matrix.one_apply, id,
      Fintype.sum_prod_type, Prod.mk.injEq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp [hs]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun k _ => by simp [Ne.symm hj]
    · simp
  have t2 : trace (diagonal (fun i : κ × κ × κ => s i.1 * (s i.2.1 * s i.2.2)) * (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) =
      ∑ i, s i := by
    rw [mul_rot]
    simp only [trace, diag_apply, diagonal_mul, submatrix_apply, Matrix.one_apply, id,
      Fintype.sum_prod_type, Prod.mk.injEq]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
    · simp [hs]
    · intro k _ hk; simp [Ne.symm hk]
    · simp
    · intro j _ hj
      exact Finset.sum_eq_zero fun k _ => by
        by_cases h1 : i = k
        · subst h1; simp [hj]
        · simp [h1]
    · simp
  simp only [mul_smul_comm, mul_add, mul_one, trace_smul, trace_add, smul_eq_mul]
  rw [t0, t1, t2]
  ring

lemma mul_sw (M : Matrix τ (κ × κ × κ) ℝ) : M * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = M.submatrix id (fun x => (x.2.1, x.1, x.2.2)) :=
  mul_submatrix_one (Equiv.refl _) (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) M

lemma sw_mul (M : Matrix (κ × κ × κ) τ ℝ) :
    ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * M = M.submatrix (fun x => (x.2.1, x.1, x.2.2)) id := by
  have h : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = (1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix
      (fun x => (x.2.1, x.1, x.2.2)) (Equiv.refl _) := by
    ext ⟨x, y, z⟩ ⟨x', y', z'⟩
    simp only [submatrix_apply, Matrix.one_apply, id, Equiv.refl_apply, Prod.mk.injEq]
    congr 1
    exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
  rw [h]
  exact one_submatrix_mul _ (Equiv.refl _) M

lemma sw_cube (u : Matrix κ μ ℝ) : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * (u ⊗ₖ (u ⊗ₖ u)) = (u ⊗ₖ (u ⊗ₖ u)) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) := by
  rw [sw_mul, mul_sw]
  ext x y
  change u x.2.1 y.1 * (u x.1 y.2.1 * u x.2.2 y.2.2) = u x.1 y.2.1 * (u x.2.1 y.1 * u x.2.2 y.2.2)
  ring

lemma sw2 : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = 1 := by
  rw [mul_sw]
  rfl

lemma sw_rot : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) := by
  rw [mul_rot, mul_sw, mul_rot]
  rfl

lemma sw_eig : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) := by
  have h := rot3 (κ := κ)
  have h1 := sw_rot (κ := κ)
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = R at *
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = S at *
  have h2 : S * (R * R) = R * S := by
    calc _ = (S * R) * R := by rw [mul_assoc]
      _ = R * R * (S * R) := by rw [← mul_assoc (R * R), ← h1]
      _ = R * R * R * R * S := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [h, one_mul]
  simp only [one_pow, one_smul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, one_mul, h1, h2]
  congr 1
  abel

lemma ew_cube (u : Matrix κ μ ℝ) : (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) * (u ⊗ₖ (u ⊗ₖ u)) = (u ⊗ₖ (u ⊗ₖ u)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))))) := by
  have h := eig_cube (1 : ℝ) u
  have h1 := sw_cube u
  generalize ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = P at *
  generalize ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))) = P' at *
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = S at *
  generalize ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) = S' at *
  generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
  calc _ = ((1 / 2 : ℝ) • (1 + S)) * (C - P * C) := by rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul]
    _ = (1 / 2 : ℝ) • ((C + S * C) * (1 - P')) := by
        rw [h, Matrix.smul_mul]
        congr 1
        rw [show C - C * P' = C * (1 - P') by rw [Matrix.mul_sub, Matrix.mul_one], ← Matrix.mul_assoc,
          Matrix.add_mul, Matrix.one_mul]
    _ = _ := by
        rw [h1, ← Matrix.mul_assoc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul]

lemma ew_idem : (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) = (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) := by
  have h := eig_idem (κ := κ) (1 : ℝ) (one_pow 3)
  have h1 := sw_eig (κ := κ)
  have h2 := sw2 (κ := κ)
  generalize ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = P at *
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = S at *
  have a1 : ((1 / 2 : ℝ) • (1 + S)) * ((1 / 2 : ℝ) • (1 + S)) = (1 / 2 : ℝ) • (1 + S) := by
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h2, one_mul, one_mul, mul_one]
    module
  have a2 : (1 - P) * (1 - P) = 1 - P := by
    simp only [mul_sub, sub_mul, h, one_mul, mul_one]
    abel
  have a3 : (1 - P) * ((1 / 2 : ℝ) • (1 + S)) = ((1 / 2 : ℝ) • (1 + S)) * (1 - P) := by
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [mul_add, add_mul, mul_sub, sub_mul, one_mul, mul_one, h1]
    abel
  generalize (1 / 2 : ℝ) • (1 + S) = A at *
  calc _ = A * ((1 - P) * A) * (1 - P) := by simp only [mul_assoc]
    _ = A * A * ((1 - P) * (1 - P)) := by rw [a3]; simp only [mul_assoc]
    _ = _ := by rw [a1, a2]

lemma tr_ew (s : κ → ℝ) (hs : ∀ i, s i * (s i * s i) = s i) :
    trace (((diagonal s) ⊗ₖ ((diagonal s) ⊗ₖ (diagonal s))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))))) = (1 / 3) * ((∑ i, s i) ^ 3 - ∑ i, s i) := by
  have t := tr_eig s hs 1
  have t0 : trace ((diagonal s) ⊗ₖ ((diagonal s) ⊗ₖ (diagonal s))) = (∑ i, s i) ^ 3 := by
    rw [trace_kronecker, trace_kronecker, trace_diagonal]; ring
  have h := rot3 (κ := κ)
  have h1 := sw_rot (κ := κ)
  have h2 := rot_cube (diagonal s)
  generalize ((diagonal s) ⊗ₖ ((diagonal s) ⊗ₖ (diagonal s))) = C at *
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = R at *
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) = S at *
  have e2 : S * (R * R) = R * S := by
    calc _ = (S * R) * R := by rw [mul_assoc]
      _ = R * R * (S * R) := by rw [← mul_assoc (R * R), ← h1]
      _ = R * R * R * R * S := by rw [h1]; simp only [mul_assoc]
      _ = _ := by rw [h, one_mul]
  have k1 : trace (C * (S * R)) = trace (C * S) := by
    calc trace (C * (S * R)) = trace (C * R * (S * (R * R))) := by
          rw [e2, h1]; simp only [mul_assoc]
      _ = trace (R * R * (C * R * S)) := by
          rw [← mul_assoc, trace_mul_comm]
      _ = trace (R * (R * C) * R * S) := by simp only [mul_assoc]
      _ = trace (C * (R * R * R) * S) := by rw [h2, ← mul_assoc R C R, h2]; simp only [mul_assoc]
      _ = _ := by rw [h, mul_one]
  have k2 : trace (C * (S * (R * R))) = trace (C * S) := by
    calc trace (C * (S * (R * R))) = trace (C * (S * R) * R) := by simp only [mul_assoc]
      _ = trace (R * C * (S * R)) := by rw [trace_mul_comm, mul_assoc]
      _ = trace (C * (R * S * R)) := by rw [h2]; simp only [mul_assoc]
      _ = trace (C * (S * (R * R * R))) := by rw [← e2]; simp only [mul_assoc]
      _ = _ := by rw [h, mul_one]
  have e : C * (((1 / 2 : ℝ) • (1 + S)) * (1 - (1 / 3 : ℝ) • (1 + (1 : ℝ) • R + (1 : ℝ) ^ 2 • (R * R)))) =
      (1 / 2 : ℝ) • (C + C * S - C * ((1 / 3 : ℝ) • (1 + (1 : ℝ) • R + (1 : ℝ) ^ 2 • (R * R)))
        - (1 / 3 : ℝ) • (C * S + C * (S * R) + C * (S * (R * R)))) := by
    simp only [one_pow, one_smul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]
    module
  rw [e, trace_smul, trace_sub, trace_sub, trace_add, trace_smul, trace_add, trace_add, k1, k2, t, t0]
  simp only [smul_eq_mul]
  ring

lemma iso_ew {r : ℕ} {D : Matrix κ κ ℝ} {T : Matrix μ μ ℝ} {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ}
    {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix μ μ ℝ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ μ ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix μ κ ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix κ κ ℝ) * u c * (T : Matrix μ μ ℝ) ∧
        v c₂ = (T : Matrix μ μ ℝ) * v c * (D : Matrix κ κ ℝ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (κ × κ × κ) (μ × μ × μ) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (μ × μ × μ) (κ × κ × κ) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (((e c) ⊗ₖ ((e c) ⊗ₖ (e c))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))))) ∧ (∀ c, v c * u c = (((f c) ⊗ₖ ((f c) ⊗ₖ (f c))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))))))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((D ⊗ₖ (D ⊗ₖ D)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * u c * ((T ⊗ₖ (T ⊗ₖ T)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) ∧
        v c₂ = ((T ⊗ₖ (T ⊗ₖ T)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * v c * ((D ⊗ₖ (D ⊗ₖ D)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (u : Matrix α β ℝ) (v : Matrix β α ℝ),
      (u ⊗ₖ (u ⊗ₖ u)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.1, x.2.2)) : Matrix (β × β × β) (β × β × β) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))))) * ((v ⊗ₖ (v ⊗ₖ v)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.1, x.2.2)) : Matrix (α × α × α) (α × α × α) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) * ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ))))))) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.1, x.2.2)) : Matrix (α × α × α) (α × α × α) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) * ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ)))))) := by
    intro α β _ _ _ _ u v
    have a1 := ew_cube v
    have a2 := ew_idem (κ := α)
    have a3 := cube_mul u v
    rw [← a3]
    generalize (((1 / 2 : ℝ) • (1 + ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.1, x.2.2)) : Matrix (α × α × α) (α × α × α) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ) * ((1 : Matrix (α × α × α) (α × α × α) ℝ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℝ)))))) = P at *
    generalize (((1 / 2 : ℝ) • (1 + ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.1, x.2.2)) : Matrix (β × β × β) (β × β × β) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))))) = P' at *
    generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
    generalize (v ⊗ₖ (v ⊗ₖ v)) = C' at *
    calc _ = C * (P' * C') * P := by simp only [Matrix.mul_assoc]
      _ = C * C' * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [a2]
  have key2 : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (D : Matrix α α ℝ) (T : Matrix β β ℝ) (u : Matrix α β ℝ),
      ((D * u * T) ⊗ₖ ((D * u * T) ⊗ₖ (D * u * T))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.1, x.2.2)) : Matrix (β × β × β) (β × β × β) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))))) = (D ⊗ₖ (D ⊗ₖ D)) * ((u ⊗ₖ (u ⊗ₖ u)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.1, x.2.2)) : Matrix (β × β × β) (β × β × β) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ))))))) * (T ⊗ₖ (T ⊗ₖ T)) := by
    intro α β _ _ _ _ D T u
    rw [← cube_mul, ← cube_mul]
    have a1 := ew_cube T
    generalize (((1 / 2 : ℝ) • (1 + ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.1, x.2.2)) : Matrix (β × β × β) (β × β × β) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ) * ((1 : Matrix (β × β × β) (β × β × β) ℝ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℝ)))))) = P at *
    generalize (D ⊗ₖ (D ⊗ₖ D)) = C at *
    generalize (u ⊗ₖ (u ⊗ₖ u)) = C' at *
    generalize (T ⊗ₖ (T ⊗ₖ T)) = C'' at *
    simp only [Matrix.mul_assoc, a1]
  refine ⟨fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))))), fun a => ((v a) ⊗ₖ ((v a) ⊗ₖ (v a))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))),
    (cube_cont hu).matrix_mul continuous_const, (cube_cont hv).matrix_mul continuous_const,
    fun a => ?_, fun a => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [← h1]
    exact key _ _
  · beta_reduce
    rw [← h2]
    exact key _ _
  · beta_reduce
    rw [(h3 a b h).1]
    exact key2 _ _ _
  · beta_reduce
    rw [(h3 a b h).2]
    exact key2 _ _ _

lemma tr_blk {α β : Type} [Fintype α] [Fintype β] (A : Matrix α α ℝ) (B : Matrix β β ℝ) :
    trace (fromBlocks A 0 0 B) = trace A + trace B := by
  simp [trace, Fintype.sum_sum_type]

end cube

end

section
variable {r : ℕ}

/-- An idempotent matrix has a rank factorization. -/
lemma factor {α : Type} [Fintype α] [DecidableEq α] (e : Matrix α α ℝ) (he : e * e = e) :
    ∃ (n : ℕ) (u : Matrix α (Fin n) ℝ) (v : Matrix (Fin n) α ℝ), u * v = e ∧ v * u = 1 := by
  let f := toLin' e
  have hf : ∀ x, f (f x) = f x := fun x => by
    change toLin' e (toLin' e x) = toLin' e x
    rw [← LinearMap.comp_apply, ← toLin'_mul, he]
  let W := LinearMap.range f
  let φ : W ≃ₗ[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := (Module.finBasis ℝ W).equivFun
  refine ⟨_, LinearMap.toMatrix' (W.subtype ∘ₗ φ.symm.toLinearMap),
    LinearMap.toMatrix' (φ.toLinearMap ∘ₗ f.rangeRestrict), ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : (W.subtype ∘ₗ φ.symm.toLinearMap) ∘ₗ φ.toLinearMap ∘ₗ f.rangeRestrict = f := by
      ext x
      simp
    rw [this]
    exact LinearMap.toMatrix'_toLin' e
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have h : f.rangeRestrict (φ.symm x : W) = φ.symm x := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := (φ.symm x).property
      change f (φ.symm x : W) = _
      rw [← hy, hf]
    simp [h]

lemma ex_std {κ : Type} [Fintype κ] [DecidableEq κ] (e0 D : Matrix κ κ ℝ) (hi : e0 * e0 = e0)
    (hc : e0 = D * e0 * D) (hD : D * D = 1) (r : ℕ) : ∃ p q : ℕ,
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ (Fin p ⊕ Fin q) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin p ⊕ Fin q) κ ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (e0)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix κ κ ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) * v c * (D : Matrix κ κ ℝ)) ∧
    trace e0 = p + q ∧ trace (D * e0) = q - p := by
  have hcom : D * e0 = e0 * D := by
    calc D * e0 = D * (D * e0 * D) := by rw [← hc]
      _ = (D * D) * e0 * D := by simp only [mul_assoc]
      _ = _ := by rw [hD, one_mul]
  have hDe : D * e0 * (D * e0) = e0 := by
    calc _ = D * (e0 * D) * e0 := by simp only [mul_assoc]
      _ = (D * D) * (e0 * e0) := by rw [← hcom]; simp only [mul_assoc]
      _ = _ := by rw [hD, hi, one_mul]
  have hee : e0 * (D * e0) = D * e0 := by rw [← mul_assoc, ← hcom, mul_assoc, hi]
  have hee' : D * e0 * e0 = D * e0 := by rw [mul_assoc, hi]
  have hm : ((1 / 2 : ℝ) • (e0 - D * e0)) * ((1 / 2 : ℝ) • (e0 - D * e0)) =
      (1 / 2 : ℝ) • (e0 - D * e0) := by
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, hi, hDe, hee, hee']
    module
  have hp : ((1 / 2 : ℝ) • (e0 + D * e0)) * ((1 / 2 : ℝ) • (e0 + D * e0)) =
      (1 / 2 : ℝ) • (e0 + D * e0) := by
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hi, hDe, hee, hee']
    module
  have hmp : ((1 / 2 : ℝ) • (e0 - D * e0)) * ((1 / 2 : ℝ) • (e0 + D * e0)) = 0 := by
    rw [smul_mul_smul_comm, sub_mul, mul_add, mul_add, hi, hDe, hee, hee']
    module
  have hpm : ((1 / 2 : ℝ) • (e0 + D * e0)) * ((1 / 2 : ℝ) • (e0 - D * e0)) = 0 := by
    rw [smul_mul_smul_comm, add_mul, mul_sub, mul_sub, hi, hDe, hee, hee']
    module
  have hDD : D * (D * e0) = e0 := by rw [← mul_assoc, hD, one_mul]
  have hDm : D * ((1 / 2 : ℝ) • (e0 - D * e0)) = -((1 / 2 : ℝ) • (e0 - D * e0)) := by
    rw [mul_smul_comm, mul_sub, hDD]
    module
  have hDp : D * ((1 / 2 : ℝ) • (e0 + D * e0)) = (1 / 2 : ℝ) • (e0 + D * e0) := by
    rw [mul_smul_comm, mul_add, hDD]
    module
  have hsum : (1 / 2 : ℝ) • (e0 - D * e0) + (1 / 2 : ℝ) • (e0 + D * e0) = e0 := by module
  have hmD : ((1 / 2 : ℝ) • (e0 - D * e0)) * D = -((1 / 2 : ℝ) • (e0 - D * e0)) := by
    rw [← hDm, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, mul_assoc D e0 D, ← hcom]
  have hpD : ((1 / 2 : ℝ) • (e0 + D * e0)) * D = (1 / 2 : ℝ) • (e0 + D * e0) := by
    nth_rewrite 2 [← hDp]
    rw [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, mul_assoc D e0 D, ← hcom]
  have tm : trace e0 = trace ((1 / 2 : ℝ) • (e0 - D * e0)) + trace ((1 / 2 : ℝ) • (e0 + D * e0)) := by
    rw [trace_smul, trace_sub, trace_smul, trace_add, smul_eq_mul, smul_eq_mul]; ring
  have tp : trace (D * e0) =
      trace ((1 / 2 : ℝ) • (e0 + D * e0)) - trace ((1 / 2 : ℝ) • (e0 - D * e0)) := by
    rw [trace_smul, trace_smul, trace_sub, trace_add, smul_eq_mul, smul_eq_mul]; ring
  generalize (1 / 2 : ℝ) • (e0 - D * e0) = m at *
  generalize (1 / 2 : ℝ) • (e0 + D * e0) = l at *
  obtain ⟨p', u, v, uv, vu⟩ := factor m hm
  obtain ⟨q', u', v', uv', vu'⟩ := factor l hp
  have hpp : trace m = p' := by
    rw [← uv, trace_mul_comm, vu, trace_one, Fintype.card_fin]
  have hqq : trace l = q' := by
    rw [← uv', trace_mul_comm, vu', trace_one, Fintype.card_fin]
  rw [hpp, hqq] at tm tp
  have mu : m * u = u := by rw [← uv, Matrix.mul_assoc, vu, Matrix.mul_one]
  have vm : v * m = v := by rw [← uv, ← Matrix.mul_assoc, vu, Matrix.one_mul]
  have lu : l * u' = u' := by rw [← uv', Matrix.mul_assoc, vu', Matrix.mul_one]
  have vl : v' * l = v' := by rw [← uv', ← Matrix.mul_assoc, vu', Matrix.one_mul]
  have z1 : v * u' = 0 := by
    rw [← vm, ← lu, Matrix.mul_assoc, ← Matrix.mul_assoc m, hmp, Matrix.zero_mul, Matrix.mul_zero]
  have z2 : v' * u = 0 := by
    rw [← vl, ← mu, Matrix.mul_assoc, ← Matrix.mul_assoc l, hpm, Matrix.zero_mul, Matrix.mul_zero]
  have du : D * u = -u := by rw [← mu, ← Matrix.mul_assoc, hDm, Matrix.neg_mul]
  have du' : D * u' = u' := by rw [← lu, ← Matrix.mul_assoc, hDp]
  have dv : v * D = -v := by rw [← vm, Matrix.mul_assoc, hmD, Matrix.mul_neg]
  have dv' : v' * D = v' := by rw [← vl, Matrix.mul_assoc, hpD]
  refine ⟨p', q', ?_, tm, tp⟩
  refine ⟨fun _ => fromCols u u', fun _ => fromRows v v', continuous_const, continuous_const,
    fun a => ?_, fun a => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · rw [fromCols_mul_fromRows, uv, uv', hsum]
  · rw [fromRows_mul_fromCols, vu, vu', z1, z2]
    exact fromBlocks_one
  · beta_reduce
    rw [mul_fromCols, du, du', fromCols_mul_fromBlocks]
    ext i j
    rcases j with j | j <;> simp
  · beta_reduce
    rw [Matrix.mul_assoc, fromRows_mul, dv, dv', fromBlocks_mul_fromRows]
    ext i j
    rcases i with i | i <;> simp

lemma sgn_sq {p q : ℕ} : (fromBlocks (-1) 0 0 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) *
    fromBlocks (-1) 0 0 1 = 1 := by
  rw [fromBlocks_multiply]; simp

lemma to_std {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℝ)
    (hD : D * D = 1) (r p q : ℕ) (h0 : trace (1 : Matrix κ κ ℝ) = p + q) (h1 : trace D = q - p) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ (Fin p ⊕ Fin q) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin p ⊕ Fin q) κ ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix κ κ ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) * v c * (D : Matrix κ κ ℝ)) := by
  obtain ⟨p', q', h, k0, k1⟩ := ex_std (1 : Matrix κ κ ℝ) D (one_mul 1) (by rw [mul_one, hD]) hD r
  rw [mul_one] at k1
  have e1 : (p' : ℝ) = p := by linear_combination (h0 - k0 - h1 + k1) / 2
  have e2 : (q' : ℝ) = q := by linear_combination (h0 - k0 + h1 - k1) / 2
  obtain rfl : p' = p := by exact_mod_cast e1
  obtain rfl : q' = q := by exact_mod_cast e2
  exact h

lemma tr_sgn (p q : ℕ) :
    trace (fromBlocks (-1) 0 0 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) = q - p := by
  rw [tr_blk, trace_neg, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin]; ring

lemma tr_one (p q : ℕ) : trace (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) = p + q := by
  rw [trace_one]; simp

lemma blk_sq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A * A = 1) (hB : B * B = 1) :
    fromBlocks A 0 0 B * fromBlocks A 0 0 B = 1 := by
  rw [fromBlocks_multiply]; simp [hA, hB]

lemma std_add (r p q p' q' : ℕ) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) (Fin (p + p') ⊕ Fin (q + q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (p + p') ⊕ Fin (q + q')) ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (fromBlocks (-1) 0 0 1) 0 0 (fromBlocks (-1) 0 0 1)) : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (p + p') ⊕ Fin (q + q')) (Fin (p + p') ⊕ Fin (q + q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (p + p') ⊕ Fin (q + q')) (Fin (p + p') ⊕ Fin (q + q')) ℝ) * v c * ((fromBlocks (fromBlocks (-1) 0 0 1) 0 0 (fromBlocks (-1) 0 0 1)) : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ℝ)) := by
  refine to_std _ (blk_sq sgn_sq sgn_sq) r _ _ ?_ ?_
  · rw [trace_one]
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast; ring
  · rw [tr_blk, tr_sgn, tr_sgn]
    push_cast; ring

lemma std_sum {P Q P' Q' R S R' S' : ℕ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ))) (k : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R) ⊕ Fin (S)) (Fin (R') ⊕ Fin (S')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R') ⊕ Fin (S')) (Fin (R) ⊕ Fin (S)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R') ⊕ Fin (S')) (Fin (R') ⊕ Fin (S')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R') ⊕ Fin (S')) (Fin (R') ⊕ Fin (S')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℝ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P + R) ⊕ Fin (Q + S)) (Fin (P' + R') ⊕ Fin (Q' + S')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P' + R') ⊕ Fin (Q' + S')) (Fin (P + R) ⊕ Fin (Q + S)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P + R) ⊕ Fin (Q + S)) (Fin (P + R) ⊕ Fin (Q + S)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P' + R') ⊕ Fin (Q' + S')) (Fin (P' + R') ⊕ Fin (Q' + S')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P' + R') ⊕ Fin (Q' + S')) (Fin (P' + R') ⊕ Fin (Q' + S')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P + R) ⊕ Fin (Q + S)) (Fin (P + R) ⊕ Fin (Q + S)) ℝ)) := by
  have h1 := iso_sum h k
  simp only [fromBlocks_one] at h1
  have o : ∀ {κ : Type} [Fintype κ] [DecidableEq κ], (1 : Matrix κ κ ℝ) * 1 = 1 := by
    intro κ _ _; exact one_mul 1
  exact iso_trans (fun _ => o) (blk_sq sgn_sq sgn_sq) (fun _ => o)
    (iso_trans (fun _ => o) (blk_sq sgn_sq sgn_sq) (fun _ => o) (iso_symm (std_add r P Q R S)) h1)
    (std_add r P' Q' R' S')

lemma std_refl (P Q : ℕ) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)) := iso_refl_one sgn_sq

lemma std_trans {P Q P' Q' R S : ℕ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ))) (k : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (R) ⊕ Fin (S)) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R) ⊕ Fin (S)) (Fin (P') ⊕ Fin (Q')) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ))) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (R) ⊕ Fin (S)) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R) ⊕ Fin (S)) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)) :=
  iso_trans (fun _ => one_mul 1) sgn_sq (fun _ => one_mul 1) h k

/-- Clifford matrices. -/
lemma cliff (r : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (A B : (Fin (r + 1) → ℝ) → Matrix κ κ ℝ), Fintype.card κ = 2 ^ r ∧
    Continuous A ∧ Continuous B ∧ (∀ x, A (-x) = -A x) ∧ (∀ x, B (-x) = -B x) ∧
    (∀ x, A x * B x = (dotProduct x x) • 1) ∧
    (∀ x, B x * A x = (dotProduct x x) • 1) := by
  induction r with
  | zero =>
    have hc : Continuous fun x : Fin (0 + 1) → ℝ => (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
      (continuous_apply 0).smul continuous_const
    refine ⟨Fin 1, inferInstance, inferInstance, fun x => (x 0) • 1,
      fun x => (x 0) • 1, by simp, hc, hc, ?_, ?_, ?_, ?_⟩ <;> intro x
    · simp
    · simp
    · beta_reduce
      rw [show dotProduct x x = x 0 * x 0 by simp [dotProduct], Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
    · beta_reduce
      rw [show dotProduct x x = x 0 * x 0 by simp [dotProduct], Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul]
  | succ r ih =>
    obtain ⟨κ, _, _, A, B, hκ, hA, hB, nA, nB, hAB, hBA⟩ := ih
    have hi : Continuous fun x : Fin (r + 1 + 1) → ℝ => fun i : Fin (r + 1) => x i.succ :=
      continuous_pi fun i => continuous_apply _
    have ht : Continuous fun x : Fin (r + 1 + 1) → ℝ => (x 0) • (1 : Matrix κ κ ℝ) :=
      (continuous_apply 0).smul continuous_const
    have hdot : ∀ x : Fin (r + 1 + 1) → ℝ, dotProduct x x =
        x 0 * x 0 + dotProduct (fun i : Fin (r + 1) => x i.succ) (fun i => x i.succ) := by
      intro x
      simp only [dotProduct]
      rw [Fin.sum_univ_succ]
    refine ⟨κ ⊕ κ, inferInstance, inferInstance,
      fun x => fromBlocks (A fun i => x i.succ) ((x 0) • 1) (-((x 0) • 1))
        (B fun i => x i.succ),
      fun x => fromBlocks (B fun i => x i.succ) (-((x 0) • 1)) ((x 0) • 1)
        (A fun i => x i.succ), ?_, (hA.comp hi).matrix_fromBlocks ht ht.neg (hB.comp hi),
      (hB.comp hi).matrix_fromBlocks ht.neg ht (hA.comp hi), ?_, ?_, ?_, ?_⟩
    · rw [Fintype.card_sum, hκ]; ring
    · intro x
      have h1 : (fun i : Fin (r + 1) => (-x) i.succ) = -fun i : Fin (r + 1) => x i.succ := rfl
      beta_reduce
      rw [h1, nA, nB, fromBlocks_neg]
      simp
    · intro x
      have h1 : (fun i : Fin (r + 1) => (-x) i.succ) = -fun i : Fin (r + 1) => x i.succ := rfl
      beta_reduce
      rw [h1, nA, nB, fromBlocks_neg]
      simp
    · intro x
      rw [fromBlocks_multiply, hAB, hBA, hdot x, ← fromBlocks_one, fromBlocks_smul]
      congr 1
      · simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.neg_mul, neg_neg, smul_smul]
        push_cast; module
      · simp
      · simp
      · simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.neg_mul, neg_neg, smul_smul]
        push_cast; module
    · intro x
      rw [fromBlocks_multiply, hAB, hBA, hdot x, ← fromBlocks_one, fromBlocks_smul]
      congr 1
      · simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.neg_mul, neg_neg, smul_smul]
        push_cast; module
      · simp
      · simp
      · simp only [Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
          Matrix.neg_mul, neg_neg, smul_smul]
        push_cast; module

lemma cliff_iso (r : ℕ) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (2 ^ r) ⊕ Fin (0)) (Fin (0) ⊕ Fin (2 ^ r)) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (0) ⊕ Fin (2 ^ r)) (Fin (2 ^ r) ⊕ Fin (0)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (2 ^ r) ⊕ Fin (0)) (Fin (2 ^ r) ⊕ Fin (0)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (2 ^ r)) (Fin (0) ⊕ Fin (2 ^ r)) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (2 ^ r)) (Fin (0) ⊕ Fin (2 ^ r)) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (2 ^ r) ⊕ Fin (0)) (Fin (2 ^ r) ⊕ Fin (0)) ℝ)) := by
  obtain ⟨κ, i1, i2, A, B, hκ, hA, hB, nA, nB, hAB, hBA⟩ := cliff r
  have h1 := to_std (-1 : Matrix κ κ ℝ) (by simp) r (2 ^ r) 0 (by rw [trace_one, hκ]; simp)
    (by rw [trace_neg, trace_one, hκ]; simp)
  have h2 := to_std (1 : Matrix κ κ ℝ) (by simp) r 0 (2 ^ r) (by rw [trace_one, hκ]; simp)
    (by rw [trace_one, hκ]; simp)
  have h3 : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((1 : Matrix κ κ ℝ))) ∧ (∀ c, v c * u c = ((1 : Matrix κ κ ℝ))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((-1) : Matrix κ κ ℝ) * u c * (1 : Matrix κ κ ℝ) ∧
        v c₂ = (1 : Matrix κ κ ℝ) * v c * ((-1) : Matrix κ κ ℝ)) := by
    refine ⟨fun a => A a.val, fun a => B a.val, hA.comp continuous_subtype_val,
      hB.comp continuous_subtype_val, fun a => ?_, fun a => ?_, fun a b h => ⟨?_, ?_⟩⟩
    · rw [hAB, a.property]; simp
    · rw [hBA, a.property]; simp
    · beta_reduce
      rw [h, nA]; simp
    · beta_reduce
      rw [h, nB]; simp
  exact iso_trans (fun _ => one_mul 1) (one_mul 1) (fun _ => one_mul 1)
    (iso_trans (fun _ => one_mul 1) (by simp) (fun _ => one_mul 1) (iso_symm h1) h3) h2

lemma rep_cliff (r m : ℕ) : ∀ k : ℕ, k = m * 2 ^ r → (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (k) ⊕ Fin (0)) (Fin (0) ⊕ Fin (k)) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (0) ⊕ Fin (k)) (Fin (k) ⊕ Fin (0)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (k) ⊕ Fin (0)) (Fin (k) ⊕ Fin (0)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (k)) (Fin (0) ⊕ Fin (k)) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (k)) (Fin (0) ⊕ Fin (k)) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (k) ⊕ Fin (0)) (Fin (k) ⊕ Fin (0)) ℝ)) := by
  induction m with
  | zero =>
    intro k hk
    obtain rfl : k = 0 := by rw [hk, Nat.zero_mul]
    exact std_refl 0 0
  | succ m ih =>
    intro k hk
    obtain rfl : k = m * 2 ^ r + 2 ^ r := by rw [hk, Nat.succ_mul]
    exact std_sum (ih _ rfl) (cliff_iso r)

/-- An odd multiple of M and a power of two give M. -/
lemma odd_mem (M p : ℤ) (h : ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)) ∧ (P : ℤ) - P' = M * (2 * p - 1) ∧
    (Q' : ℤ) - Q = M * (2 * p - 1)) :
    ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)) ∧ (P : ℤ) - P' = M ∧ (Q' : ℤ) - Q = M := by
  obtain ⟨Zr, hZ⟩ : ∃ Zr : AddSubgroup ℤ, ∀ d, d ∈ Zr ↔ ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)) ∧
      (P : ℤ) - P' = d ∧ (Q' : ℤ) - Q = d := ⟨
    { carrier := {d | ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)) ∧ (P : ℤ) - P' = d ∧ (Q' : ℤ) - Q = d}
      zero_mem' := ⟨0, 0, 0, 0, std_refl _ _, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨P, Q, P', Q', h, h1, h2⟩ ⟨R, S, R', S', k, k1, k2⟩
        refine ⟨P + R, Q + S, P' + R', Q' + S', std_sum h k, ?_, ?_⟩ <;> push_cast <;> omega
      neg_mem' := by
        rintro a ⟨P, Q, P', Q', h, h1, h2⟩
        exact ⟨P', Q', P, Q, iso_symm h, by omega, by omega⟩ }, fun d => Iff.rfl⟩
  have hz : (2 ^ r : ℤ) ∈ Zr :=
    (hZ _).2 ⟨2 ^ r, 0, 0, 2 ^ r, cliff_iso r, by simp, by simp⟩
  replace h := (hZ _).2 h
  refine (hZ _).1 ?_
  have hc : IsCoprime (2 * p - 1) ((2 : ℤ) ^ r) := by
    refine IsCoprime.pow_right ⟨-1, p, by ring⟩
  obtain ⟨x, y, hxy⟩ := hc
  have h1 := Zr.zsmul_mem h x
  have h2 := Zr.zsmul_mem hz (y * M)
  have h3 := Zr.add_mem h1 h2
  have e : x • (M * (2 * p - 1)) + (y * M) • (2 : ℤ) ^ r = M := by
    simp only [smul_eq_mul]
    linear_combination M * hxy
  rwa [e] at h3

/-- From stable triviality to an odd clutching matrix. -/
lemma clutch (r M : ℕ) (h : ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℝ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℝ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℝ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℝ)) ∧ (P : ℤ) - P' = M ∧
    (Q' : ℤ) - Q = M) :
    ∃ q : ℕ, ∃ F : C({a : Fin (r + 1) → ℝ // dotProduct a a = 1}, Matrix (Fin M ⊕ Fin q) (Fin M ⊕ Fin q) ℝ),
      (∀ a, IsUnit (F a).det) ∧
      ∀ a b : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, b.val = -a.val → F b = F a * Matrix.fromBlocks (-1) 0 0 1 := by
  obtain ⟨P, Q, P', Q', h, h1, h2⟩ := h
  obtain rfl : P = P' + M := by omega
  obtain rfl : Q' = Q + M := by omega
  have hN : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  obtain ⟨t, ht⟩ : ∃ t, P' * 2 ^ r = P' + t := ⟨P' * 2 ^ r - P', by
    have := Nat.mul_le_mul_left P' hN; omega⟩
  have hc := rep_cliff r P' (P' + t) ht.symm
  have k1 := std_sum (std_refl (r := r) M Q) (iso_symm hc)
  rw [show M + (P' + t) = P' + M + t by ring] at k1
  have k2 := std_sum (std_refl (r := r) 0 (Q + M)) hc
  rw [show 0 + (P' + t) = P' + t by ring] at k2
  have k3 := std_trans (std_trans k1 (std_sum h (std_refl t 0))) k2
  obtain ⟨u, v, hu, hv, uv, vu, e⟩ := k3
  let φ : Fin (0 + 0) ⊕ Fin (Q + M + (P' + t)) ≃ Fin (M + 0) ⊕ Fin (Q + (P' + t)) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; ring)
  have hm : ∀ a, (v a).submatrix φ.symm id * (u a).submatrix id φ.symm = 1 := by
    intro a
    have h5 := submatrix_mul_equiv (v a) (u a) φ.symm (Equiv.refl _) φ.symm
    rw [vu a] at h5
    exact h5.trans (submatrix_one_equiv φ.symm)
  refine ⟨Q + (P' + t), ⟨fun a => (v a).submatrix φ.symm id, hv.matrix_submatrix _ _⟩, ?_, ?_⟩
  · intro a
    exact (isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (hm a))
  · intro a b hab
    have h5 := (e a b hab).2
    change (v b).submatrix φ.symm id = (v a).submatrix φ.symm id * _
    rw [h5]
    have h6 : (fromBlocks (-1) 0 0 1 : Matrix (Fin (0 + 0) ⊕ Fin (Q + M + (P' + t)))
        (Fin (0 + 0) ⊕ Fin (Q + M + (P' + t))) ℝ) = 1 := by
      ext i j
      rcases i with i | i
      · exact i.elim0
      · rcases j with j | j
        · exact j.elim0
        · simp [Matrix.one_apply]
    rw [h6, Matrix.one_mul]
    rfl

end

section
lemma sgn_diag {p q : ℕ} : (fromBlocks (-1) 0 0 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℝ) =
    diagonal (Sum.elim (fun _ => -1) fun _ => 1) := by
  rw [← fromBlocks_diagonal]
  congr 1
  · ext i j; by_cases h : i = j <;> simp [h]

lemma kr_sq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A * A = 1) (hB : B * B = 1) :
    (A ⊗ₖ B) * (A ⊗ₖ B) = 1 := by
  rw [← mul_kronecker_mul, hA, hB, one_kronecker_one]

lemma kr_idem {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A * A = A) (hB : B * B = B) :
    (A ⊗ₖ B) * (A ⊗ₖ B) = A ⊗ₖ B := by
  rw [← mul_kronecker_mul, hA, hB]

lemma blk_idem {α β : Type} [Fintype α] [Fintype β]
    {A : Matrix α α ℝ} {B : Matrix β β ℝ} (hA : A * A = A) (hB : B * B = B) :
    fromBlocks A 0 0 B * fromBlocks A 0 0 B = fromBlocks A 0 0 B := by
  rw [fromBlocks_multiply]; simp [hA, hB]

lemma cub_idem {κ : Type} [Fintype κ] [DecidableEq κ] (x : ℝ) (hx : x ^ 3 = 1)
    (e : Matrix κ κ ℝ) (he : e * e = e) :
    ((e ⊗ₖ (e ⊗ₖ e)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))) * ((e ⊗ₖ (e ⊗ₖ e)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))) = (e ⊗ₖ (e ⊗ₖ e)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) := by
  have a1 := eig_cube x e
  have a2 := eig_idem (κ := κ) x hx
  have a3 := cube_mul e e
  rw [he] at a3
  generalize ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = P at *
  generalize (e ⊗ₖ (e ⊗ₖ e)) = C at *
  calc _ = C * (P * C) * P := by simp only [Matrix.mul_assoc]
    _ = C * C * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [a2, a3]

lemma eig_sgn {κ : Type} [Fintype κ] [DecidableEq κ] (x : ℝ) (D : Matrix κ κ ℝ) (hD : D * D = 1) :
    ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = (D ⊗ₖ (D ⊗ₖ D)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) * (D ⊗ₖ (D ⊗ₖ D)) := by
  have a1 := eig_cube x D
  have a3 := cube_mul D D
  rw [hD, one_kronecker_one, one_kronecker_one] at a3
  generalize ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = P at *
  generalize (D ⊗ₖ (D ⊗ₖ D)) = C at *
  rw [Matrix.mul_assoc, a1, ← Matrix.mul_assoc, a3, Matrix.one_mul]

lemma cub_idem_w {κ : Type} [Fintype κ] [DecidableEq κ] (e : Matrix κ κ ℝ) (he : e * e = e) :
    ((e ⊗ₖ (e ⊗ₖ e)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))))) * ((e ⊗ₖ (e ⊗ₖ e)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))))) = (e ⊗ₖ (e ⊗ₖ e)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) := by
  have a1 := ew_cube e
  have a2 := ew_idem (κ := κ)
  have a3 := cube_mul e e
  rw [he] at a3
  generalize (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) = P at *
  generalize (e ⊗ₖ (e ⊗ₖ e)) = C at *
  calc _ = C * (P * C) * P := by simp only [Matrix.mul_assoc]
    _ = C * C * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [a2, a3]

lemma ew_sgn {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℝ) (hD : D * D = 1) :
    (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) = (D ⊗ₖ (D ⊗ₖ D)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) * (D ⊗ₖ (D ⊗ₖ D)) := by
  have a1 := ew_cube D
  have a3 := cube_mul D D
  rw [hD, one_kronecker_one, one_kronecker_one] at a3
  generalize (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) = P at *
  generalize (D ⊗ₖ (D ⊗ₖ D)) = C at *
  rw [Matrix.mul_assoc, a1, ← Matrix.mul_assoc, a3, Matrix.one_mul]

end

section
lemma cub_ent_w {κ : Type} [Fintype κ] [DecidableEq κ] (f : Matrix κ κ ℝ) :
    (f ⊗ₖ (f ⊗ₖ f)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) = Matrix.of fun p q : κ × κ × κ => (2 * (f p.1 q.1 * (f p.2.1 q.2.1 * f p.2.2 q.2.2)) +
      2 * (f p.1 q.2.1 * (f p.2.1 q.1 * f p.2.2 q.2.2)) -
      f p.1 q.2.1 * (f p.2.1 q.2.2 * f p.2.2 q.1) -
      f p.1 q.2.2 * (f p.2.1 q.1 * f p.2.2 q.2.1) -
      f p.1 q.2.2 * (f p.2.1 q.2.1 * f p.2.2 q.1) -
      f p.1 q.1 * (f p.2.1 q.2.2 * f p.2.2 q.2.1)) / 6 := by
  have h1 := mul_rot (f ⊗ₖ (f ⊗ₖ f))
  have h2 := mul_rot ((f ⊗ₖ (f ⊗ₖ f)) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))
  have h3 := mul_sw (f ⊗ₖ (f ⊗ₖ f))
  have h4 := mul_rot ((f ⊗ₖ (f ⊗ₖ f)) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))
  have h5 := mul_rot ((f ⊗ₖ (f ⊗ₖ f)) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))
  have e : ∀ C R S : Matrix (κ × κ × κ) (κ × κ × κ) ℝ,
      C * (((1 / 2 : ℝ) • (1 + S)) * (1 - (1 / 3 : ℝ) • (1 + (1 : ℝ) • R + (1 : ℝ) ^ 2 • (R * R)))) =
      (1 / 6 : ℝ) • ((2 : ℝ) • C + (2 : ℝ) • (C * S) - C * R - C * R * R - C * S * R - C * S * R * R) := by
    intro C R S
    simp only [one_pow, one_smul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, mul_assoc]
    module
  rw [e, h5, h4, h3, h2, h1]
  ext p q
  change (1 / 6 : ℝ) * (2 * (f p.1 q.1 * (f p.2.1 q.2.1 * f p.2.2 q.2.2)) +
      2 * (f p.1 q.2.1 * (f p.2.1 q.1 * f p.2.2 q.2.2)) -
      f p.1 q.2.1 * (f p.2.1 q.2.2 * f p.2.2 q.1) -
      f p.1 q.2.2 * (f p.2.1 q.1 * f p.2.2 q.2.1) -
      f p.1 q.2.2 * (f p.2.1 q.2.1 * f p.2.2 q.1) -
      f p.1 q.1 * (f p.2.1 q.2.2 * f p.2.2 q.2.1)) = _
  rw [of_apply]
  ring

end

section
section mon
variable {X : Type} [TopologicalSpace X] {α β γ α' β' : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] [Fintype α'] [DecidableEq α']
  [Fintype β'] [DecidableEq β']

lemma jsymm {e : X → Matrix α α ℝ} {f : X → Matrix β β ℝ} (h : (∃ (u : X → Matrix α β ℝ) (v : X → Matrix β α ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) : (∃ (u : X → Matrix β α ℝ) (v : X → Matrix α β ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ ∀ c, v c * u c = e c) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  exact ⟨v, u, hv, hu, h2, h1⟩

lemma jtrans {e : X → Matrix α α ℝ} {f : X → Matrix β β ℝ} {g : X → Matrix γ γ ℝ}
    (he : (∀ c, e c * e c = e c)) (hg : (∀ c, g c * g c = g c)) (h : (∃ (u : X → Matrix α β ℝ) (v : X → Matrix β α ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) (h' : (∃ (u : X → Matrix β γ ℝ) (v : X → Matrix γ β ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ ∀ c, v c * u c = g c)) : (∃ (u : X → Matrix α γ ℝ) (v : X → Matrix γ α ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = g c) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  obtain ⟨u', v', hu', hv', h1', h2'⟩ := h'
  refine ⟨fun a => u a * u' a, fun a => v' a * v a, hu.matrix_mul hu', hv'.matrix_mul hv,
    fun a => ?_, fun a => ?_⟩
  · calc _ = u a * (u' a * v' a) * v a := by simp only [Matrix.mul_assoc]
      _ = (u a * v a) * (u a * v a) := by rw [h1', ← h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, he]
  · calc _ = v' a * (v a * u a) * u' a := by simp only [Matrix.mul_assoc]
      _ = (v' a * u' a) * (v' a * u' a) := by rw [h2, ← h1']; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h2', hg]

lemma jsum {e : X → Matrix α α ℝ} {f : X → Matrix β β ℝ} {e' : X → Matrix α' α' ℝ}
    {f' : X → Matrix β' β' ℝ} (h : (∃ (u : X → Matrix α β ℝ) (v : X → Matrix β α ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) (h' : (∃ (u : X → Matrix α' β' ℝ) (v : X → Matrix β' α' ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e' c) ∧ ∀ c, v c * u c = f' c)) :
    (∃ (u : X → Matrix (α ⊕ α') (β ⊕ β') ℝ) (v : X → Matrix (β ⊕ β') (α ⊕ α') ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (e c) 0 0 (e' c))) ∧ ∀ c, v c * u c = (fromBlocks (f c) 0 0 (f' c))) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  obtain ⟨u', v', hu', hv', h1', h2'⟩ := h'
  refine ⟨fun a => fromBlocks (u a) 0 0 (u' a), fun a => fromBlocks (v a) 0 0 (v' a),
    hu.matrix_fromBlocks continuous_const continuous_const hu',
    hv.matrix_fromBlocks continuous_const continuous_const hv', fun a => ?_, fun a => ?_⟩
  · simp [fromBlocks_multiply, h1, h1']
  · simp [fromBlocks_multiply, h2, h2']

lemma jperm {e : X → Matrix α α ℝ} {f : X → Matrix β β ℝ} (hc : Continuous e) (he : (∀ c, e c * e c = e c))
    (σ : β ≃ α) (h : ∀ c, f c = (e c).submatrix σ σ) : (∃ (u : X → Matrix α β ℝ) (v : X → Matrix β α ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c) := by
  refine ⟨fun a => (e a).submatrix id σ, fun a => (e a).submatrix σ id, hc.matrix_submatrix _ _,
    hc.matrix_submatrix _ _, fun a => ?_, fun a => ?_⟩
  · beta_reduce
    rw [submatrix_mul_equiv, he, submatrix_id_id]
  · beta_reduce
    rw [h, ← submatrix_mul _ _ _ _ _ Function.bijective_id, he]

lemma jid {e : X → Matrix α α ℝ} {f : X → Matrix β β ℝ} (he : (∀ c, e c * e c = e c)) (hf : (∀ c, f c * f c = f c)) (c : X) :
    fromBlocks (e c) 0 0 (f c) * fromBlocks (e c) 0 0 (f c) = fromBlocks (e c) 0 0 (f c) :=
  blk_idem (he c) (hf c)

lemma jcont {e : X → Matrix α α ℝ} {f : X → Matrix β β ℝ} (he : Continuous e) (hf : Continuous f) :
    Continuous (fun c => fromBlocks (e c) 0 0 (f c)) :=
  he.matrix_fromBlocks continuous_const continuous_const hf

end mon

/-- The commutative monoid of isomorphism classes of vector bundles on a space. -/
lemma mon (X : Type) [TopologicalSpace X] : ∃ (M : Type) (_ : AddCommMonoid M)
    (cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℝ) → M),
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℝ)
      (f : X → Matrix μ μ ℝ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      (cl κ e = cl μ f ↔ (∃ (u : X → Matrix κ μ ℝ) (v : X → Matrix μ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c))) ∧
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℝ)
      (f : X → Matrix μ μ ℝ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      cl (κ ⊕ μ) (fun c => fromBlocks (e c) 0 0 (f c)) = cl κ e + cl μ f) := by
  classical
  let B : Type := Σ n : ℕ, {e : X → Matrix (Fin n) (Fin n) ℝ // Continuous e ∧ (∀ c, e c * e c = e c)}
  let R : Setoid B :=
    { r := fun x y => (∃ (u : X → Matrix (Fin x.1) (Fin y.1) ℝ) (v : X → Matrix (Fin y.1) (Fin x.1) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = x.2.1 c) ∧ ∀ c, v c * u c = y.2.1 c)
      iseqv := ⟨fun x => jperm x.2.2.1 x.2.2.2 (Equiv.refl _) fun _ => rfl, fun h => jsymm h,
        fun {x y z} h h' => jtrans x.2.2.2 z.2.2.2 h h'⟩ }
  let mk : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : X → Matrix κ κ ℝ), Continuous e → (∀ c, e c * e c = e c) → B :=
    fun κ _ _ e hc hi => ⟨Fintype.card κ, fun a => (e a).submatrix (Fintype.equivFin κ).symm
      (Fintype.equivFin κ).symm, hc.matrix_submatrix _ _, fun a => by
        beta_reduce; rw [submatrix_mul_equiv, hi]⟩
  have hmk : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : X → Matrix κ κ ℝ) (hc : Continuous e)
      (hi : (∀ c, e c * e c = e c)), (∃ (u : X → Matrix κ (Fin (mk κ e hc hi).1) ℝ) (v : X → Matrix (Fin (mk κ e hc hi).1) κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = (mk κ e hc hi).2.1 c) := fun κ _ _ e hc hi =>
    jperm hc hi (Fintype.equivFin κ).symm fun _ => rfl
  let ad : B → B → B := fun x y => mk (Fin x.1 ⊕ Fin y.1) (fun c => fromBlocks (x.2.1 c) 0 0 (y.2.1 c))
    (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2)
  have key : ∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
      (e : X → Matrix κ κ ℝ) (f : X → Matrix μ μ ℝ) (h1 : Continuous e) (h2 : (∀ c, e c * e c = e c))
      (h3 : Continuous f) (h4 : (∀ c, f c * f c = f c)), (∃ (u : X → Matrix κ μ ℝ) (v : X → Matrix μ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c) → R.r (mk κ e h1 h2) (mk μ f h3 h4) := by
    intro κ μ _ _ _ _ e f h1 h2 h3 h4 h
    exact jtrans (mk κ e h1 h2).2.2.2 (mk μ f h3 h4).2.2.2 (jsymm (hmk κ e h1 h2))
      (jtrans h2 (mk μ f h3 h4).2.2.2 h (hmk μ f h3 h4))
  have kad : ∀ x x' y y' : B, (∃ (u : X → Matrix (Fin x.1 ⊕ Fin y.1) (Fin x'.1 ⊕ Fin y'.1) ℝ) (v : X → Matrix (Fin x'.1 ⊕ Fin y'.1) (Fin x.1 ⊕ Fin y.1) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (x.2.1 c) 0 0 (y.2.1 c))) ∧ ∀ c, v c * u c = (fromBlocks (x'.2.1 c) 0 0 (y'.2.1 c))) →
      R.r (ad x y) (ad x' y') := fun x x' y y' h =>
    key _ _ _ _ (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2) (jcont x'.2.2.1 y'.2.2.1)
      (jid x'.2.2.2 y'.2.2.2) h
  let z : B := mk (Fin 0) (fun _ => 1) continuous_const (fun _ => one_mul 1)
  let M := Quotient R
  let Ad : M → M → M := Quotient.map₂ ad fun x x' hx y y' hy =>
    kad _ _ _ _ (jsum hx hy)
  have hr : ∀ x : B, R.r x x := R.refl
  have jr : ∀ x : B, (∃ (u : X → Matrix (Fin x.1) (Fin x.1) ℝ) (v : X → Matrix (Fin x.1) (Fin x.1) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = x.2.1 c) ∧ ∀ c, v c * u c = x.2.1 c) := R.refl
  have a1 : ∀ x y w : M, Ad (Ad x y) w = Ad x (Ad y w) := by
    intro x y w
    induction x using Quotient.inductionOn with | _ x => ?_
    induction y using Quotient.inductionOn with | _ y => ?_
    induction w using Quotient.inductionOn with | _ w => ?_
    refine Quotient.sound (kad _ _ _ _ ?_)
    have i1 := jsum (jsymm (hmk _ _ (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2))) (jr w)
    have i2 := jsum (jr x) (hmk _ _ (jcont y.2.2.1 w.2.2.1) (jid y.2.2.2 w.2.2.2))
    refine jtrans (jid (ad x y).2.2.2 w.2.2.2) (jid x.2.2.2 (ad y w).2.2.2) i1 ?_
    refine jtrans (jid (jid x.2.2.2 y.2.2.2) w.2.2.2) (jid x.2.2.2 (ad y w).2.2.2) ?_ i2
    refine jperm (jcont (jcont x.2.2.1 y.2.2.1) w.2.2.1) (jid (jid x.2.2.2 y.2.2.2) w.2.2.2)
      (Equiv.sumAssoc _ _ _).symm fun c => ?_
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> rfl
  have a2 : ∀ x y : M, Ad x y = Ad y x := by
    intro x y
    induction x using Quotient.inductionOn with | _ x => ?_
    induction y using Quotient.inductionOn with | _ y => ?_
    refine Quotient.sound (kad _ _ _ _ ?_)
    refine jperm (jcont x.2.2.1 y.2.2.1) (jid x.2.2.2 y.2.2.2) (Equiv.sumComm _ _) fun c => ?_
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> rfl
  have a3 : ∀ x : M, Ad (Quotient.mk R z) x = x := by
    intro x
    induction x using Quotient.inductionOn with | _ x => ?_
    refine Quotient.sound ?_
    refine jtrans (ad z x).2.2.2 x.2.2.2 (jsymm (hmk _ _ (jcont z.2.2.1 x.2.2.1) (jid z.2.2.2 x.2.2.2))) ?_
    have hz : IsEmpty (Fin z.1) := by
      change IsEmpty (Fin (Fintype.card (Fin 0)))
      rw [Fintype.card_fin]; infer_instance
    refine jperm (jcont z.2.2.1 x.2.2.1) (jid z.2.2.2 x.2.2.2) (Equiv.emptySum _ _).symm fun c => ?_
    ext i j
    rfl
  let I : AddCommMonoid M :=
    { add := Ad
      add_assoc := a1
      zero := Quotient.mk R z
      zero_add := a3
      add_zero := fun x => (a2 _ _).trans (a3 x)
      add_comm := a2
      nsmul := @nsmulRec M ⟨Quotient.mk R z⟩ ⟨Ad⟩
      nsmul_zero := fun _ => rfl
      nsmul_succ := fun _ _ => rfl }
  let cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℝ) → M := fun κ _ _ e =>
    if h : Continuous e ∧ (∀ c, e c * e c = e c) then Quotient.mk R (mk κ e h.1 h.2) else Quotient.mk R z
  have hcl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (e : X → Matrix κ κ ℝ) (h1 : Continuous e)
      (h2 : (∀ c, e c * e c = e c)), cl κ e = Quotient.mk R (mk κ e h1 h2) := fun κ _ _ e h1 h2 => dif_pos ⟨h1, h2⟩
  refine ⟨M, I, cl, ?_, ?_⟩
  · intro κ μ _ _ _ _ e f h1 h2 h3 h4
    rw [hcl κ e h1 h2, hcl μ f h3 h4]
    refine ⟨fun h => ?_, fun h => Quotient.sound (key _ _ _ _ h1 h2 h3 h4 h)⟩
    have h := Quotient.exact h
    exact jtrans h2 h4 (hmk κ e h1 h2) (jtrans (mk κ e h1 h2).2.2.2 h4 h (jsymm (hmk μ f h3 h4)))
  · intro κ μ _ _ _ _ e f h1 h2 h3 h4
    rw [hcl _ _ (jcont h1 h3) (jid h2 h4), hcl κ e h1 h2, hcl μ f h3 h4]
    exact Quotient.sound (key _ _ _ _ (jcont h1 h3) (jid h2 h4)
      (jcont (mk κ e h1 h2).2.2.1 (mk μ f h3 h4).2.2.1) (jid (mk κ e h1 h2).2.2.2 (mk μ f h3 h4).2.2.2)
      (jsum (hmk κ e h1 h2) (hmk μ f h3 h4)))

end

section
section add
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

lemma sum8 (F : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) → ℝ) (h : ∀ a b c, F (b, c, a) = F (a, b, c)) :
    ∑ r, F r = ((∑ i : κ × κ × κ, F (.inl i.1, .inl i.2.1, .inl i.2.2)) +
      ∑ i : μ × μ × μ, F (.inr i.1, .inr i.2.1, .inr i.2.2)) +
      ((∑ i : κ × κ × μ, 3 * F (.inl i.1, .inl i.2.1, .inr i.2.2)) +
      ∑ i : κ × μ × μ, 3 * F (.inl i.1, .inr i.2.1, .inr i.2.2)) := by
  have e1 : ∑ i : κ × μ × κ, F (.inl i.1, .inr i.2.1, .inl i.2.2) =
      ∑ i : κ × κ × μ, F (.inl i.1, .inl i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.2, i.1, i.2.1), fun i => (i.2.1, i.2.2, i.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => h _ _ _
  have e2 : ∑ i : μ × κ × κ, F (.inr i.1, .inl i.2.1, .inl i.2.2) =
      ∑ i : κ × κ × μ, F (.inl i.1, .inl i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.1, i.2.2, i.1), fun i => (i.2.2, i.1, i.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => (h _ _ _).symm
  have e3 : ∑ i : μ × κ × μ, F (.inr i.1, .inl i.2.1, .inr i.2.2) =
      ∑ i : κ × μ × μ, F (.inl i.1, .inr i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.1, i.2.2, i.1), fun i => (i.2.2, i.1, i.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => (h _ _ _).symm
  have e4 : ∑ i : μ × μ × κ, F (.inr i.1, .inr i.2.1, .inl i.2.2) =
      ∑ i : κ × μ × μ, F (.inl i.1, .inr i.2.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.2, i.1, i.2.1), fun i => (i.2.1, i.2.2, i.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => h _ _ _
  simp only [← Finset.mul_sum]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib] at *
  linear_combination e1 + e2 + e3 + e4

/-- The eigenbundles of the third tensor power of a direct sum. -/
lemma cub_add (x : ℝ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℝ) (f : X → Matrix μ μ ℝ)
    (hc : Continuous e) (hc' : Continuous f)
    (hi : ∀ c, (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ)) c * (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ)) c = (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ)) c) :
    (∃ (u : X → Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) ℝ) (v : X → Matrix (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ))) ∧ ∀ c, v c * u c = (fromBlocks (fromBlocks ((fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) 0 0 ((fun c => (Matrix.of fun p q : μ × μ × μ => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + x * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + x ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)) c)) 0 0 (fromBlocks (e c ⊗ₖ (e c ⊗ₖ f c)) 0 0 (e c ⊗ₖ (f c ⊗ₖ f c))))) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r = 3 := ⟨√3, Real.mul_self_sqrt (by norm_num)⟩
  let j : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) :=
    Sum.elim (Sum.elim (fun i => (.inl i.1, .inl i.2.1, .inl i.2.2)) fun i => (.inr i.1, .inr i.2.1, .inr i.2.2))
      (Sum.elim (fun i => (.inl i.1, .inl i.2.1, .inr i.2.2)) fun i => (.inl i.1, .inr i.2.1, .inr i.2.2))
  let w : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → ℝ :=
    Sum.elim (fun _ => 1) fun _ => r
  have hg : Continuous (fun c => fromBlocks (e c) 0 0 (f c)) := hc.matrix_fromBlocks continuous_const continuous_const hc'
  let G : X → Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ := (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2) + x * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1)) + x ^ 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1))) / 3 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ))
  have hG : ∀ p q, Continuous fun c => G c p q := by
    intro p q
    have hh := fun i j => hg.matrix_elem i j
    exact (((((hh _ _).mul ((hh _ _).mul (hh _ _))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).div_const 3)
  refine ⟨fun c => Matrix.of fun p i => w i * G c p (j i), fun c => Matrix.of fun i p => w i * G c (j i) p,
    continuous_matrix fun p i => continuous_const.mul (hG _ _),
    continuous_matrix fun p i => continuous_const.mul (hG _ _), fun c => ?_, fun c => ?_⟩
  · refine Eq.trans ?_ (hi c)
    change _ = G c * G c
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_apply, sum8]
    · simp only [Fintype.sum_sum_type, of_apply, w, j, Sum.elim_inl, Sum.elim_inr]
      refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_) <;>
        refine Finset.sum_congr rfl fun i _ => ?_
      · ring
      · ring
      · rw [← hr]; ring
      · rw [← hr]; ring
    · intro a b d
      let g := fromBlocks (e c) 0 0 (f c)
      have k1 : G c p (b, d, a) = x ^ 2 * G c p (a, b, d) := by
        change (g p.1 b * (g p.2.1 d * g p.2.2 a) + x * (g p.1 d * (g p.2.1 a * g p.2.2 b)) + x ^ 2 * (g p.1 a * (g p.2.1 b * g p.2.2 d))) / 3 =
          x ^ 2 * ((g p.1 a * (g p.2.1 b * g p.2.2 d) + x * (g p.1 b * (g p.2.1 d * g p.2.2 a)) + x ^ 2 * (g p.1 d * (g p.2.1 a * g p.2.2 b))) / 3)
        linear_combination (-(g p.1 b * (g p.2.1 d * g p.2.2 a)) / 3 - x * (g p.1 d * (g p.2.1 a * g p.2.2 b)) / 3) * hx
      have k2 : G c (b, d, a) q = x * G c (a, b, d) q := by
        change (g b q.1 * (g d q.2.1 * g a q.2.2) + x * (g b q.2.1 * (g d q.2.2 * g a q.1)) + x ^ 2 * (g b q.2.2 * (g d q.1 * g a q.2.1))) / 3 =
          x * ((g a q.1 * (g b q.2.1 * g d q.2.2) + x * (g a q.2.1 * (g b q.2.2 * g d q.1)) + x ^ 2 * (g a q.2.2 * (g b q.1 * g d q.2.1))) / 3)
        linear_combination (-(g b q.1 * (g d q.2.1 * g a q.2.2)) / 3) * hx
      rw [k1, k2]
      linear_combination (G c p (a, b, d) * G c (a, b, d) q) * hx
  · have h1 : ∀ i i', ∑ p, w i * G c (j i) p * (w i' * G c p (j i')) = w i * w i' * G c (j i) (j i') := by
      intro i i'
      have h2 : ∑ p, G c (j i) p * G c p (j i') = G c (j i) (j i') := by
        have := congrFun (congrFun (hi c) (j i)) (j i')
        rw [Matrix.mul_apply] at this
        exact this
      rw [← h2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by ring
    ext i i'
    rw [Matrix.mul_apply]
    refine (h1 i i').trans ?_
    rcases i with (i | i) | (i | i) <;> rcases i' with (i' | i') | (i' | i') <;>
      simp [G, w, j, kroneckerMap_apply]
    · linear_combination (e c i.1 i'.1 * (e c i.2.1 i'.2.1 * f c i.2.2 i'.2.2) / 3) * hr
    · linear_combination (e c i.1 i'.1 * (f c i.2.1 i'.2.1 * f c i.2.2 i'.2.2) / 3) * hr
end add

end

section
section addb
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

lemma sum8b (F : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) → ℝ) :
    ∑ r, F r = ((∑ i : κ × κ × κ, F (.inl i.1, .inl i.2.1, .inl i.2.2)) +
      ∑ i : μ × μ × μ, F (.inr i.1, .inr i.2.1, .inr i.2.2)) +
      ((∑ i : κ × κ × μ, (F (.inl i.1, .inl i.2.1, .inr i.2.2) + F (.inl i.1, .inr i.2.2, .inl i.2.1) +
        F (.inr i.2.2, .inl i.1, .inl i.2.1))) +
      ∑ i : κ × μ × μ, (F (.inl i.1, .inr i.2.1, .inr i.2.2) + F (.inr i.2.1, .inl i.1, .inr i.2.2) +
        F (.inr i.2.1, .inr i.2.2, .inl i.1))) := by
  have e1 : ∑ i : κ × μ × κ, F (.inl i.1, .inr i.2.1, .inl i.2.2) =
      ∑ i : κ × κ × μ, F (.inl i.1, .inr i.2.2, .inl i.2.1) :=
    Fintype.sum_equiv ⟨fun i => (i.1, i.2.2, i.2.1), fun i => (i.1, i.2.2, i.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => rfl
  have e2 : ∑ i : μ × κ × κ, F (.inr i.1, .inl i.2.1, .inl i.2.2) =
      ∑ i : κ × κ × μ, F (.inr i.2.2, .inl i.1, .inl i.2.1) :=
    Fintype.sum_equiv ⟨fun i => (i.2.1, i.2.2, i.1), fun i => (i.2.2, i.1, i.2.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => rfl
  have e3 : ∑ i : μ × κ × μ, F (.inr i.1, .inl i.2.1, .inr i.2.2) =
      ∑ i : κ × μ × μ, F (.inr i.2.1, .inl i.1, .inr i.2.2) :=
    Fintype.sum_equiv ⟨fun i => (i.2.1, i.1, i.2.2), fun i => (i.2.1, i.1, i.2.2), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => rfl
  have e4 : ∑ i : μ × μ × κ, F (.inr i.1, .inr i.2.1, .inl i.2.2) =
      ∑ i : κ × μ × μ, F (.inr i.2.1, .inr i.2.2, .inl i.1) :=
    Fintype.sum_equiv ⟨fun i => (i.2.2, i.1, i.2.1), fun i => (i.2.1, i.2.2, i.1), fun _ => rfl, fun _ => rfl⟩
      _ _ fun i => rfl
  simp only [Finset.sum_add_distrib]
  rw [← e1, ← e2, ← e3, ← e4]
  simp only [Fintype.sum_prod_type, Fintype.sum_sum_type, Finset.sum_add_distrib]
  ring

lemma sum_inv {α : Type} [Fintype α] (σ : α ≃ α) (A B : α → ℝ) (h : ∀ i, A i + A (σ i) = B i + B (σ i)) :
    ∑ i, A i = ∑ i, B i := by
  have h1 := Equiv.sum_comp σ A
  have h2 := Equiv.sum_comp σ B
  have h3 := Finset.sum_congr (rfl : (Finset.univ : Finset α) = Finset.univ) fun i _ => h i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2] at h3
  linarith

/-- The two dimensional isotypic part of the third tensor power of a direct sum. -/
lemma cub_addb (e : X → Matrix κ κ ℝ) (f : X → Matrix μ μ ℝ)
    (hc : Continuous e) (hc' : Continuous f)
    (hi : ∀ c, (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => (2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) + 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1)) / 6 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ)) c * (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => (2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) + 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1)) / 6 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ)) c = (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => (2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) + 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1)) / 6 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ)) c) :
    (∃ (u : X → Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) ℝ) (v : X → Matrix (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => (2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) + 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1)) / 6 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ))) ∧ ∀ c, v c * u c = (fromBlocks (fromBlocks ((fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) 0 0 ((fun c => (Matrix.of fun p q : μ × μ × μ => (2 * (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2)) + 2 * (f c p.1 q.2.1 * (f c p.2.1 q.1 * f c p.2.2 q.2.2)) - f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1) - f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1) - f c p.1 q.2.2 * (f c p.2.1 q.2.1 * f c p.2.2 q.1) - f c p.1 q.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.2.1)) / 6 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)) c)) 0 0 (fromBlocks (e c ⊗ₖ (e c ⊗ₖ f c)) 0 0 (e c ⊗ₖ (f c ⊗ₖ f c))))) := by
  let j : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) :=
    Sum.elim (Sum.elim (fun i => (.inl i.1, .inl i.2.1, .inl i.2.2)) fun i => (.inr i.1, .inr i.2.1, .inr i.2.2))
      (Sum.elim (fun i => (.inl i.1, .inr i.2.2, .inl i.2.1)) fun i => (.inr i.2.1, .inl i.1, .inr i.2.2))
  let j' : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) :=
    Sum.elim (Sum.elim (fun i => (.inl i.1, .inl i.2.1, .inl i.2.2)) fun i => (.inr i.1, .inr i.2.1, .inr i.2.2))
      (Sum.elim (fun i => (.inl i.2.1, .inr i.2.2, .inl i.1)) fun i => (.inr i.2.2, .inl i.1, .inr i.2.1))
  let w : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → ℝ :=
    Sum.elim (fun _ => 1) fun _ => 4
  let w' : (((κ × κ × κ) ⊕ (μ × μ × μ)) ⊕ ((κ × κ × μ) ⊕ (κ × μ × μ))) → ℝ :=
    Sum.elim (fun _ => 0) fun _ => 2
  have hg : Continuous (fun c => fromBlocks (e c) 0 0 (f c)) := hc.matrix_fromBlocks continuous_const continuous_const hc'
  let G : X → Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ := (fun c => (Matrix.of fun p q : (κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ) => (2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) + 2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.2)) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.2.2 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.1 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.1) - (fun c => fromBlocks (e c) 0 0 (f c)) c p.1 q.1 * ((fun c => fromBlocks (e c) 0 0 (f c)) c p.2.1 q.2.2 * (fun c => fromBlocks (e c) 0 0 (f c)) c p.2.2 q.2.1)) / 6 : Matrix ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ((κ ⊕ μ) × (κ ⊕ μ) × (κ ⊕ μ)) ℝ))
  have hG : ∀ p q, Continuous fun c => G c p q := by
    intro p q
    have hh := fun i j => hg.matrix_elem i j
    exact (((((((continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _)))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).sub
      ((hh _ _).mul ((hh _ _).mul (hh _ _)))).sub ((hh _ _).mul ((hh _ _).mul (hh _ _)))).sub
      ((hh _ _).mul ((hh _ _).mul (hh _ _)))).sub ((hh _ _).mul ((hh _ _).mul (hh _ _)))).div_const 6)
  refine ⟨fun c => Matrix.of fun p i => w i * G c p (j i) + w' i * G c p (j' i), fun c => Matrix.of fun i p => G c (j i) p,
    continuous_matrix fun p i => (continuous_const.mul (hG _ _)).add (continuous_const.mul (hG _ _)),
    continuous_matrix fun p i => hG _ _, fun c => ?_, fun c => ?_⟩
  · refine Eq.trans ?_ (hi c)
    change _ = G c * G c
    have r1 : ∀ p a b d, G c p (b, a, d) = G c p (a, b, d) := by
      intro p a b d
      change (_ : ℝ) / 6 = _ / 6
      ring
    have r2 : ∀ p a b d, G c p (a, b, d) + G c p (b, d, a) + G c p (d, a, b) = 0 := by
      intro p a b d
      change (_ : ℝ) / 6 + _ / 6 + _ / 6 = 0
      ring
    have l1 : ∀ p a b d, G c (b, a, d) p = G c (a, b, d) p := by
      intro p a b d
      change (_ : ℝ) / 6 = _ / 6
      ring
    have l2 : ∀ p a b d, G c (a, b, d) p + G c (b, d, a) p + G c (d, a, b) p = 0 := by
      intro p a b d
      change (_ : ℝ) / 6 + _ / 6 + _ / 6 = 0
      ring
    ext p q
    rw [Matrix.mul_apply, Matrix.mul_apply, sum8b]
    let H := G c
    simp only [Fintype.sum_sum_type, of_apply, w, w', j, j', Sum.elim_inl, Sum.elim_inr]
    refine congrArg₂ _ (congrArg₂ _ ?_ ?_) (congrArg₂ _ ?_ ?_)
    · exact Finset.sum_congr rfl fun i _ => by ring
    · exact Finset.sum_congr rfl fun i _ => by ring
    · refine sum_inv ⟨fun i => (i.2.1, i.1, i.2.2), fun i => (i.2.1, i.1, i.2.2), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
      rintro ⟨a, b, m⟩
      change (4 * H p (.inl a, .inr m, .inl b) + 2 * H p (.inl b, .inr m, .inl a)) * H (.inl a, .inr m, .inl b) q +
        (4 * H p (.inl b, .inr m, .inl a) + 2 * H p (.inl a, .inr m, .inl b)) * H (.inl b, .inr m, .inl a) q =
        (H p (.inl a, .inl b, .inr m) * H (.inl a, .inl b, .inr m) q + H p (.inl a, .inr m, .inl b) * H (.inl a, .inr m, .inl b) q +
          H p (.inr m, .inl a, .inl b) * H (.inr m, .inl a, .inl b) q) +
        (H p (.inl b, .inl a, .inr m) * H (.inl b, .inl a, .inr m) q + H p (.inl b, .inr m, .inl a) * H (.inl b, .inr m, .inl a) q +
          H p (.inr m, .inl b, .inl a) * H (.inr m, .inl b, .inl a) q)
      have s1 : H p (.inl a, .inl b, .inr m) = - H p (.inl b, .inr m, .inl a) - H p (.inl a, .inr m, .inl b) := by
        linear_combination r2 p (.inl a) (.inl b) (.inr m) - r1 p (.inl a) (.inr m) (.inl b)
      have s2 : H (.inl a, .inl b, .inr m) q = - H (.inl b, .inr m, .inl a) q - H (.inl a, .inr m, .inl b) q := by
        linear_combination l2 q (.inl a) (.inl b) (.inr m) - l1 q (.inl a) (.inr m) (.inl b)
      change ∀ p a b d, H p (b, a, d) = H p (a, b, d) at r1
      change ∀ p a b d, H (b, a, d) p = H (a, b, d) p at l1
      rw [r1 p (.inl a) (.inl b), l1 q (.inl a) (.inl b), r1 p (.inl a) (.inr m), l1 q (.inl a) (.inr m),
        r1 p (.inl b) (.inr m), l1 q (.inl b) (.inr m), s1, s2]
      ring
    · refine sum_inv ⟨fun i => (i.1, i.2.2, i.2.1), fun i => (i.1, i.2.2, i.2.1), fun _ => rfl, fun _ => rfl⟩ _ _ ?_
      rintro ⟨m, a, b⟩
      change (4 * H p (.inr a, .inl m, .inr b) + 2 * H p (.inr b, .inl m, .inr a)) * H (.inr a, .inl m, .inr b) q +
        (4 * H p (.inr b, .inl m, .inr a) + 2 * H p (.inr a, .inl m, .inr b)) * H (.inr b, .inl m, .inr a) q =
        (H p (.inl m, .inr a, .inr b) * H (.inl m, .inr a, .inr b) q + H p (.inr a, .inl m, .inr b) * H (.inr a, .inl m, .inr b) q +
          H p (.inr a, .inr b, .inl m) * H (.inr a, .inr b, .inl m) q) +
        (H p (.inl m, .inr b, .inr a) * H (.inl m, .inr b, .inr a) q + H p (.inr b, .inl m, .inr a) * H (.inr b, .inl m, .inr a) q +
          H p (.inr b, .inr a, .inl m) * H (.inr b, .inr a, .inl m) q)
      have s1 : H p (.inr a, .inr b, .inl m) = - H p (.inr b, .inl m, .inr a) - H p (.inr a, .inl m, .inr b) := by
        linear_combination r2 p (.inr a) (.inr b) (.inl m) - r1 p (.inr a) (.inl m) (.inr b)
      have s2 : H (.inr a, .inr b, .inl m) q = - H (.inr b, .inl m, .inr a) q - H (.inr a, .inl m, .inr b) q := by
        linear_combination l2 q (.inr a) (.inr b) (.inl m) - l1 q (.inr a) (.inl m) (.inr b)
      change ∀ p a b d, H p (b, a, d) = H p (a, b, d) at r1
      change ∀ p a b d, H (b, a, d) p = H (a, b, d) p at l1
      rw [r1 p (.inr a) (.inr b), l1 q (.inr a) (.inr b), r1 p (.inr a) (.inl m), l1 q (.inr a) (.inl m),
        r1 p (.inr b) (.inl m), l1 q (.inr b) (.inl m), s1, s2]
      ring
  · have h1 : ∀ i i', ∑ p, G c (j i) p * (w i' * G c p (j i') + w' i' * G c p (j' i')) =
        w i' * G c (j i) (j i') + w' i' * G c (j i) (j' i') := by
      intro i i'
      have h2 : ∀ q, ∑ p, G c (j i) p * G c p q = G c (j i) q := by
        intro q
        have := congrFun (congrFun (hi c) (j i)) q
        rw [Matrix.mul_apply] at this
        exact this
      rw [← h2 (j i'), ← h2 (j' i'), Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    ext i i'
    rw [Matrix.mul_apply]
    refine (h1 i i').trans ?_
    rcases i with (i | i) | (i | i) <;> rcases i' with (i' | i') | (i' | i') <;>
      simp [G, w, w', j, j', kroneckerMap_apply]
    all_goals ring
end addb

end

section
section cu
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ]

lemma cu_eq (x : ℝ) (e : X → Matrix κ κ ℝ) (c : X) : (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c = ((e c) ⊗ₖ ((e c) ⊗ₖ (e c))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) := by
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    ← Matrix.mul_assoc, mul_rot, mul_rot, Matrix.mul_one]
  ext p q
  change (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) +
      x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) +
      x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 =
    (1 / 3 : ℝ) * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) +
      x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) +
      x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1)))
  ring

lemma cu_id (x : ℝ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℝ) (he : (∀ c, e c * e c = e c)) : (∀ c, (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c * (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c = (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) := by
  intro c
  rw [cu_eq]
  exact cub_idem x hx (e c) (he c)

lemma cu_cont (x : ℝ) (e : X → Matrix κ κ ℝ) (he : Continuous e) : Continuous (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) := by
  have hh := fun i j => he.matrix_elem i j
  exact continuous_matrix fun p q => (((((hh _ _).mul ((hh _ _).mul (hh _ _))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).add
      (continuous_const.mul ((hh _ _).mul ((hh _ _).mul (hh _ _))))).div_const 3)

lemma cu_key (x : ℝ) (hx : x ^ 3 = 1) (u : Matrix κ μ ℝ) (v : Matrix μ κ ℝ) :
    (u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))) * ((v ⊗ₖ (v ⊗ₖ v)) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) := by
  have a1 := eig_cube x v
  have a2 := eig_idem (κ := κ) x hx
  have a3 := cube_mul u v
  rw [← a3]
  generalize ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))) = P at *
  generalize ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))) = P' at *
  generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
  generalize (v ⊗ₖ (v ⊗ₖ v)) = C' at *
  calc _ = C * (P' * C') * P := by simp only [Matrix.mul_assoc]
    _ = C * C' * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [a2]

lemma cu_iso (x : ℝ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℝ) (f : X → Matrix μ μ ℝ)
    (h : (∃ (u : X → Matrix κ μ ℝ) (v : X → Matrix μ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) : (∃ (u : X → Matrix (κ × κ × κ) (μ × μ × μ) ℝ) (v : X → Matrix (μ × μ × μ) (κ × κ × κ) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) ∧ ∀ c, v c * u c = ((Matrix.of fun p q : μ × μ × μ => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + x * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + x ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  refine ⟨fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))), fun a => ((v a) ⊗ₖ ((v a) ⊗ₖ (v a))) * ((1 / 3 : ℝ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))),
    (cube_cont hu).matrix_mul continuous_const, (cube_cont hv).matrix_mul continuous_const,
    fun a => ?_, fun a => ?_⟩
  · refine Eq.trans ?_ (cu_eq x e a).symm
    rw [← h1 a]; exact cu_key x hx _ _
  · refine Eq.trans ?_ (cu_eq x f a).symm
    rw [← h2 a]; exact cu_key x hx _ _

/-- The rank of an eigenbundle. -/
lemma cu_tr (x : ℝ) (hx : x ^ 3 = 1) (e : X → Matrix κ κ ℝ) (c : X) (he : e c * e c = e c) :
    trace ((fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + x * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + x ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) = (1 / 3) * (trace (e c) ^ 3 + (x + x ^ 2) * trace (e c)) := by
  obtain ⟨n, u, v, uv, vu⟩ := factor (e c) he
  have t0 : trace (e c) = n := by rw [← uv, trace_mul_comm, vu, trace_one, Fintype.card_fin]
  have h1 := cu_key x hx u v
  have h2 := cu_key x hx v u
  rw [uv] at h1
  rw [cu_eq, ← h1, trace_mul_comm, h2, vu, t0]
  have h := tr_eig (κ := Fin n) (fun _ => 1) (by simp) x
  rw [diagonal_one] at h
  rw [h]
  simp

lemma cb_eq (e : X → Matrix κ κ ℝ) (c : X) : (fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c = ((e c) ⊗ₖ ((e c) ⊗ₖ (e c))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) := (cub_ent_w (e c)).symm

lemma cb_id (e : X → Matrix κ κ ℝ) (he : (∀ c, e c * e c = e c)) : (∀ c, (fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c * (fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c = (fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) := by
  intro c
  rw [cb_eq]
  exact cub_idem_w (e c) (he c)

lemma cb_cont (e : X → Matrix κ κ ℝ) (he : Continuous e) : Continuous (fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) := by
  have h : (fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) = fun c => ((e c) ⊗ₖ ((e c) ⊗ₖ (e c))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) := funext fun c => cb_eq e c
  rw [h]
  exact (cube_cont he).matrix_mul continuous_const

lemma cb_key (u : Matrix κ μ ℝ) (v : Matrix μ κ ℝ) :
    (u ⊗ₖ (u ⊗ₖ u)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))))) * ((v ⊗ₖ (v ⊗ₖ v)) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))))))) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) := by
  have a1 := ew_cube v
  have a2 := ew_idem (κ := κ)
  have a3 := cube_mul u v
  rw [← a3]
  generalize (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))) = P at *
  generalize (((1 / 2 : ℝ) • (1 + ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))))) = P' at *
  generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
  generalize (v ⊗ₖ (v ⊗ₖ v)) = C' at *
  calc _ = C * (P' * C') * P := by simp only [Matrix.mul_assoc]
    _ = C * C' * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [a2]

lemma cb_iso (e : X → Matrix κ κ ℝ) (f : X → Matrix μ μ ℝ)
    (h : (∃ (u : X → Matrix κ μ ℝ) (v : X → Matrix μ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) : (∃ (u : X → Matrix (κ × κ × κ) (μ × μ × μ) ℝ) (v : X → Matrix (μ × μ × μ) (κ × κ × κ) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) ∧ ∀ c, v c * u c = ((Matrix.of fun p q : μ × μ × μ => (2 * (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2)) + 2 * (f c p.1 q.2.1 * (f c p.2.1 q.1 * f c p.2.2 q.2.2)) - f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1) - f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1) - f c p.1 q.2.2 * (f c p.2.1 q.2.1 * f c p.2.2 q.1) - f c p.1 q.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.2.1)) / 6 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  refine ⟨fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.1, x.2.2)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)))))), fun a => ((v a) ⊗ₖ ((v a) ⊗ₖ (v a))) * (((1 / 2 : ℝ) • (1 + ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))) * (1 - ((1 / 3 : ℝ) • (1 + (1 : ℝ) • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) + (1 : ℝ) ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)))))),
    (cube_cont hu).matrix_mul continuous_const, (cube_cont hv).matrix_mul continuous_const,
    fun a => ?_, fun a => ?_⟩
  · refine Eq.trans ?_ (cb_eq e a).symm
    rw [← h1 a]; exact cb_key _ _
  · refine Eq.trans ?_ (cb_eq f a).symm
    rw [← h2 a]; exact cb_key _ _

lemma cb_tr (e : X → Matrix κ κ ℝ) (c : X) (he : e c * e c = e c) :
    trace ((fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) = (1 / 3) * (trace (e c) ^ 3 - trace (e c)) := by
  obtain ⟨n, u, v, uv, vu⟩ := factor (e c) he
  have t0 : trace (e c) = n := by rw [← uv, trace_mul_comm, vu, trace_one, Fintype.card_fin]
  have h1 := cb_key u v
  have h2 := cb_key v u
  rw [uv] at h1
  rw [cb_eq, ← h1, trace_mul_comm, h2, vu, t0]
  have h := tr_ew (κ := Fin n) (fun _ => 1) (by simp)
  rw [diagonal_one] at h
  rw [h]
  simp

/-- A constant bundle is trivial. -/
lemma const_triv (e : Matrix κ κ ℝ) (he : e * e = e) :
    ∃ n : ℕ, (∃ (u : X → Matrix κ (Fin n) ℝ) (v : X → Matrix (Fin n) κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (e)) ∧ ∀ c, v c * u c = (1)) := by
  obtain ⟨n, u, v, uv, vu⟩ := factor e he
  exact ⟨n, fun _ => u, fun _ => v, continuous_const, continuous_const, fun _ => uv, fun _ => vu⟩

lemma kten (n : ℕ) (e : X → Matrix κ κ ℝ) (f : X → Matrix μ μ ℝ) (h : (∃ (u : X → Matrix κ μ ℝ) (v : X → Matrix μ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) :
    (∃ (u : X → Matrix (κ × Fin n) (μ × Fin n) ℝ) (v : X → Matrix (μ × Fin n) (κ × Fin n) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((e c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))) ∧ ∀ c, v c * u c = ((f c ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))) := by
  obtain ⟨u, v, hu, hv, h1, h2⟩ := h
  refine ⟨fun a => u a ⊗ₖ 1, fun a => v a ⊗ₖ 1,
    continuous_matrix fun i j => (hu.matrix_elem _ _).mul continuous_const,
    continuous_matrix fun i j => (hv.matrix_elem _ _).mul continuous_const, fun a => ?_, fun a => ?_⟩
  · beta_reduce
    rw [← mul_kronecker_mul, h1, Matrix.one_mul]
  · beta_reduce
    rw [← mul_kronecker_mul, h2, Matrix.one_mul]
end cu

end

section
/-- Real Bott generation: every real vector bundle on S^(2N), 4 | N, has a stable complement that is the
positive eigenbundle of a linear Clifford map. -/
def H1 : Prop :=
  ∀ N : ℕ, 1 ≤ N → 4 ∣ N → ∀ (κ : Type) [Fintype κ] [DecidableEq κ],
    let S := {a : Fin (2 * N + 1) → ℝ // dotProduct a a = 1}
    ∀ e : S → Matrix κ κ ℝ, Continuous e → (∀ a, e a * e a = e a) →
      ∃ (n t p : ℕ) (c : (Fin (2 * N + 1) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
        (∀ a, c a * c a = (dotProduct a a) • 1) ∧
        ∃ (u : S → Matrix (κ ⊕ (Fin n ⊕ Fin t)) (Fin p) ℝ) (v : S → Matrix (Fin p) (κ ⊕ (Fin n ⊕ Fin t)) ℝ),
          Continuous u ∧ Continuous v ∧
          (∀ a, u a * v a = fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℝ) • (1 + c a.val)) 0 0 1)) ∧
          ∀ a, v a * u a = 1

/-- Real Adams operation psi^3 on Clifford bundles: psi^3 b - s = 3^N (b - s) for the positive eigenbundle
b of a real linear Clifford map on R^(2N+1), 4 | N, written as a stable isomorphism (u, v). -/
def H2 : Prop :=
  ∀ N : ℕ, 1 ≤ N → 4 ∣ N → ∀ (n : ℕ) (c : (Fin (2 * N + 1) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ),
    (∀ a, c a * c a = (dotProduct a a) • 1) →
    let S := {a : Fin (2 * N + 1) → ℝ // dotProduct a a = 1}
    let e : S → Matrix (Fin n) (Fin n) ℝ := fun a => (1 / 2 : ℝ) • (1 + c a.val)
      ∃ (s m : ℕ), (∀ a, trace (e a) = s) ∧
        let A : S → Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ := fun a p q =>
          (e a p.1 q.1 * (e a p.2.1 q.2.1 * e a p.2.2 q.2.2) +
            e a p.1 q.2.1 * (e a p.2.1 q.2.2 * e a p.2.2 q.1) +
            e a p.1 q.2.2 * (e a p.2.1 q.1 * e a p.2.2 q.2.1)) / 3
        let B : S → Matrix (Fin n × Fin n × Fin n) (Fin n × Fin n × Fin n) ℝ := fun a p q =>
          (2 * (e a p.1 q.1 * (e a p.2.1 q.2.1 * e a p.2.2 q.2.2)) +
            2 * (e a p.1 q.2.1 * (e a p.2.1 q.1 * e a p.2.2 q.2.2)) -
            e a p.1 q.2.1 * (e a p.2.1 q.2.2 * e a p.2.2 q.1) -
            e a p.1 q.2.2 * (e a p.2.1 q.1 * e a p.2.2 q.2.1) -
            e a p.1 q.2.2 * (e a p.2.1 q.2.1 * e a p.2.2 q.1) -
            e a p.1 q.1 * (e a p.2.1 q.2.2 * e a p.2.2 q.2.1)) / 6
        ∃ (u : S → Matrix ((Fin n × Fin n × Fin n) ⊕ Fin (3 ^ N * s + m))
              ((Fin n × Fin n × Fin n) ⊕ ((Fin n × Fin (3 ^ N)) ⊕ Fin (s + m))) ℝ)
          (v : S → Matrix ((Fin n × Fin n × Fin n) ⊕ ((Fin n × Fin (3 ^ N)) ⊕ Fin (s + m)))
              ((Fin n × Fin n × Fin n) ⊕ Fin (3 ^ N * s + m)) ℝ),
          Continuous u ∧ Continuous v ∧ (∀ a, u a * v a = fromBlocks (A a) 0 0 1) ∧
          ∀ a, v a * u a = fromBlocks (B a) 0 0 (fromBlocks (e a ⊗ₖ 1) 0 0 1)

set_option synthInstance.maxSize 2000 in
set_option synthInstance.maxHeartbeats 200000 in
lemma glue (X : Type) [TopologicalSpace X] (x0 : X) {κ μ : Type} [Fintype κ] [DecidableEq κ]
    [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℝ) (b : X → Matrix μ μ ℝ) (ec : Continuous e)
    (ei : (∀ c, e c * e c = e c)) (bc : Continuous b) (bi : (∀ c, b c * b c = b c)) (t p q s' m : ℕ) (hb : ∀ a, trace (b a) = s')
    (h : (∃ (u : X → Matrix (κ ⊕ (μ ⊕ Fin t)) (Fin p) ℝ) (v : X → Matrix (Fin p) (κ ⊕ (μ ⊕ Fin t)) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (e c) 0 0 (fromBlocks (b c) 0 0 1))) ∧ ∀ c, v c * u c = (1)))
    (k : (∃ (u : X → Matrix ((μ × μ × μ) ⊕ Fin (q * s' + m)) ((μ × μ × μ) ⊕ ((μ × Fin q) ⊕ Fin (s' + m))) ℝ) (v : X → Matrix ((μ × μ × μ) ⊕ ((μ × Fin q) ⊕ Fin (s' + m))) ((μ × μ × μ) ⊕ Fin (q * s' + m)) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks ((fun c => (Matrix.of fun p q : μ × μ × μ => (b c p.1 q.1 * (b c p.2.1 q.2.1 * b c p.2.2 q.2.2) + (1 : ℝ) * (b c p.1 q.2.1 * (b c p.2.1 q.2.2 * b c p.2.2 q.1)) + (1 : ℝ) ^ 2 * (b c p.1 q.2.2 * (b c p.2.1 q.1 * b c p.2.2 q.2.1))) / 3 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)) c) 0 0 1)) ∧ ∀ c, v c * u c = (fromBlocks ((fun c => (Matrix.of fun p q : μ × μ × μ => (2 * (b c p.1 q.1 * (b c p.2.1 q.2.1 * b c p.2.2 q.2.2)) + 2 * (b c p.1 q.2.1 * (b c p.2.1 q.1 * b c p.2.2 q.2.2)) - b c p.1 q.2.1 * (b c p.2.1 q.2.2 * b c p.2.2 q.1) - b c p.1 q.2.2 * (b c p.2.1 q.1 * b c p.2.2 q.2.1) - b c p.1 q.2.2 * (b c p.2.1 q.2.1 * b c p.2.2 q.1) - b c p.1 q.1 * (b c p.2.1 q.2.2 * b c p.2.2 q.2.1)) / 6 : Matrix (μ × μ × μ) (μ × μ × μ) ℝ)) c) 0 0 (fromBlocks (b c ⊗ₖ 1) 0 0 1)))) :
    ∃ (s m : ℕ), (∀ a, trace (e a) = s) ∧
      (∃ (u : X → Matrix ((κ × κ × κ) ⊕ Fin (q * s + m)) ((κ × κ × κ) ⊕ ((κ × Fin q) ⊕ Fin (s + m))) ℝ) (v : X → Matrix ((κ × κ × κ) ⊕ ((κ × Fin q) ⊕ Fin (s + m))) ((κ × κ × κ) ⊕ Fin (q * s + m)) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks ((fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + (1 : ℝ) * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + (1 : ℝ) ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) 0 0 1)) ∧ ∀ c, v c * u c = (fromBlocks ((fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ)) c) 0 0 (fromBlocks (e c ⊗ₖ 1) 0 0 1))) := by
  have o1 : (1 : ℝ) ^ 3 = 1 := one_pow 3
  have oi : ∀ (α : Type) [Fintype α] [DecidableEq α], ∀ _ : X, (1 : Matrix α α ℝ) * 1 = 1 :=
    fun α _ _ _ => one_mul 1
  have oc : ∀ (α : Type) [Fintype α] [DecidableEq α], Continuous fun _ : X => (1 : Matrix α α ℝ) :=
    fun α _ _ => continuous_const
  have ki : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : X → Matrix α α ℝ), (∀ c, f c * f c = f c) →
      ∀ c, (f c ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)) * (f c ⊗ₖ 1) = f c ⊗ₖ 1 := fun f hf c => kr_idem (hf c) (one_mul 1)
  have kc : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : X → Matrix α α ℝ), Continuous f →
      Continuous fun c => f c ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ) := fun f hf =>
    continuous_matrix fun i j => (hf.matrix_elem _ _).mul continuous_const
  obtain ⟨M, I, cl, c1, c2⟩ := mon X
  let T : ℕ → M := fun n => cl (Fin n) fun _ => 1
  have hT : ∀ (α : Type) [Fintype α] [DecidableEq α] (n : ℕ), Fintype.card α = n →
      cl α (fun _ => 1) = T n := by
    intro α _ _ n hn
    subst hn
    exact (c1 _ _ _ _ (oc _) (oi _) (oc _) (oi _)).2 (jperm (oc _) (oi _) (Fintype.equivFin α).symm
      fun _ => (submatrix_one_equiv _).symm)
  have hTa : ∀ a b, T (a + b) = T a + T b := by
    intro a b
    rw [← hT (Fin a ⊕ Fin b) (a + b) (by simp), ← c2 _ _ _ _ (oc _) (oi _) (oc _) (oi _)]
    exact congrArg _ (funext fun _ => fromBlocks_one.symm)
  -- the three operations
  let E : ∀ (x : Bool) {α : Type} [Fintype α] [DecidableEq α], (X → Matrix α α ℝ) → M :=
    fun x α _ _ f => match x with
      | true => cl (α × α × α) (fun c => (Matrix.of fun p q : α × α × α => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + (1 : ℝ) * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + (1 : ℝ) ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (α × α × α) (α × α × α) ℝ))
      | false => cl (α × α × α) (fun c => (Matrix.of fun p q : α × α × α => (2 * (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2)) + 2 * (f c p.1 q.2.1 * (f c p.2.1 q.1 * f c p.2.2 q.2.2)) - f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1) - f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1) - f c p.1 q.2.2 * (f c p.2.1 q.2.1 * f c p.2.2 q.1) - f c p.1 q.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.2.1)) / 6 : Matrix (α × α × α) (α × α × α) ℝ))
  have hEi : ∀ (x : Bool), ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : X → Matrix α α ℝ) (g : X → Matrix β β ℝ), Continuous f → (∀ c, f c * f c = f c) → Continuous g → (∀ c, g c * g c = g c) →
      (∃ (u : X → Matrix α β ℝ) (v : X → Matrix β α ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ ∀ c, v c * u c = g c) → E x f = E x g := by
    intro x α β _ _ _ _ f g h1 h2 h3 h4 h
    cases x
    · exact (c1 _ _ _ _ (cb_cont f h1) (cb_id f h2) (cb_cont g h3) (cb_id g h4)).2 (cb_iso f g h)
    · exact (c1 _ _ _ _ (cu_cont 1 f h1) (cu_id 1 o1 f h2) (cu_cont 1 g h3) (cu_id 1 o1 g h4)).2 (cu_iso 1 o1 f g h)
  have hE1 : ∀ (x : Bool), ∀ n : ℕ, ∃ n' : ℕ, E x (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) = T n' := by
    intro x n
    cases x
    · have i1 := cb_id (fun _ : X => (1 : Matrix (Fin n) (Fin n) ℝ)) (oi _)
      obtain ⟨n', h'⟩ := const_triv (X := X) (κ := Fin n × Fin n × Fin n) _ (i1 x0)
      exact ⟨n', (c1 _ _ _ _ (cb_cont _ (oc _)) i1 (oc _) (oi _)).2 h'⟩
    · have i1 := cu_id 1 o1 (fun _ : X => (1 : Matrix (Fin n) (Fin n) ℝ)) (oi _)
      obtain ⟨n', h'⟩ := const_triv (X := X) (κ := Fin n × Fin n × Fin n) _ (i1 x0)
      exact ⟨n', (c1 _ _ _ _ (cu_cont 1 _ (oc _)) i1 (oc _) (oi _)).2 h'⟩
  have hE2 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : X → Matrix α α ℝ) (g : X → Matrix β β ℝ), Continuous f → (∀ c, f c * f c = f c) → Continuous g → (∀ c, g c * g c = g c) →
      ∃ C : M, ∀ x : Bool, E x (fun c => fromBlocks (f c) 0 0 (g c)) = E x f + E x g + C := by
    intro α β _ _ _ _ f g h1 h2 h3 h4
    have j1 : ∀ c, (f c ⊗ₖ (f c ⊗ₖ g c)) * (f c ⊗ₖ (f c ⊗ₖ g c)) = f c ⊗ₖ (f c ⊗ₖ g c) :=
      fun c => kr_idem (h2 c) (kr_idem (h2 c) (h4 c))
    have j2 : ∀ c, (f c ⊗ₖ (g c ⊗ₖ g c)) * (f c ⊗ₖ (g c ⊗ₖ g c)) = f c ⊗ₖ (g c ⊗ₖ g c) :=
      fun c => kr_idem (h2 c) (kr_idem (h4 c) (h4 c))
    have q1 : Continuous fun c => f c ⊗ₖ (f c ⊗ₖ g c) := continuous_matrix fun i j =>
      (h1.matrix_elem _ _).mul ((h1.matrix_elem _ _).mul (h3.matrix_elem _ _))
    have q2 : Continuous fun c => f c ⊗ₖ (g c ⊗ₖ g c) := continuous_matrix fun i j =>
      (h1.matrix_elem _ _).mul ((h3.matrix_elem _ _).mul (h3.matrix_elem _ _))
    refine ⟨cl _ (fun c => f c ⊗ₖ (f c ⊗ₖ g c)) + cl _ (fun c => f c ⊗ₖ (g c ⊗ₖ g c)), fun x => ?_⟩
    cases x
    · have i1 := cb_id _ (jid h2 h4)
      have i2 := cub_addb f g h1 h3 i1
      have f1 := cb_id f h2
      have f2 := cb_id g h4
      have g1 := cb_cont f h1
      have g2 := cb_cont g h3
      have i3 := (c1 _ _ _ _ (cb_cont _ (jcont h1 h3)) i1 (jcont (jcont g1 g2) (jcont q1 q2))
        (jid (jid f1 f2) (jid j1 j2))).2 i2
      refine i3.trans ?_
      rw [c2 _ _ _ _ (jcont g1 g2) (jid f1 f2) (jcont q1 q2) (jid j1 j2), c2 _ _ _ _ g1 f1 g2 f2,
        c2 _ _ _ _ q1 j1 q2 j2]
    · have i1 := cu_id 1 o1 _ (jid h2 h4)
      have i2 := cub_add 1 o1 f g h1 h3 i1
      have f1 := cu_id 1 o1 f h2
      have f2 := cu_id 1 o1 g h4
      have g1 := cu_cont 1 f h1
      have g2 := cu_cont 1 g h3
      have i3 := (c1 _ _ _ _ (cu_cont 1 _ (jcont h1 h3)) i1 (jcont (jcont g1 g2) (jcont q1 q2))
        (jid (jid f1 f2) (jid j1 j2))).2 i2
      refine i3.trans ?_
      rw [c2 _ _ _ _ (jcont g1 g2) (jid f1 f2) (jcont q1 q2) (jid j1 j2), c2 _ _ _ _ g1 f1 g2 f2,
        c2 _ _ _ _ q1 j1 q2 j2]
  -- b plus a trivial bundle
  have gc := jcont bc (oc (Fin t))
  have gi := jid bi (oi (Fin t))
  obtain ⟨C, hC⟩ := hE2 e _ ec ei gc gi
  obtain ⟨C', hC'⟩ := hE2 b _ bc bi (oc (Fin t)) (oi (Fin t))
  obtain ⟨k1, hk1⟩ := hE1 true t
  obtain ⟨k2, hk2⟩ := hE1 false t
  obtain ⟨n1, hn1⟩ := hE1 true p
  obtain ⟨n2, hn2⟩ := hE1 false p
  have a1 := (hC true).symm.trans ((hEi true _ _ (jcont ec gc) (jid ei gi) (oc _) (oi _) h).trans hn1)
  have a2 := (hC false).symm.trans ((hEi false _ _ (jcont ec gc) (jid ei gi) (oc _) (oi _) h).trans hn2)
  rw [hC' true, hk1] at a1
  rw [hC' false, hk2] at a2
  -- the tensor product with a trivial bundle
  let K : ∀ {α : Type} [Fintype α] [DecidableEq α], (X → Matrix α α ℝ) → M :=
    fun {α} _ _ f => cl (α × Fin q) fun c => f c ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℝ)
  have hK2 : ∀ {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
      (f : X → Matrix α α ℝ) (g : X → Matrix β β ℝ), Continuous f → (∀ c, f c * f c = f c) → Continuous g → (∀ c, g c * g c = g c) →
      K (fun c => fromBlocks (f c) 0 0 (g c)) = K f + K g := by
    intro α β _ _ _ _ f g h1 h2 h3 h4
    refine Eq.trans ?_ (c2 _ _ _ _ (kc f h1) (ki f h2) (kc g h3) (ki g h4))
    refine (c1 _ _ _ _ (kc _ (jcont h1 h3)) (ki _ (jid h2 h4)) (jcont (kc f h1) (kc g h3))
      (jid (ki f h2) (ki g h4))).2 (jperm (kc _ (jcont h1 h3)) (ki _ (jid h2 h4))
        (Equiv.sumProdDistrib _ _ _).symm fun c => ?_)
    ext i j
    rcases i with ⟨i, i'⟩ | ⟨i, i'⟩ <;> rcases j with ⟨j, j'⟩ | ⟨j, j'⟩ <;>
      simp [kroneckerMap_apply]
  have hK1 : ∀ n : ℕ, K (fun _ => (1 : Matrix (Fin n) (Fin n) ℝ)) = T (n * q) := by
    intro n
    refine Eq.trans ?_ (hT (Fin n × Fin q) (n * q) (by simp))
    exact congrArg _ (funext fun _ => one_kronecker_one)
  have a3 : K e + (K b + T (t * q)) = T (p * q) := by
    rw [← hK1 t, ← hK2 b _ bc bi (oc _) (oi _), ← hK2 e _ ec ei gc gi, ← hK1 p]
    exact (c1 _ _ _ _ (kc _ (jcont ec gc)) (ki _ (jid ei gi)) (kc _ (oc _)) (ki _ (oi _))).2 (kten q _ _ h)
  -- the relation for b
  have form : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : X → Matrix α α ℝ), Continuous f → (∀ c, f c * f c = f c) →
      ∀ y z : ℕ, (E true f + T y = E false f + (K f + T z) ↔ (∃ (u : X → Matrix ((α × α × α) ⊕ Fin y) ((α × α × α) ⊕ ((α × Fin q) ⊕ Fin z)) ℝ) (v : X → Matrix ((α × α × α) ⊕ ((α × Fin q) ⊕ Fin z)) ((α × α × α) ⊕ Fin y) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks ((fun c => (Matrix.of fun p q : α × α × α => (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2) + (1 : ℝ) * (f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1)) + (1 : ℝ) ^ 2 * (f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1))) / 3 : Matrix (α × α × α) (α × α × α) ℝ)) c) 0 0 1)) ∧ ∀ c, v c * u c = (fromBlocks ((fun c => (Matrix.of fun p q : α × α × α => (2 * (f c p.1 q.1 * (f c p.2.1 q.2.1 * f c p.2.2 q.2.2)) + 2 * (f c p.1 q.2.1 * (f c p.2.1 q.1 * f c p.2.2 q.2.2)) - f c p.1 q.2.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.1) - f c p.1 q.2.2 * (f c p.2.1 q.1 * f c p.2.2 q.2.1) - f c p.1 q.2.2 * (f c p.2.1 q.2.1 * f c p.2.2 q.1) - f c p.1 q.1 * (f c p.2.1 q.2.2 * f c p.2.2 q.2.1)) / 6 : Matrix (α × α × α) (α × α × α) ℝ)) c) 0 0 (fromBlocks (f c ⊗ₖ 1) 0 0 1)))) := by
    intro α _ _ f h1 h2 y z
    have f1 := cu_id 1 o1 f h2
    have f2 := cb_id f h2
    have g1 := cu_cont 1 f h1
    have g2 := cb_cont f h1
    have r1 := c2 _ _ _ _ g1 f1 (oc (Fin y)) (oi (Fin y))
    have r2 := c2 _ _ _ _ (kc f h1) (ki f h2) (oc (Fin z)) (oi (Fin z))
    have r3 := c2 _ _ _ _ g2 f2 (jcont (kc f h1) (oc (Fin z))) (jid (ki f h2) (oi (Fin z)))
    rw [r2] at r3
    refine Iff.trans (Eq.congr r1.symm r3.symm) ?_
    exact c1 _ _ _ _ (jcont g1 (oc _)) (jid f1 (oi _)) (jcont g2 (jcont (kc f h1) (oc _)))
      (jid f2 (jid (ki f h2) (oi _)))
  have a4 := (form b bc bi _ _).2 k
  -- ranks
  obtain ⟨s, us, vs, us1, us2⟩ := factor (e x0) (ei x0)
  have trs : trace (e x0) = s := by rw [← us1, trace_mul_comm, us2, trace_one, Fintype.card_fin]
  have tr1 : ∀ a, trace (e a) + (trace (b a) + t) = p := by
    intro a
    obtain ⟨u, v, _, _, h1, h2⟩ := h
    have := trace_mul_comm (u a) (v a)
    rw [h1, h2, tr_blk, tr_blk, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin] at this
    exact this
  have tr2 : ∀ a, trace (e a) = s := by
    intro a
    have h1 := tr1 a
    have h2 := tr1 x0
    rw [hb] at h1 h2
    rw [← trs]
    linear_combination h1 - h2
  let a := q * s' + m + k2 + t * q
  let d := n2 + p * q + (s' + m) + k1
  have a5 : E true e + T d = E false e + (K e + T (n1 + a)) := by
    have z1 : E false e + K e + (E true b + T k1 + C' + C) + T a = T d := by
      have : T d = (E false e + (E false b + T k2 + C') + C) + (K e + (K b + T (t * q))) + T (s' + m) + T k1 := by
        rw [a2, a3, ← hTa, ← hTa, ← hTa]
      rw [this]
      change _ + T (q * s' + m + k2 + t * q) = _
      rw [hTa _ (t * q), hTa _ k2]
      calc _ = (E true b + T (q * s' + m)) + (E false e + K e + T k1 + C' + C + T k2 + T (t * q)) := by abel
        _ = _ := by rw [a4]; abel
    rw [← z1, hTa n1 a, ← a1]
    abel
  have tr3 : s + d = q * s + (n1 + a) := by
    obtain ⟨u, v, _, _, h1, h2⟩ := (form e ec ei _ _).1 a5
    have h3 := trace_mul_comm (u x0) (v x0)
    rw [h1, h2, tr_blk, tr_blk, tr_blk, cu_tr 1 o1 e x0 (ei x0), cb_tr e x0 (ei x0), trace_kronecker,
      trace_one, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, trs] at h3
    have h4 : (s : ℝ) + d = q * s + ((n1 + a : ℕ) : ℝ) := by
      linear_combination h3
    exact_mod_cast h4
  refine ⟨s, d + (n1 + a), tr2, (form e ec ei _ _).1 ?_⟩
  have e1 : q * s + (d + (n1 + a)) = d + (n1 + a + q * s) := by ring
  have e2 : s + (d + (n1 + a)) = (n1 + a) + (n1 + a + q * s) := by omega
  rw [e1, e2, hTa, hTa _ (n1 + a + q * s), ← add_assoc, a5]
  simp only [add_assoc]

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 N hN h4 κ _ _ S e ec ei
  obtain ⟨n, t, p, c, hc, u, v, hu, hv, uv, vu⟩ := h1 N hN h4 κ e ec ei
  obtain ⟨s', m, hs, u', v', hu', hv', uv', vu'⟩ := h2 N hN h4 n c hc
  have cc : Continuous fun a : S => c a.val :=
    (LinearMap.continuous_of_finiteDimensional c).comp continuous_subtype_val
  have bi : ∀ a : S, ((1 / 2 : ℝ) • (1 + c a.val)) * ((1 / 2 : ℝ) • (1 + c a.val)) = (1 / 2 : ℝ) • (1 + c a.val) := by
    intro a
    have h := hc a.val
    rw [a.property, one_smul] at h
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h, one_mul, one_mul, mul_one]
    module
  have bc : Continuous fun a : S => (1 / 2 : ℝ) • ((1 : Matrix (Fin n) (Fin n) ℝ) + c a.val) := by
    have h1 : Continuous fun a : S => (1 : Matrix (Fin n) (Fin n) ℝ) + c a.val :=
      Continuous.add continuous_const cc
    exact Continuous.const_smul h1 (1 / 2 : ℝ)
  have cu1 : ∀ {α : Type} [Fintype α] [DecidableEq α] (g : S → Matrix α α ℝ) (a : S),
      (fun c => (Matrix.of fun p q : α × α × α => (g c p.1 q.1 * (g c p.2.1 q.2.1 * g c p.2.2 q.2.2) + (1 : ℝ) * (g c p.1 q.2.1 * (g c p.2.1 q.2.2 * g c p.2.2 q.1)) + (1 : ℝ) ^ 2 * (g c p.1 q.2.2 * (g c p.2.1 q.1 * g c p.2.2 q.2.1))) / 3 : Matrix (α × α × α) (α × α × α) ℝ)) a = fun p q => (g a p.1 q.1 * (g a p.2.1 q.2.1 * g a p.2.2 q.2.2) +
            g a p.1 q.2.1 * (g a p.2.1 q.2.2 * g a p.2.2 q.1) +
            g a p.1 q.2.2 * (g a p.2.1 q.1 * g a p.2.2 q.2.1)) / 3 := by
    intro α _ _ g a
    ext p q
    simp only [of_apply, one_pow, one_mul]
  have x0 : S := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨s, m', hs', U, V, hU, hV, UV, VU⟩ := glue S x0 e (fun a => (1 / 2 : ℝ) • (1 + c a.val)) ec ei
    bc bi t p (3 ^ N) s' m hs ⟨u, v, hu, hv, uv, vu⟩
    ⟨u', v', hu', hv', fun a => (uv' a).trans (congrArg (fun M => fromBlocks M 0 0 1) (cu1 (fun a : S => (1 / 2 : ℝ) • (1 + c a.val)) a).symm), vu'⟩
  exact ⟨s, m', hs', U, V, hU, hV, fun a => (UV a).trans (congrArg (fun M => fromBlocks M 0 0 1) (cu1 e a)), VU⟩

end

end OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
