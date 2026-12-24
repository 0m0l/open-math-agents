import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-
Real psi^3 on real Clifford bundles over S^(2N): psi^3 b - s = 3^N (b - s).

1. Let f be the negative part of g 0. The third power of the complex b -> f, with Koszul signs, is a complex with
   an action of S3. An explicit matrix (vv, uu, big) compares it with the Clifford bundle of (y1 + y2 + y3) / sqrt 3,
   where y1, y2, y3 are the three anticommuting copies of the odd generators.
2. The matrix commutes with the graded rotation Rt and the graded transposition St. So it restricts to the range of
   the two idempotents prj true (rotation invariants) and prj false (two dimensional representation).
3. The mixed terms are induced, so their classes do not depend on the idempotent (ind_iso, ind_iso_w, cl_ev).
4. A real Clifford family is determined up to conjugacy by its size and by the trace of its volume element. This is
   proved over the complex numbers (classify, conj), and a determinant polynomial gives a real matrix (real_conj).
5. The sizes of the two ranges differ by n, and the traces differ by 3^N times the trace of the given family. So the
   difference of the two bundles is 3^N b plus a hyperbolic bundle, which is trivial (cl_hyp).
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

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
section
variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- Triple Kronecker product. -/
def t3 (A B C : Matrix κ μ ℝ) : Matrix (κ × κ × κ) (μ × μ × μ) ℝ := A ⊗ₖ (B ⊗ₖ C)

lemma t3_mul {ν : Type} [Fintype ν] (A B C : Matrix κ μ ℝ) (A' B' C' : Matrix μ ν ℝ) :
    t3 A B C * t3 A' B' C' = t3 (A * A') (B * B') (C * C') := by
  simp only [t3, ← mul_kronecker_mul]

lemma t3_one : t3 (1 : Matrix κ κ ℝ) 1 1 = 1 := by simp only [t3, one_kronecker_one]
lemma t3_add1 (A A' B C : Matrix κ μ ℝ) : t3 (A + A') B C = t3 A B C + t3 A' B C := add_kronecker _ _ _
lemma t3_add2 (A B B' C : Matrix κ μ ℝ) : t3 A (B + B') C = t3 A B C + t3 A B' C := by
  simp only [t3, add_kronecker, kronecker_add]
lemma t3_add3 (A B C C' : Matrix κ μ ℝ) : t3 A B (C + C') = t3 A B C + t3 A B C' := by
  simp only [t3, add_kronecker, kronecker_add]
lemma t3_sm1 (z : ℝ) (A B C : Matrix κ μ ℝ) : t3 (z • A) B C = z • t3 A B C := by
  simp only [t3, smul_kronecker]
lemma t3_sm2 (z : ℝ) (A B C : Matrix κ μ ℝ) : t3 A (z • B) C = z • t3 A B C := by
  simp only [t3, smul_kronecker, kronecker_smul]
lemma t3_sm3 (z : ℝ) (A B C : Matrix κ μ ℝ) : t3 A B (z • C) = z • t3 A B C := by
  simp only [t3, kronecker_smul]
lemma t3_ng1 (A B C : Matrix κ μ ℝ) : t3 (-A) B C = -t3 A B C := by
  have := t3_sm1 (-1) A B C; simpa only [neg_smul, one_smul] using this
lemma t3_ng2 (A B C : Matrix κ μ ℝ) : t3 A (-B) C = -t3 A B C := by
  have := t3_sm2 (-1) A B C; simpa only [neg_smul, one_smul] using this
lemma t3_ng3 (A B C : Matrix κ μ ℝ) : t3 A B (-C) = -t3 A B C := by
  have := t3_sm3 (-1) A B C; simpa only [neg_smul, one_smul] using this
lemma t3_z1 (B C : Matrix κ μ ℝ) : t3 0 B C = 0 := by simp [t3]
lemma t3_z2 (A C : Matrix κ μ ℝ) : t3 A 0 C = 0 := by simp [t3]
lemma t3_z3 (A B : Matrix κ μ ℝ) : t3 A B 0 = 0 := by simp [t3]

/-- The cyclic permutation. -/
def ro (κ : Type) [Fintype κ] [DecidableEq κ] : Matrix (κ × κ × κ) (κ × κ × κ) ℝ :=
  (1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1))

lemma ro_t3 (A B C : Matrix κ μ ℝ) : ro κ * t3 A B C = t3 B C A * ro μ := by
  refine (rot_mul _).trans ?_
  refine Eq.trans ?_ (mul_rot _).symm
  ext p q
  simp only [t3, submatrix_apply, kroneckerMap_apply, id]
  ring

lemma ro3 : ro κ * ro κ * ro κ = 1 := by
  have := rot3 (κ := κ)
  exact this

lemma tr_ro (A B C : Matrix κ κ ℝ) : trace (t3 A B C * ro κ) = trace (A * B * C) := by
  have h : t3 A B C * ro κ = _ := mul_rot _
  rw [h]
  simp only [trace, diag_apply, submatrix_apply, t3, kroneckerMap_apply, id, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

lemma tr_ro2 (A B C : Matrix κ κ ℝ) : trace (t3 A B C * (ro κ * ro κ)) = trace (A * C * B) := by
  have h : t3 A B C * (ro κ * ro κ) = _ := (Matrix.mul_assoc _ _ _).symm.trans
    ((congrArg (· * ro κ) (mul_rot _)).trans (mul_rot _))
  rw [h]
  simp only [trace, diag_apply, submatrix_apply, t3, kroneckerMap_apply, id, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- Positive and negative part of an involution. -/
noncomputable def pp (γ : Matrix κ κ ℝ) : Matrix κ κ ℝ := (1 / 2 : ℝ) • (1 + γ)
noncomputable def mm (γ : Matrix κ κ ℝ) : Matrix κ κ ℝ := (1 / 2 : ℝ) • (1 - γ)

lemma pm (γ : Matrix κ κ ℝ) : pp γ + mm γ = 1 := by simp only [pp, mm]; module
section
variable {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1)
include hγ
lemma gp : γ * pp γ = pp γ := by simp only [pp, mul_smul_comm, mul_add, hγ, mul_one, add_comm]
lemma pg : pp γ * γ = pp γ := by simp only [pp, smul_mul_assoc, add_mul, hγ, one_mul, add_comm]
lemma gm : γ * mm γ = -mm γ := by simp only [mm, mul_smul_comm, mul_sub, hγ, mul_one]; module
lemma mg : mm γ * γ = -mm γ := by simp only [mm, smul_mul_assoc, sub_mul, hγ, one_mul]; module
lemma p2 : pp γ * pp γ = pp γ := by
  nth_rw 1 [pp]; rw [smul_mul_assoc, add_mul, gp hγ, one_mul]; module
lemma m2 : mm γ * mm γ = mm γ := by
  nth_rw 1 [mm]; rw [smul_mul_assoc, sub_mul, gm hγ, one_mul]; module
lemma pm0 : pp γ * mm γ = 0 := by
  nth_rw 1 [pp]; rw [smul_mul_assoc, add_mul, gm hγ, one_mul]; module
lemma mp0 : mm γ * pp γ = 0 := by
  nth_rw 1 [mm]; rw [smul_mul_assoc, sub_mul, gp hγ, one_mul]; module
end

/-- Koszul sign and the graded rotation. -/
noncomputable def sg (γ : Matrix κ κ ℝ) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ := t3 1 1 (pp γ) + t3 γ γ (mm γ)
noncomputable def Rt (γ : Matrix κ κ ℝ) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ := sg γ * ro κ

/-- The three graded copies of an odd operator. -/
noncomputable def ct (γ : Matrix κ κ ℝ) (k : Fin 3) (y : Matrix κ κ ℝ) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ :=
  match k with
  | 0 => t3 y 1 1
  | 1 => t3 γ y 1
  | 2 => t3 γ γ y

section
variable {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1)
include hγ

lemma sq2 : sg γ * (ro κ * sg γ) = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) +
    t3 1 (mm γ) (mm γ)) * ro κ := by
  simp only [sg, mul_add, add_mul, ro_t3]
  simp only [← Matrix.mul_assoc, t3_mul, gp hγ, pg hγ, gm hγ, mg hγ, hγ, mul_one, one_mul, t3_ng1, t3_ng2, t3_ng3,
    neg_neg]
  abel

lemma Rt2 : Rt γ * Rt γ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) +
    t3 1 (mm γ) (mm γ)) * (ro κ * ro κ) := by
  rw [← Matrix.mul_assoc, ← sq2 hγ]; simp only [Rt, Matrix.mul_assoc]

lemma Rt3 : Rt γ * Rt γ * Rt γ = 1 := by
  have h : ro κ * ro κ * sg γ = (t3 (pp γ) 1 1 + t3 (mm γ) γ γ) * (ro κ * ro κ) := by
    simp only [sg, mul_add, add_mul, Matrix.mul_assoc, ro_t3]
    simp only [← Matrix.mul_assoc, ro_t3]
  have h2 : (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
      (t3 (pp γ) 1 1 + t3 (mm γ) γ γ) = 1 := by
    simp only [mul_add, add_mul, t3_mul, gp hγ, pg hγ, gm hγ, mg hγ, hγ, mul_one, one_mul, t3_ng1, t3_ng2, t3_ng3,
      neg_neg]
    rw [← t3_one (κ := κ)]
    have h1 : t3 (1 : Matrix κ κ ℝ) 1 1 = t3 (pp γ + mm γ) (pp γ + mm γ) (pp γ + mm γ) := by rw [pm]
    rw [h1]
    simp only [t3_add1, t3_add2, t3_add3]
    abel
  rw [Rt2 hγ]
  calc _ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
      (ro κ * ro κ * sg γ) * ro κ := by simp only [Rt, Matrix.mul_assoc]
    _ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
      (t3 (pp γ) 1 1 + t3 (mm γ) γ γ) * (ro κ * ro κ * ro κ) := by rw [h]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, ro3, Matrix.one_mul]

omit hγ in
lemma sg_even (A B C : Matrix κ κ ℝ) (hA : γ * A = A * γ) (hB : γ * B = B * γ) (hC : γ * C = C * γ) :
    sg γ * t3 A B C = t3 A B C * sg γ := by
  have h1 : pp γ * C = C * pp γ := by simp only [pp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hC, one_mul, mul_one]
  have h2 : mm γ * C = C * mm γ := by simp only [mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hC, one_mul, mul_one]
  simp only [sg, add_mul, mul_add, t3_mul, one_mul, mul_one, hA, hB, h1, h2]

omit hγ in
lemma Rt_even (A B C : Matrix κ κ ℝ) (hA : γ * A = A * γ) (hB : γ * B = B * γ) (hC : γ * C = C * γ) :
    Rt γ * t3 A B C = t3 B C A * Rt γ := by
  rw [Rt, Matrix.mul_assoc, ro_t3, ← Matrix.mul_assoc, sg_even _ _ _ hB hC hA, Matrix.mul_assoc]

lemma Rt_ct (y : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) :
    Rt γ * ct γ 0 y = ct γ 2 y * Rt γ ∧ Rt γ * ct γ 1 y = ct γ 0 y * Rt γ ∧ Rt γ * ct γ 2 y = ct γ 1 y * Rt γ := by
  have yp : pp γ * y = y * mm γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hy, one_mul, mul_one]; module
  have ym : mm γ * y = y * pp γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hy, one_mul, mul_one]; module
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Rt, ct, Matrix.mul_assoc, ro_t3]
    simp only [← Matrix.mul_assoc]
    congr 1
    simp only [sg, add_mul, mul_add, t3_mul, one_mul, mul_one, yp, ym, hy, pg hγ, mg hγ, gp hγ, gm hγ, hγ,
      t3_ng1, t3_ng2, t3_ng3, neg_neg]
    try abel

lemma tr_Rt (A : Matrix κ κ ℝ) : trace (t3 A γ γ * Rt γ) = trace A := by
  rw [Rt, ← Matrix.mul_assoc, sg]
  simp only [mul_add, t3_mul, add_mul, trace_add, tr_ro, mul_one, gp hγ, gm hγ, hγ, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, trace_neg, neg_neg]
  rw [← trace_add, ← mul_add, pm, mul_one]

lemma tr_Rt2 (A : Matrix κ κ ℝ) : trace (t3 A γ γ * (Rt γ * Rt γ)) = trace A := by
  rw [Rt2 hγ, ← Matrix.mul_assoc]
  simp only [mul_add, t3_mul, add_mul, trace_add, tr_ro2, mul_one, gp hγ, gm hγ, hγ, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, p2 hγ, m2 hγ, pm0 hγ, mp0 hγ, Matrix.mul_zero, trace_zero, trace_neg, neg_zero, add_zero, neg_neg]
  rw [← trace_add, ← mul_add, pm, mul_one]

lemma ct_anti (j k : Fin 3) (y z : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) (hz : γ * z = -(z * γ))
    (h : y * z = -(z * y)) : ct γ j y * ct γ k z = -(ct γ k z * ct γ j y) := by
  fin_cases j <;> fin_cases k <;>
    simp only [ct, t3_mul, hy, hz, h, hγ, one_mul, mul_one, t3_ng1, t3_ng2, t3_ng3, neg_neg]

lemma ct_G (k : Fin 3) (y : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) :
    ct γ k y * t3 γ γ γ = -(t3 γ γ γ * ct γ k y) := by
  fin_cases k <;> simp only [ct, t3_mul, hy, hγ, one_mul, mul_one, t3_ng1, t3_ng2, t3_ng3, neg_neg]

/-- Sum of the three copies: square. -/
lemma ct_sq (y : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) :
    (ct γ 0 y + ct γ 1 y + ct γ 2 y) * (ct γ 0 y + ct γ 1 y + ct γ 2 y) =
      t3 (y * y) 1 1 + t3 1 (y * y) 1 + t3 1 1 (y * y) := by
  simp only [ct, add_mul, mul_add, t3_mul, hy, hγ, one_mul, mul_one, t3_ng1, t3_ng2, t3_ng3, neg_neg]
  abel
end

/-- The transposition and the graded transposition of the first two factors. -/
def swp (κ : Type) [Fintype κ] [DecidableEq κ] : Matrix (κ × κ × κ) (κ × κ × κ) ℝ :=
  (1 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.1, x.2.2))

lemma swp_t3 (A B C : Matrix κ μ ℝ) : swp κ * t3 A B C = t3 B A C * swp μ := by
  refine (sw_mul _).trans ?_
  refine Eq.trans ?_ (mul_sw _).symm
  ext p q
  simp only [t3, submatrix_apply, kroneckerMap_apply, id]
  ring

lemma swp2 : swp κ * swp κ = 1 := by
  have := sw2 (κ := κ)
  exact this

lemma swp_ro : swp κ * ro κ = ro κ * ro κ * swp κ := by
  have := sw_rot (κ := κ)
  exact this

noncomputable def ks (γ : Matrix κ κ ℝ) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ := t3 (pp γ) 1 1 + t3 (mm γ) γ 1
noncomputable def St (γ : Matrix κ κ ℝ) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ := ks γ * swp κ

lemma St_even {γ : Matrix κ κ ℝ} (A B C : Matrix κ κ ℝ) (hA : γ * A = A * γ) (hB : γ * B = B * γ) :
    St γ * t3 A B C = t3 B A C * St γ := by
  have h1 : pp γ * B = B * pp γ := by simp only [pp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, hB, one_mul, mul_one]
  have h2 : mm γ * B = B * mm γ := by simp only [mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, hB, one_mul, mul_one]
  rw [St, Matrix.mul_assoc, swp_t3, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  congr 1
  simp only [ks, add_mul, mul_add, t3_mul, one_mul, mul_one, hA, h1, h2]

section
variable {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1)
include hγ

lemma St2 : St γ * St γ = 1 := by
  have h : swp κ * ks γ = (t3 1 (pp γ) 1 + t3 γ (mm γ) 1) * swp κ := by
    simp only [ks, mul_add, add_mul, swp_t3]
  have h2 : ks γ * (t3 1 (pp γ) 1 + t3 γ (mm γ) 1) = 1 := by
    simp only [ks, mul_add, add_mul, t3_mul, gp hγ, pg hγ, gm hγ, mg hγ, hγ, mul_one, one_mul, t3_ng1, t3_ng2, t3_ng3,
      neg_neg]
    have h1 : t3 (1 : Matrix κ κ ℝ) 1 1 = t3 (pp γ + mm γ) (pp γ + mm γ) 1 := by rw [pm]
    rw [← t3_one (κ := κ), h1]
    simp only [t3_add1, t3_add2, t3_add3]
    try abel
  calc _ = ks γ * (swp κ * ks γ) * swp κ := by simp only [St, Matrix.mul_assoc]
    _ = ks γ * (t3 1 (pp γ) 1 + t3 γ (mm γ) 1) * (swp κ * swp κ) := by rw [h]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h2, swp2, Matrix.one_mul]

lemma St_Rt : St γ * Rt γ = Rt γ * Rt γ * St γ := by
  have h1 : swp κ * sg γ = sg γ * swp κ := by simp only [sg, mul_add, add_mul, swp_t3]
  have h2 : ro κ * ro κ * ks γ = (t3 1 (pp γ) 1 + t3 1 (mm γ) γ) * (ro κ * ro κ) := by
    simp only [ks, mul_add, add_mul, Matrix.mul_assoc, ro_t3]
    simp only [← Matrix.mul_assoc, ro_t3]
  have h3 : ks γ * sg γ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
      (t3 1 (pp γ) 1 + t3 1 (mm γ) γ) := by
    simp only [ks, sg, mul_add, add_mul, t3_mul, gp hγ, pg hγ, gm hγ, mg hγ, hγ, p2 hγ, m2 hγ, pm0 hγ, mp0 hγ, mul_one,
      one_mul, t3_ng1, t3_ng2, t3_ng3, t3_z1, t3_z2, t3_z3, neg_neg, neg_zero, add_zero, zero_add]
    have g1 : ∀ B C : Matrix κ κ ℝ, t3 1 B C = t3 (pp γ) B C + t3 (mm γ) B C := fun B C => by rw [← t3_add1, pm]
    have g0 : γ = pp γ + -mm γ := by simp only [pp, mm]; module
    have g2 : ∀ B C : Matrix κ κ ℝ, t3 γ B C = t3 (pp γ) B C - t3 (mm γ) B C := fun B C => by
      nth_rw 1 [g0]; rw [t3_add1, t3_ng1]; abel
    have g3 : ∀ A C : Matrix κ κ ℝ, t3 A 1 C = t3 A (pp γ) C + t3 A (mm γ) C := fun B C => by rw [← t3_add2, pm]
    have g4 : ∀ A C : Matrix κ κ ℝ, t3 A γ C = t3 A (pp γ) C - t3 A (mm γ) C := fun A C => by
      nth_rw 1 [g0]; rw [t3_add2, t3_ng2]; abel
    simp only [g1, g2, g3, g4]
    try abel
  calc _ = ks γ * (swp κ * sg γ) * ro κ := by simp only [St, Rt, Matrix.mul_assoc]
    _ = ks γ * sg γ * (swp κ * ro κ) := by rw [h1]; simp only [Matrix.mul_assoc]
    _ = (t3 1 (pp γ) (pp γ) + t3 γ (mm γ) (pp γ) + t3 γ (pp γ) (mm γ) + t3 1 (mm γ) (mm γ)) *
        ((t3 1 (pp γ) 1 + t3 1 (mm γ) γ) * (ro κ * ro κ)) * swp κ := by rw [swp_ro, h3]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [← h2, Rt2 hγ, St]; simp only [Matrix.mul_assoc]

lemma St_ct (y : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) :
    St γ * ct γ 0 y = ct γ 1 y * St γ ∧ St γ * ct γ 1 y = ct γ 0 y * St γ ∧ St γ * ct γ 2 y = ct γ 2 y * St γ := by
  have yp : pp γ * y = y * mm γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hy, one_mul, mul_one]; module
  have ym : mm γ * y = y * pp γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hy, one_mul, mul_one]; module
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [St, ct, Matrix.mul_assoc, swp_t3]
    simp only [← Matrix.mul_assoc]
    congr 1
    simp only [ks, add_mul, mul_add, t3_mul, one_mul, mul_one, yp, ym, hy, pg hγ, mg hγ, gp hγ, gm hγ, hγ,
      t3_ng1, t3_ng2, t3_ng3, neg_neg]
    try abel
end
end

end

section
section
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

noncomputable def vv (s : ℝ) (D : Matrix α α ℝ) (Q : Matrix β α ℝ) (Q' : Matrix α β ℝ) (Ep Em : Matrix α α ℝ)
    (Γ P : Matrix β β ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  fromBlocks (D * Ep) (s • (Q' * mm Γ)) (-(P * (pp Γ * Q))) (P * mm Γ)
noncomputable def uu (s : ℝ) (D : Matrix α α ℝ) (Q : Matrix β α ℝ) (Q' : Matrix α β ℝ) (Ep Em : Matrix α α ℝ)
    (Γ P : Matrix β β ℝ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  fromBlocks (D * Em) (-(Q' * (pp Γ * P))) (s • (mm Γ * Q)) (mm Γ * P)

lemma cancel4 (s : ℝ) (h0 : s ≠ 0) (A : Matrix α β ℝ) (h : s • A = 0) : A = 0 :=
  (smul_eq_zero.1 h).resolve_left h0

/-- Sandwich relations for the involutions G and T = C + (2 s^2 - 1) G. -/
lemma sand (s : ℝ) (Γ C : Matrix β β ℝ) (hG : Γ * Γ = 1) (hCG : C * Γ = -(Γ * C))
    (hCC : C * C = (4 * s ^ 2 * (1 - s ^ 2)) • 1) :
    let T := C + (2 * s ^ 2 - 1) • Γ
    pp T * pp T = pp T ∧ pp Γ * pp T * pp Γ = s ^ 2 • pp Γ ∧ mm Γ * pp T * mm Γ = (1 - s ^ 2) • mm Γ ∧
    pp Γ * pp T * mm Γ = (1 / 2 : ℝ) • (C * mm Γ) ∧ mm Γ * pp T * pp Γ = (1 / 2 : ℝ) • (mm Γ * C) ∧
    pp T * pp Γ * pp T = s ^ 2 • pp T ∧ pp T * mm Γ * pp T = (1 - s ^ 2) • pp T ∧
    mm Γ * ((2 * s ^ 2) • 1 - C) = mm Γ * (1 - T) ∧ ((2 * s ^ 2) • 1 - C) * mm Γ = (1 - T) * mm Γ ∧
    T * T = 1 := by
  intro T
  have CG : C * Γ = -(Γ * C) := hCG
  have pC : pp Γ * C = C * mm Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, CG, one_mul, mul_one]; module
  have mC : mm Γ * C = C * pp Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, CG, one_mul, mul_one]; module
  have hTT : T * T = 1 := by
    simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hG, hCC, CG]; module
  have eT : pp T = (1 / 2 : ℝ) • (1 + C + (2 * s ^ 2 - 1) • Γ) := by simp only [pp, T]; module
  have hTG : T * Γ + Γ * T = (2 * (2 * s ^ 2 - 1)) • 1 := by
    simp only [T, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hG, CG]; module
  have TGT : T * Γ * T = (2 * (2 * s ^ 2 - 1)) • T - Γ := by
    have : T * Γ = (2 * (2 * s ^ 2 - 1)) • 1 - Γ * T := by rw [← hTG]; abel
    rw [this, sub_mul, Matrix.mul_assoc, hTT, smul_mul_assoc, one_mul, mul_one]
  have c0 : pp Γ * (C * pp Γ) = 0 := by rw [← Matrix.mul_assoc, pC, Matrix.mul_assoc, mp0 hG, Matrix.mul_zero]
  have c1 : mm Γ * (C * mm Γ) = 0 := by rw [← Matrix.mul_assoc, mC, Matrix.mul_assoc, pm0 hG, Matrix.mul_zero]
  have k : pp T * Γ * pp T = (2 * s ^ 2 - 1) • pp T := by
    simp only [pp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, TGT]
    have : Γ * T = (2 * (2 * s ^ 2 - 1)) • 1 - T * Γ := by rw [← hTG]; abel
    rw [this]; module
  refine ⟨p2 hTT, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hTT⟩
  · rw [eT]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, c0, gp hG, p2 hG]
    module
  · rw [eT]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, c1, gm hG, m2 hG,
      Matrix.mul_neg]
    module
  · rw [eT]
    have : pp Γ * (C * mm Γ) = C * mm Γ := by rw [← Matrix.mul_assoc, pC, Matrix.mul_assoc, m2 hG]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, this, gm hG, pm0 hG,
      Matrix.mul_neg]
    module
  · rw [eT]
    have : mm Γ * (C * pp Γ) = mm Γ * C := by rw [← mC, ← Matrix.mul_assoc, m2 hG]
    simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, mul_one, one_mul, Matrix.mul_assoc, this, gp hG, mp0 hG]
    module
  · have : pp Γ = (1 / 2 : ℝ) • (1 + Γ) := rfl
    rw [this, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, k, mul_one, p2 hTT]; module
  · have : mm Γ = (1 / 2 : ℝ) • (1 - Γ) := rfl
    rw [this, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, k, mul_one, p2 hTT]; module
  · simp only [T, mul_sub, mul_add, mul_smul_comm, mg hG, mul_one]; module
  · simp only [T, sub_mul, add_mul, smul_mul_assoc, gm hG, one_mul]; module

lemma big (s δ : ℝ) (D : Matrix α α ℝ) (Q : Matrix β α ℝ) (Q' : Matrix α β ℝ) (Ep Em : Matrix α α ℝ)
    (Γ C : Matrix β β ℝ) (hδ : δ = 1 - s ^ 2 + s ^ 8)
    (hG : Γ * Γ = 1) (hCG : C * Γ = -(Γ * C)) (hCC : C * C = (4 * s ^ 2 * (1 - s ^ 2)) • 1)
    (h0 : s = 0 → C = 0)
    (hDD : D * D = (1 - s ^ 2) • (Ep + Em)) (hDp : D * Ep = Em * D) (hDm : D * Em = Ep * D)
    (hpp : Ep * Ep = Ep) (hmm : Em * Em = Em) (hpm : Ep * Em = 0) (hmp : Em * Ep = 0)
    (hQQ : Q * Q' = (s ^ 6) • 1) (hQ : Q' * Q = (s ^ 6) • (Ep + Em))
    (hQp : Q * Ep = pp Γ * Q) (hQm : Q * Em = mm Γ * Q) (hQp' : Ep * Q' = Q' * pp Γ) (hQm' : Em * Q' = Q' * mm Γ)
    (hC : (2 * s) • (Q * D) = C * Q) (hC' : (2 * s) • (D * Q') = Q' * C) :
    let P := pp (C + (2 * s ^ 2 - 1) • Γ)
    uu s D Q Q' Ep Em Γ P * vv s D Q Q' Ep Em Γ P = δ • fromBlocks Ep 0 0 (mm Γ) ∧
    vv s D Q Q' Ep Em Γ P * uu s D Q Q' Ep Em Γ P = δ • fromBlocks Em 0 0 P := by
  obtain ⟨PP, a1, a2, a3, a4, a5, a6, a7, a8, TT⟩ := sand s Γ C hG hCG hCC
  intro P
  change P * P = P at PP
  change pp Γ * P * pp Γ = _ at a1
  change mm Γ * P * mm Γ = _ at a2
  change pp Γ * P * mm Γ = _ at a3
  change mm Γ * P * pp Γ = _ at a4
  change P * pp Γ * P = _ at a5
  change P * mm Γ * P = _ at a6
  have pC : pp Γ * C = C * mm Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hCG, one_mul, mul_one]; module
  have mC : mm Γ * C = C * pp Γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hCG, one_mul, mul_one]; module
  have TP : (1 - (C + (2 * s ^ 2 - 1) • Γ)) * P = 0 := by
    have : 1 - (C + (2 * s ^ 2 - 1) • Γ) = (2 : ℝ) • mm (C + (2 * s ^ 2 - 1) • Γ) := by simp only [mm]; module
    rw [this, smul_mul_assoc, mp0 TT, smul_zero]
  have PT : P * (1 - (C + (2 * s ^ 2 - 1) • Γ)) = 0 := by
    have : 1 - (C + (2 * s ^ 2 - 1) • Γ) = (2 : ℝ) • mm (C + (2 * s ^ 2 - 1) • Γ) := by simp only [mm]; module
    rw [this, mul_smul_comm, pm0 TT, smul_zero]
  have DD2 : ∀ A : Matrix α α ℝ, D * (D * A) = (1 - s ^ 2) • ((Ep + Em) * A) := fun A => by
    rw [← Matrix.mul_assoc, hDD, smul_mul_assoc]
  refine ⟨?_, ?_⟩
  · rw [uu, vv, fromBlocks_multiply, fromBlocks_smul]
    congr 1
    · have e1 : D * Em * (D * Ep) = (1 - s ^ 2) • Ep := by
        rw [hDp, ← Matrix.mul_assoc, Matrix.mul_assoc D Em Em, hmm, hDm, Matrix.mul_assoc, hDD, Matrix.mul_smul, mul_add,
          hpp, hpm, add_zero]
      have e2 : Q' * (pp Γ * P) * (P * (pp Γ * Q)) = (s ^ 8) • Ep := by
        calc _ = Q' * (pp Γ * (P * P) * pp Γ) * Q := by simp only [Matrix.mul_assoc]
          _ = s ^ 2 • (Q' * (pp Γ * Q)) := by
            rw [PP, a1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = _ := by rw [← Matrix.mul_assoc, ← hQp', Matrix.mul_assoc, hQ, Matrix.mul_smul, mul_add, hpp, hpm, add_zero,
                        smul_smul]; congr 1; ring
      rw [e1, Matrix.neg_mul, Matrix.mul_neg, neg_neg, e2, hδ]; module
    · have e1 : D * Em * (s • (Q' * mm Γ)) = (1 / 2 : ℝ) • (Q' * (C * mm Γ)) := by
        have : D * Em * (Q' * mm Γ) = D * Q' * mm Γ := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc Em, hQm', Matrix.mul_assoc Q', m2 hG, Matrix.mul_assoc]
        rw [Matrix.mul_smul, this, ← Matrix.mul_assoc Q', ← hC', Matrix.smul_mul, smul_smul]; congr 1; ring
      have e2 : Q' * (pp Γ * P) * (P * mm Γ) = (1 / 2 : ℝ) • (Q' * (C * mm Γ)) := by
        calc _ = Q' * (pp Γ * (P * P) * mm Γ) := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [PP, a3, Matrix.mul_smul]
      rw [e1, Matrix.neg_mul, e2, smul_zero, add_neg_cancel]
    · have e1 : s • (mm Γ * Q) * (D * Ep) = (1 / 2 : ℝ) • (mm Γ * C * Q) := by
        have : mm Γ * Q * (D * Ep) = mm Γ * (Q * D) := by
          rw [hDp, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hQm, Matrix.mul_assoc (mm Γ) Q D, ← Matrix.mul_assoc, m2 hG]
        rw [Matrix.smul_mul, this, Matrix.mul_assoc, ← hC, Matrix.mul_smul, smul_smul]; congr 1; ring
      have e2 : mm Γ * P * (P * (pp Γ * Q)) = (1 / 2 : ℝ) • (mm Γ * C * Q) := by
        calc _ = (mm Γ * (P * P) * pp Γ) * Q := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [PP, a4, Matrix.smul_mul]
      rw [e1, Matrix.mul_neg, e2, smul_zero, add_neg_cancel]
    · have e1 : s • (mm Γ * Q) * (s • (Q' * mm Γ)) = s ^ 8 • mm Γ := by
        have : mm Γ * Q * (Q' * mm Γ) = s ^ 6 • mm Γ := by
          calc _ = mm Γ * (Q * Q') * mm Γ := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [hQQ, Matrix.mul_smul, mul_one, Matrix.smul_mul, m2 hG]
        rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul]; congr 1; ring
      have e2 : mm Γ * P * (P * mm Γ) = (1 - s ^ 2) • mm Γ := by
        calc _ = mm Γ * (P * P) * mm Γ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [PP, a2]
      rw [e1, e2, hδ]; module
  · rw [uu, vv, fromBlocks_multiply, fromBlocks_smul]
    congr 1
    · have e1 : D * Ep * (D * Em) = (1 - s ^ 2) • Em := by
        rw [hDm, ← Matrix.mul_assoc, Matrix.mul_assoc D Ep Ep, hpp, hDp, Matrix.mul_assoc, hDD, Matrix.mul_smul, mul_add,
          hmm, hmp, zero_add]
      have e2 : s • (Q' * mm Γ) * (s • (mm Γ * Q)) = s ^ 8 • Em := by
        have : Q' * mm Γ * (mm Γ * Q) = s ^ 6 • Em := by
          calc _ = Q' * (mm Γ * mm Γ) * Q := by simp only [Matrix.mul_assoc]
            _ = _ := by rw [m2 hG, ← hQm', Matrix.mul_assoc, hQ, Matrix.mul_smul, mul_add, hmp, hmm, zero_add]
        rw [Matrix.smul_mul, Matrix.mul_smul, this, smul_smul, smul_smul]; congr 1; ring
      rw [e1, e2, hδ]; module
    · rw [smul_zero]
      by_cases hs : s = 0
      · have hP : P = mm Γ := by
          change pp _ = _
          rw [h0 hs, hs]; simp only [pp, mm]; module
        rw [hP, pm0 hG, hs]; simp
      · refine cancel4 (2 * s) (mul_ne_zero two_ne_zero hs) _ ?_
        have e1 : (2 * s) • (D * Ep * -(Q' * (pp Γ * P))) = -(Q' * (mm Γ * (C * P))) := by
          have : D * Ep * (Q' * (pp Γ * P)) = D * Q' * (pp Γ * P) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc Ep, hQp', Matrix.mul_assoc Q', ← Matrix.mul_assoc (pp Γ), p2 hG,
              ← Matrix.mul_assoc D]
          rw [Matrix.mul_neg, this, smul_neg, ← Matrix.smul_mul, hC', Matrix.mul_assoc, ← Matrix.mul_assoc C, ← mC,
            Matrix.mul_assoc]
        have e2 : (2 * s) • (s • (Q' * mm Γ) * (mm Γ * P)) = Q' * (mm Γ * ((2 * s ^ 2) • P)) := by
          have : Q' * mm Γ * (mm Γ * P) = Q' * (mm Γ * P) := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mm Γ), m2 hG]
          rw [Matrix.smul_mul, this, smul_smul, Matrix.mul_smul, Matrix.mul_smul]; congr 1; ring
        have e3 : mm Γ * ((2 * s ^ 2) • P) - mm Γ * (C * P) = 0 := by
          have : mm Γ * ((2 * s ^ 2) • P) - mm Γ * (C * P) = mm Γ * ((2 * s ^ 2) • 1 - C) * P := by
            simp only [Matrix.mul_assoc, sub_mul, mul_sub, Matrix.smul_mul, one_mul]
          rw [this, a7, Matrix.mul_assoc, TP, Matrix.mul_zero]
        rw [smul_add, e1, e2, neg_add_eq_sub, ← Matrix.mul_sub, e3, Matrix.mul_zero]
    · rw [smul_zero]
      by_cases hs : s = 0
      · have hP : P = mm Γ := by
          change pp _ = _
          rw [h0 hs, hs]; simp only [pp, mm]; module
        have h1 : mm Γ * (pp Γ * Q) = 0 := by rw [← Matrix.mul_assoc, mp0 hG, Matrix.zero_mul]
        rw [hP, h1, hs]; simp
      · refine cancel4 (2 * s) (mul_ne_zero two_ne_zero hs) _ ?_
        have e1 : (2 * s) • (-(P * (pp Γ * Q)) * (D * Em)) = -(P * (C * mm Γ) * Q) := by
          have : P * (pp Γ * Q) * (D * Em) = P * (pp Γ * (Q * D)) := by
            rw [hDm, Matrix.mul_assoc, Matrix.mul_assoc (pp Γ), ← Matrix.mul_assoc Q, hQp, Matrix.mul_assoc (pp Γ) Q D,
              ← Matrix.mul_assoc (pp Γ), p2 hG]
          rw [Matrix.neg_mul, this, smul_neg, ← Matrix.mul_smul, ← Matrix.mul_smul, hC, ← pC]
          simp only [Matrix.mul_assoc]
        have e2 : (2 * s) • (P * mm Γ * (s • (mm Γ * Q))) = P * ((2 * s ^ 2) • mm Γ) * Q := by
          have : P * mm Γ * (mm Γ * Q) = P * mm Γ * Q := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mm Γ), m2 hG, Matrix.mul_assoc]
          rw [Matrix.mul_smul, this, smul_smul, Matrix.mul_smul, Matrix.smul_mul]; congr 1; ring
        have e3 : P * ((2 * s ^ 2) • mm Γ) - P * (C * mm Γ) = 0 := by
          have : P * ((2 * s ^ 2) • mm Γ) - P * (C * mm Γ) = P * (((2 * s ^ 2) • 1 - C) * mm Γ) := by
            simp only [sub_mul, mul_sub, Matrix.smul_mul, one_mul]
          rw [this, a8, ← Matrix.mul_assoc, PT, Matrix.zero_mul]
        rw [smul_add, e1, e2, neg_add_eq_sub, ← Matrix.sub_mul, e3, Matrix.zero_mul]
    · have e1 : P * (pp Γ * Q) * (Q' * (pp Γ * P)) = s ^ 8 • P := by
        calc _ = P * (pp Γ * (Q * Q') * pp Γ) * P := by simp only [Matrix.mul_assoc]
          _ = s ^ 6 • (P * pp Γ * P) := by
            rw [hQQ, Matrix.mul_smul, mul_one, Matrix.smul_mul, p2 hG, Matrix.mul_smul, Matrix.smul_mul]
          _ = _ := by rw [a5, smul_smul]; congr 1; ring
      have e2 : P * mm Γ * (mm Γ * P) = (1 - s ^ 2) • P := by
        calc _ = P * (mm Γ * mm Γ) * P := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [m2 hG, a6]
      rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, e1, e2, hδ]; module
end

end

section
section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma eY : (fromBlocks 1 0 0 (-1) : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ) * fromBlocks 1 0 0 (-1) = 1 := by
  rw [fromBlocks_multiply, ← fromBlocks_one]; simp

/-- Pointwise data on the doubled space. -/
lemma ydata (s : ℝ) (γ x : Matrix κ κ ℝ) (hG : γ * γ = 1) (hx : x * γ = -(γ * x))
    (hxx : x * x = (4 * s ^ 2 * (1 - s ^ 2)) • 1) :
    let e := pp (x + (2 * s ^ 2 - 1) • γ)
    let ε : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fromBlocks 1 0 0 (-1)
    let E : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fromBlocks e 0 0 (mm γ)
    let h : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fromBlocks 0 (e * mm γ) (mm γ * e) 0
    let q : Matrix κ (κ ⊕ κ) ℝ := fromCols (pp γ * e) (s • mm γ)
    let q' : Matrix (κ ⊕ κ) κ ℝ := fromRows (e * pp γ) (s • mm γ)
    e * e = e ∧ E * E = E ∧ ε * E = E * ε ∧ h * E = h ∧ E * h = h ∧ ε * h = -(h * ε) ∧ h * h = (1 - s ^ 2) • E ∧
    q * E = q ∧ E * q' = q' ∧ γ * q = q * ε ∧ ε * q' = q' * γ ∧ q * q' = s ^ 2 • 1 ∧ q' * q = s ^ 2 • E ∧
    (2 * s) • (q * h) = x * q ∧ (2 * s) • (h * q') = q' * x := by
  obtain ⟨PP, a1, a2, a3, a4, a5, a6, a7, a8, TT⟩ := sand s γ x hG hx hxx
  intro e ε E h q q'
  change e * e = e at PP
  change pp γ * e * pp γ = _ at a1
  change mm γ * e * mm γ = _ at a2
  change pp γ * e * mm γ = _ at a3
  change mm γ * e * pp γ = _ at a4
  change e * pp γ * e = _ at a5
  change e * mm γ * e = _ at a6
  have ff := m2 hG
  have pC : pp γ * x = x * mm γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, hx, one_mul, mul_one]; module
  have mC : mm γ * x = x * pp γ := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, hx, one_mul, mul_one]; module
  have TP : (1 - (x + (2 * s ^ 2 - 1) • γ)) * e = 0 := by
    have : 1 - (x + (2 * s ^ 2 - 1) • γ) = (2 : ℝ) • mm (x + (2 * s ^ 2 - 1) • γ) := by simp only [mm]; module
    rw [this, smul_mul_assoc, mp0 TT, smul_zero]
  have PT : e * (1 - (x + (2 * s ^ 2 - 1) • γ)) = 0 := by
    have : 1 - (x + (2 * s ^ 2 - 1) • γ) = (2 : ℝ) • mm (x + (2 * s ^ 2 - 1) • γ) := by simp only [mm]; module
    rw [this, mul_smul_comm, pm0 TT, smul_zero]
  refine ⟨PP, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [E, fromBlocks_multiply, PP, ff, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  · simp only [E, ε, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, neg_zero]
  · simp only [E, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_assoc, PP, ff]
  · simp only [E, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc, PP, ff]
  · simp only [ε, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
      Matrix.neg_mul, Matrix.mul_one, Matrix.one_mul, fromBlocks_neg, neg_neg, neg_zero]
  · simp only [E, h, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, fromBlocks_smul, smul_zero]
    congr 1
    · rw [← a6, Matrix.mul_assoc, ← Matrix.mul_assoc (mm γ), ff, ← Matrix.mul_assoc]
    · rw [← a2, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
  · simp only [E, q, fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_assoc, PP, ff,
      Matrix.smul_mul]
  · simp only [E, q', fromBlocks_mul_fromRows, Matrix.zero_mul, add_zero, zero_add, ← Matrix.mul_assoc, PP, ff,
      Matrix.mul_smul, smul_zero]
  · simp only [ε, q, fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_neg,
      Matrix.mul_one, Matrix.mul_smul, gm hG, ← Matrix.mul_assoc, gp hG, smul_neg]
  · simp only [ε, q', fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.neg_mul,
      Matrix.one_mul, Matrix.smul_mul, mg hG, Matrix.mul_assoc, pg hG, smul_neg]
  · have e1 : pp γ * e * (e * pp γ) = s ^ 2 • pp γ := by
      rw [← a1, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
    simp only [q, q', fromCols_mul_fromRows, e1, Matrix.smul_mul, Matrix.mul_smul, ff, smul_smul]
    rw [← pm γ]; module
  · have e1 : e * pp γ * (pp γ * e) = s ^ 2 • e := by
      rw [← a5, Matrix.mul_assoc, ← Matrix.mul_assoc (pp γ), p2 hG, ← Matrix.mul_assoc]
    have e2 : e * pp γ * mm γ = 0 := by rw [Matrix.mul_assoc, pm0 hG, Matrix.mul_zero]
    have e3 : mm γ * (pp γ * e) = 0 := by rw [← Matrix.mul_assoc, mp0 hG, Matrix.zero_mul]
    simp only [q, q', E, fromRows_mul_fromCols, e1, e2, e3, Matrix.smul_mul, Matrix.mul_smul, ff, smul_smul, smul_zero,
      fromBlocks_smul, pow_two]
  · have e1 : x * (pp γ * e) = (2 * s ^ 2) • (mm γ * e) := by
      have : mm γ * ((2 * s ^ 2) • 1 - x) * e = 0 := by rw [a7, Matrix.mul_assoc, TP, Matrix.mul_zero]
      rw [mul_sub, sub_mul, mul_smul_comm, mul_one, mC, smul_mul_assoc, sub_eq_zero] at this
      rw [this, Matrix.mul_assoc]
    have e2 : pp γ * e * (e * mm γ) = (1 / 2 : ℝ) • (x * mm γ) := by
      rw [← a3, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
    have e3 : mm γ * (mm γ * e) = mm γ * e := by rw [← Matrix.mul_assoc, ff]
    simp only [q, h, fromCols_mul_fromBlocks, mul_fromCols, Matrix.mul_zero, add_zero, zero_add, e1, e2, e3,
      Matrix.smul_mul, Matrix.mul_smul]
    ext i (j | j)
    · simp only [Matrix.smul_apply, fromCols_apply_inl, smul_eq_mul]; ring
    · simp only [Matrix.smul_apply, fromCols_apply_inr, smul_eq_mul]; ring
  · have e1 : e * pp γ * x = (2 * s ^ 2) • (e * mm γ) := by
      have : e * (((2 * s ^ 2) • 1 - x) * mm γ) = 0 := by rw [a8, ← Matrix.mul_assoc, PT, Matrix.zero_mul]
      rw [sub_mul, mul_sub, smul_mul_assoc, one_mul, ← pC, mul_smul_comm, sub_eq_zero] at this
      rw [this, Matrix.mul_assoc]
    have e2 : mm γ * e * (e * pp γ) = (1 / 2 : ℝ) • (mm γ * x) := by
      rw [← a4, Matrix.mul_assoc, ← Matrix.mul_assoc e, PP, ← Matrix.mul_assoc]
    have e3 : e * mm γ * mm γ = e * mm γ := by rw [Matrix.mul_assoc, ff]
    simp only [q', h, fromBlocks_mul_fromRows, fromRows_mul, Matrix.zero_mul, add_zero, zero_add, e1, e2, e3,
      Matrix.smul_mul, Matrix.mul_smul, smul_zero]
    ext (i | i) j
    · simp only [Matrix.smul_apply, fromRows_apply_inl, smul_eq_mul]; ring
    · simp only [Matrix.smul_apply, fromRows_apply_inr, smul_eq_mul]; ring
end

section
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- Even and odd part of the third tensor power. -/
def evp (A B : Matrix ι ι ℝ) : Matrix (ι × ι × ι) (ι × ι × ι) ℝ := t3 A A A + (t3 A B B + t3 B B A + t3 B A B)
/-- The odd operator on the third tensor power. -/
noncomputable def DD (r : ℝ) (ε E h : Matrix ι ι ℝ) : Matrix (ι × ι × ι) (ι × ι × ι) ℝ :=
  r • ((ct ε 0 h + ct ε 1 h + ct ε 2 h) * t3 E E E)
noncomputable def CC (r : ℝ) (γ x : Matrix κ κ ℝ) : Matrix (κ × κ × κ) (κ × κ × κ) ℝ :=
  r • (ct γ 0 x + ct γ 1 x + ct γ 2 x)

lemma ev_eq (ε A B : Matrix ι ι ℝ) (h1 : ε * A = A) (h2 : ε * B = -B) :
    evp A B = pp (t3 ε ε ε) * t3 (A + B) (A + B) (A + B) ∧ evp B A = mm (t3 ε ε ε) * t3 (A + B) (A + B) (A + B) := by
  have h3 : ε * (A + B) = A + -B := by rw [mul_add, h1, h2]
  constructor
  · simp only [pp, smul_mul_assoc, add_mul, one_mul, t3_mul, h3]
    simp only [evp, t3_add1, t3_add2, t3_add3, t3_ng1, t3_ng2, t3_ng3]; module
  · simp only [mm, smul_mul_assoc, sub_mul, one_mul, t3_mul, h3]
    simp only [evp, t3_add1, t3_add2, t3_add3, t3_ng1, t3_ng2, t3_ng3]; module

/-- All hypotheses of `big` for the third tensor power. -/
lemma cubedata (s r : ℝ) (hr : r * r = 1 / 3) (γ x : Matrix κ κ ℝ) (ε A B h : Matrix ι ι ℝ) (q : Matrix κ ι ℝ)
    (q' : Matrix ι κ ℝ) (hG : γ * γ = 1) (hx : γ * x = -(x * γ)) (hxx : x * x = (4 * s ^ 2 * (1 - s ^ 2)) • 1)
    (hε : ε * ε = 1) (h1 : ε * A = A) (h2 : ε * B = -B)
    (EE : (A + B) * (A + B) = A + B) (εE : ε * (A + B) = (A + B) * ε) (hE : h * (A + B) = h) (Eh : (A + B) * h = h)
    (εh : ε * h = -(h * ε)) (hh : h * h = (1 - s ^ 2) • (A + B)) (qE : q * (A + B) = q) (Eq' : (A + B) * q' = q')
    (γq : γ * q = q * ε) (εq : ε * q' = q' * γ) (qq : q * q' = s ^ 2 • 1) (q'q : q' * q = s ^ 2 • (A + B))
    (qh : (2 * s) • (q * h) = x * q) (hq : (2 * s) • (h * q') = q' * x) :
    let D := DD r ε (A + B) h
    let Q := t3 q q q
    let Q' := t3 q' q' q'
    let Ep := evp A B
    let Em := evp B A
    let Γ := t3 γ γ γ
    let C := CC r γ x
    Γ * Γ = 1 ∧ C * Γ = -(Γ * C) ∧ C * C = (4 * s ^ 2 * (1 - s ^ 2)) • 1 ∧
    D * D = (1 - s ^ 2) • (Ep + Em) ∧ D * Ep = Em * D ∧ D * Em = Ep * D ∧
    Ep * Ep = Ep ∧ Em * Em = Em ∧ Ep * Em = 0 ∧ Em * Ep = 0 ∧
    Q * Q' = (s ^ 6) • 1 ∧ Q' * Q = (s ^ 6) • (Ep + Em) ∧
    Q * Ep = pp Γ * Q ∧ Q * Em = mm Γ * Q ∧ Ep * Q' = Q' * pp Γ ∧ Em * Q' = Q' * mm Γ ∧
    (2 * s) • (Q * D) = C * Q ∧ (2 * s) • (D * Q') = Q' * C := by
  obtain ⟨ep, em⟩ := ev_eq ε A B h1 h2
  intro D Q Q' Ep Em Γ C
  change Ep = _ at ep
  change Em = _ at em
  have hD : D = r • ((ct ε 0 h + ct ε 1 h + ct ε 2 h) * t3 (A + B) (A + B) (A + B)) := rfl
  generalize A + B = E at *
  have GG : Γ * Γ = 1 := by simp only [Γ, t3_mul, hG, t3_one]
  have ee : t3 ε ε ε * t3 ε ε ε = 1 := by simp only [t3_mul, hε, t3_one]
  have WW : t3 E E E * t3 E E E = t3 E E E := by simp only [t3_mul, EE]
  have eW : t3 ε ε ε * t3 E E E = t3 E E E * t3 ε ε ε := by simp only [t3_mul, εE]
  have pW : pp (t3 ε ε ε) * t3 E E E = t3 E E E * pp (t3 ε ε ε) := by
    simp only [pp, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, eW]
  have mW : mm (t3 ε ε ε) * t3 E E E = t3 E E E * mm (t3 ε ε ε) := by
    simp only [mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, eW]
  let D0 := ct ε 0 h + ct ε 1 h + ct ε 2 h
  have DW : D0 * t3 E E E = t3 E E E * D0 := by
    simp only [D0, ct, add_mul, mul_add, t3_mul, one_mul, mul_one, hE, Eh, εE]
  have De : D0 * t3 ε ε ε = -(t3 ε ε ε * D0) := by
    simp only [D0, add_mul, mul_add, ct_G hε _ _ εh]; abel
  have Dp : D0 * pp (t3 ε ε ε) = mm (t3 ε ε ε) * D0 := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, De, one_mul, mul_one]; module
  have Dm : D0 * mm (t3 ε ε ε) = pp (t3 ε ε ε) * D0 := by
    simp only [pp, mm, smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, De, one_mul, mul_one]; module
  have hD' : D = r • (t3 E E E * D0) := by rw [hD, ← DW]
  have sum : Ep + Em = t3 E E E := by rw [ep, em, ← add_mul, pm, one_mul]
  have QW : Q * t3 E E E = Q := by simp only [Q, t3_mul, qE]
  have WQ : t3 E E E * Q' = Q' := by simp only [Q', t3_mul, Eq']
  have Qe : Q * t3 ε ε ε = Γ * Q := by simp only [Q, Γ, t3_mul, γq]
  have eQ : t3 ε ε ε * Q' = Q' * Γ := by simp only [Q', Γ, t3_mul, εq]
  have Qp : Q * pp (t3 ε ε ε) = pp Γ * Q := by
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, Qe]
  have Qm : Q * mm (t3 ε ε ε) = mm Γ * Q := by
    simp only [mm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Qe]
  have pQ : pp (t3 ε ε ε) * Q' = Q' * pp Γ := by
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one, eQ]
  have mQ : mm (t3 ε ε ε) * Q' = Q' * mm Γ := by
    simp only [mm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, eQ]
  refine ⟨GG, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [C, CC, Γ, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, ct_G hG _ _ hx]; module
  · simp only [C, CC]
    rw [smul_mul_smul_comm, hr, ct_sq hG x hx, hxx]
    simp only [t3_sm1, t3_sm2, t3_sm3, t3_one]; module
  · have e1 : D0 * D0 * t3 E E E = (3 * (1 - s ^ 2)) • t3 E E E := by
      have : D0 * D0 = _ := ct_sq hε h εh
      rw [this, hh]
      simp only [t3_sm1, t3_sm2, t3_sm3, add_mul, smul_mul_assoc, t3_mul, EE, one_mul]; module
    rw [sum]
    calc D * D = (r * r) • (D0 * D0 * t3 E E E) := by
          rw [hD, smul_mul_smul_comm]; congr 1
          calc _ = D0 * (t3 E E E * D0) * t3 E E E := by simp only [Matrix.mul_assoc, D0]
            _ = D0 * D0 * (t3 E E E * t3 E E E) := by rw [← DW]; simp only [Matrix.mul_assoc]
            _ = _ := by rw [WW]
      _ = _ := by rw [e1, hr, smul_smul]; congr 1; ring
  · rw [ep, em, hD, smul_mul_assoc, mul_smul_comm]; congr 1
    calc _ = D0 * (t3 E E E * (pp (t3 ε ε ε) * t3 E E E)) := by simp only [Matrix.mul_assoc, D0]
      _ = D0 * pp (t3 ε ε ε) * (t3 E E E * t3 E E E) := by rw [← Matrix.mul_assoc (t3 E E E), ← pW]; simp only [Matrix.mul_assoc]
      _ = mm (t3 ε ε ε) * (D0 * t3 E E E) * t3 E E E := by rw [Dp]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [DW]; simp only [Matrix.mul_assoc]; rw [← DW]
  · rw [ep, em, hD, smul_mul_assoc, mul_smul_comm]; congr 1
    calc _ = D0 * (t3 E E E * (mm (t3 ε ε ε) * t3 E E E)) := by simp only [Matrix.mul_assoc, D0]
      _ = D0 * mm (t3 ε ε ε) * (t3 E E E * t3 E E E) := by rw [← Matrix.mul_assoc (t3 E E E), ← mW]; simp only [Matrix.mul_assoc]
      _ = pp (t3 ε ε ε) * (D0 * t3 E E E) * t3 E E E := by rw [Dm]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [DW]; simp only [Matrix.mul_assoc]; rw [← DW]
  · rw [ep, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← pW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, p2 ee]
  · rw [em, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← mW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, m2 ee]
  · rw [ep, em, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← mW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, pm0 ee,
      Matrix.zero_mul]
  · rw [ep, em, Matrix.mul_assoc, ← Matrix.mul_assoc (t3 E E E), ← pW, Matrix.mul_assoc, WW, ← Matrix.mul_assoc, mp0 ee,
      Matrix.zero_mul]
  · simp only [Q, Q', t3_mul, qq, t3_sm1, t3_sm2, t3_sm3, t3_one, smul_smul]; congr 1; ring
  · rw [sum]; simp only [Q, Q', t3_mul, q'q, t3_sm1, t3_sm2, t3_sm3, t3_one, smul_smul]; congr 1; ring
  · rw [ep, ← Matrix.mul_assoc, Qp, Matrix.mul_assoc, QW]
  · rw [em, ← Matrix.mul_assoc, Qm, Matrix.mul_assoc, QW]
  · rw [ep, Matrix.mul_assoc, WQ, pQ]
  · rw [em, Matrix.mul_assoc, WQ, mQ]
  · have e1 : (2 * s) • (Q * D0) = (ct γ 0 x + ct γ 1 x + ct γ 2 x) * Q := by
      simp only [Q, D0, ct, Matrix.mul_add, Matrix.add_mul, t3_mul, Matrix.mul_one, Matrix.one_mul, smul_add,
        ← t3_sm1, ← γq, ← qh]
      simp only [t3_sm1, t3_sm2, t3_sm3]
    rw [hD', Matrix.mul_smul, ← Matrix.mul_assoc, QW, smul_comm, e1]
    simp only [C, CC, Matrix.smul_mul]
  · have e1 : (2 * s) • (D0 * Q') = Q' * (ct γ 0 x + ct γ 1 x + ct γ 2 x) := by
      simp only [Q', D0, ct, Matrix.mul_add, Matrix.add_mul, t3_mul, Matrix.mul_one, Matrix.one_mul, smul_add,
        ← εq, ← hq]
      simp only [t3_sm1, t3_sm2, t3_sm3]
    rw [hD, Matrix.smul_mul, Matrix.mul_assoc, WQ, smul_comm, e1]
    simp only [C, CC, Matrix.mul_smul]
end

end

section
/-- Eigenprojection of a matrix of order three. -/
noncomputable def ex {κ : Type} [Fintype κ] [DecidableEq κ] (x : ℝ) (R : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  (1 / 3 : ℝ) • (1 + x • R + x ^ 2 • (R * R))

section
variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

lemma ex_R (x : ℝ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℝ) (hR : R * R * R = 1) : ex x R * R = x ^ 2 • ex x R := by
  have h6 : x ^ 2 * ((1 / 3) * x) = 1 / 3 := by linear_combination (1 / 3) * hx
  have h7 : x ^ 2 * ((1 / 3) * x ^ 2) = (1 / 3) * x := by linear_combination (1 / 3) * x * hx
  simp only [ex, smul_mul_assoc, add_mul, one_mul, hR, smul_add, smul_smul, h6, h7]
  module

lemma ex_idem (x : ℝ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℝ) (hR : R * R * R = 1) : ex x R * ex x R = ex x R := by
  have h1 := ex_R x hx R hR
  have h4 : x * x ^ 2 = 1 := by rw [← hx]; ring
  have h5 : x ^ 2 * x ^ 2 * x ^ 2 = 1 := by linear_combination (x ^ 3 + 1) * hx
  have h : ex x R * ((1 / 3 : ℝ) • (1 + x • R + x ^ 2 • (R * R))) = ex x R := by
    rw [mul_smul_comm, mul_add, mul_add, mul_one, mul_smul_comm, mul_smul_comm, ← Matrix.mul_assoc, h1, smul_mul_assoc, h1,
      smul_smul, smul_smul, smul_smul, h4, h5]
    module
  exact h

lemma ex_comm (x : ℝ) (A : Matrix κ μ ℝ) (R : Matrix κ κ ℝ) (R' : Matrix μ μ ℝ) (h : R * A = A * R') :
    ex x R * A = A * ex x R' := by
  have h2 : R * R * A = A * (R' * R') := by rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  simp only [ex, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, h2, Matrix.one_mul, Matrix.mul_one]
end

/-- Idempotents of the group algebra of S3: the invariants of the rotation, and the two dimensional part. -/
noncomputable def prj {κ : Type} [Fintype κ] [DecidableEq κ] (z : Bool) (R T : Matrix κ κ ℝ) : Matrix κ κ ℝ :=
  match z with
  | true => ex 1 R
  | false => ((1 / 2 : ℝ) • (1 + T)) * (1 - ex 1 R)

/-- Relations of S3. -/
def S3 {κ : Type} [Fintype κ] [DecidableEq κ] (R T : Matrix κ κ ℝ) : Prop :=
  R * R * R = 1 ∧ T * T = 1 ∧ T * R = R * R * T

section
variable {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

lemma ex_T (R T : Matrix κ κ ℝ) (h : S3 R T) : ex 1 R * T = T * ex 1 R := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : T * (R * R) = R * T := by
    calc _ = (T * R) * R := by rw [Matrix.mul_assoc]
      _ = R * R * T * R := by rw [h3]
      _ = R * R * (T * R) := by rw [Matrix.mul_assoc]
      _ = R * R * R * R * T := by rw [h3]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.one_mul]
  simp only [ex, one_pow, one_smul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, h4, h3]
  congr 1; abel

lemma prj_idem (z : Bool) (R T : Matrix κ κ ℝ) (h : S3 R T) : prj z R T * prj z R T = prj z R T := by
  have e1 := ex_idem 1 (one_pow 3) R h.1
  cases z
  · have e2 := ex_T R T h
    have h2 := h.2.1
    simp only [prj]
    generalize ex 1 R = P at *
    have a1 : ((1 / 2 : ℝ) • (1 + T)) * ((1 / 2 : ℝ) • (1 + T)) = (1 / 2 : ℝ) • (1 + T) := by
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h2, one_mul, one_mul, mul_one]; module
    have a2 : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, e1, one_mul, one_mul, mul_one]; abel
    have a3 : (1 - P) * ((1 / 2 : ℝ) • (1 + T)) = ((1 / 2 : ℝ) • (1 + T)) * (1 - P) := by
      simp only [mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, mul_add, add_mul, one_mul, mul_one, e2]; module
    calc _ = ((1 / 2 : ℝ) • (1 + T)) * ((1 - P) * ((1 / 2 : ℝ) • (1 + T))) * (1 - P) := by simp only [Matrix.mul_assoc]
      _ = (((1 / 2 : ℝ) • (1 + T)) * ((1 / 2 : ℝ) • (1 + T))) * ((1 - P) * (1 - P)) := by rw [a3]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [a1, a2]
  · exact e1

lemma prj_comm (z : Bool) (A : Matrix κ μ ℝ) (R T : Matrix κ κ ℝ) (R' T' : Matrix μ μ ℝ) (h : R * A = A * R')
    (h' : T * A = A * T') : prj z R T * A = A * prj z R' T' := by
  have e1 := ex_comm 1 A R R' h
  cases z
  · simp only [prj]
    rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, e1]
    have e2 : A - A * ex 1 R' = A * (1 - ex 1 R') := by rw [Matrix.mul_sub, Matrix.mul_one]
    rw [e2, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    congr 1
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h', Matrix.one_mul, Matrix.mul_one]
  · exact e1

lemma prj_eq (z : Bool) (C R T R' T' : Matrix κ κ ℝ) (h1 : C * R = C * R') (h2 : C * T = C * T')
    (h3 : R' * C = C * R') (h4 : T' * C = C * T') : C * prj z R T = C * prj z R' T' := by
  have h5 : C * (R * R) = C * (R' * R') := by
    rw [← Matrix.mul_assoc, h1, ← h3, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, h3, Matrix.mul_assoc]
  have e1 : C * ex 1 R = C * ex 1 R' := by simp only [ex, mul_smul_comm, mul_add, h1, h5]
  cases z
  · simp only [prj]
    have e2 : ((1 / 2 : ℝ) • (1 + T')) * C = C * ((1 / 2 : ℝ) • (1 + T')) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h4, Matrix.one_mul, Matrix.mul_one]
    have e3 : C * ((1 / 2 : ℝ) • (1 + T)) = C * ((1 / 2 : ℝ) • (1 + T')) := by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, h2]
    have e4 : C * (1 - ex 1 R) = C * (1 - ex 1 R') := by rw [mul_sub, mul_sub, e1]
    rw [← Matrix.mul_assoc, e3, ← e2, Matrix.mul_assoc, e4, ← Matrix.mul_assoc, e2, Matrix.mul_assoc]
  · exact e1

lemma prj_blk (z : Bool) (R T : Matrix κ κ ℝ) (R' T' : Matrix μ μ ℝ) :
    prj z (fromBlocks R 0 0 R') (fromBlocks T 0 0 T') = fromBlocks (prj z R T) 0 0 (prj z R' T') := by
  have e1 : ex 1 (fromBlocks R 0 0 R') = fromBlocks (ex 1 R) 0 0 (ex 1 R') := by
    simp only [ex, fromBlocks_multiply, fromBlocks_smul, ← fromBlocks_one, fromBlocks_add]; simp
  cases z
  · simp only [prj, e1]
    rw [← fromBlocks_one, fromBlocks_add, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add, fromBlocks_multiply]
    simp [sub_eq_add_neg]
  · exact e1

lemma S3_blk (R T : Matrix κ κ ℝ) (R' T' : Matrix μ μ ℝ) (h : S3 R T) (h' : S3 R' T') :
    S3 (fromBlocks R 0 0 R') (fromBlocks T 0 0 T') := by
  refine ⟨?_, ?_, ?_⟩ <;> simp only [fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  · rw [h.1, h'.1, fromBlocks_one]
  · rw [h.2.1, h'.2.1, fromBlocks_one]
  · rw [h.2.2, h'.2.2]
end

section
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]

/-- An induced C3-bundle has the class of its base in each eigenbundle. -/
lemma ind_iso (x : ℝ) (hx : x ^ 3 = 1) (R : Matrix κ κ ℝ) (hR : R * R * R = 1) (F I : X → Matrix κ κ ℝ)
    (hF : Continuous F) (hi : (∀ c, F c * F c = F c)) (h1 : ∀ c, F c * R * F c = 0) (h2 : ∀ c, F c * (R * R) * F c = 0)
    (hI : ∀ c, I c = F c + R * F c * (R * R) + R * R * F c * R) :
    (∃ (u : X → Matrix κ κ ℝ) (v : X → Matrix κ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((I c * ex x R))) ∧ ∀ c, v c * u c = F c) := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r = 3 := ⟨√3, Real.mul_self_sqrt (by norm_num)⟩
  have eR := ex_R x hx R hR
  have eRR : ex x R * (R * R) = x • ex x R := by
    rw [← Matrix.mul_assoc, eR, smul_mul_assoc, eR, smul_smul]; congr 1; linear_combination x * hx
  have hR' : R * (R * R) = 1 := by rw [← Matrix.mul_assoc, hR]
  refine ⟨fun c => r • (ex x R * F c), fun c => r • (F c * ex x R), (continuous_const.matrix_mul hF).const_smul r,
    (hF.matrix_mul continuous_const).const_smul r, fun c => ?_, fun c => ?_⟩
  · beta_reduce
    have c1 : I c * R = R * I c := by
      rw [hI]
      simp only [add_mul, mul_add, Matrix.mul_assoc]
      have e1 : R * (R * R) = 1 := hR'
      have e2 : R * (R * (R * (F c * R))) = F c * R := by
        rw [← Matrix.mul_assoc R R, ← Matrix.mul_assoc, hR, Matrix.one_mul]
      rw [e1, e2, mul_one]; abel
    have c2 : I c * ex x R = ex x R * I c := (ex_comm x (I c) R R c1.symm).symm
    have e3 : ex x R * F c * ex x R = (1 / 3 : ℝ) • (ex x R * I c) := by
      have : ex x R * I c = ex x R * F c + x ^ 2 • (ex x R * F c * (R * R)) + x • (ex x R * F c * R) := by
        rw [hI, mul_add, mul_add]
        congr 1
        · congr 1
          rw [Matrix.mul_assoc R, ← Matrix.mul_assoc, eR, smul_mul_assoc, Matrix.mul_assoc]
        · rw [Matrix.mul_assoc (R * R), ← Matrix.mul_assoc, eRR, smul_mul_assoc, Matrix.mul_assoc]
      rw [this]
      nth_rw 2 [ex]
      simp only [mul_smul_comm, mul_add, mul_one]; module
    rw [c2, smul_mul_smul_comm, hr]
    have : ex x R * F c * (F c * ex x R) = ex x R * F c * ex x R := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (F c), hi, Matrix.mul_assoc]
    rw [this, e3, smul_smul]; norm_num
  · beta_reduce
    have : F c * ex x R * (ex x R * F c) = (1 / 3 : ℝ) • F c := by
      calc _ = F c * (ex x R * ex x R) * F c := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [ex_idem x hx R hR]
          simp only [ex, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, h1, h2, hi]; module
    rw [smul_mul_smul_comm, hr, this, smul_smul]; norm_num

/-- An induced S3-bundle has the class of its base in the two dimensional part. -/
lemma ind_iso_w (R T : Matrix κ κ ℝ) (hs : S3 R T) (F I : X → Matrix κ κ ℝ)
    (hF : Continuous F) (hi : (∀ c, F c * F c = F c)) (h1 : ∀ c, F c * R * F c = 0) (h2 : ∀ c, F c * (R * R) * F c = 0)
    (hI : ∀ c, I c = F c + R * F c * (R * R) + R * R * F c * R) (hT : ∀ c, R * T * F c = F c * (R * T)) :
    (∃ (u : X → Matrix κ κ ℝ) (v : X → Matrix κ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((I c * prj false R T))) ∧ ∀ c, v c * u c = F c) := by
  have ee := prj_idem false R T hs
  have cR : ∀ c, R * I c = I c * R := by
    intro c
    have e1 : R * (R * R) = 1 := by rw [← Matrix.mul_assoc, hs.1]
    have e2 : R * (R * (R * (F c * R))) = F c * R := by
      rw [← Matrix.mul_assoc R R, ← Matrix.mul_assoc, hs.1, Matrix.one_mul]
    rw [hI]
    simp only [add_mul, mul_add, Matrix.mul_assoc]
    rw [e1, e2, mul_one]; abel
  obtain ⟨r3, t2, tr⟩ := hs
  have r3' : R * (R * R) = 1 := by rw [← Matrix.mul_assoc, r3]
  have rl : ∀ A : Matrix κ κ ℝ, R * (R * (R * A)) = A := fun A => by
    rw [← Matrix.mul_assoc R R, ← Matrix.mul_assoc, r3, Matrix.one_mul]
  have tl : ∀ A : Matrix κ κ ℝ, T * (T * A) = A := fun A => by rw [← Matrix.mul_assoc, t2, Matrix.one_mul]
  have trl : ∀ A : Matrix κ κ ℝ, T * (R * A) = R * (R * (T * A)) := fun A => by
    rw [← Matrix.mul_assoc, tr]; simp only [Matrix.mul_assoc]
  have tr' : T * R = R * (R * T) := by rw [tr, Matrix.mul_assoc]
  have hT' : ∀ c, F c * (R * T) = R * (T * F c) := fun c => by rw [← hT, Matrix.mul_assoc]
  have hTl : ∀ c (A : Matrix κ κ ℝ), F c * (R * (T * A)) = R * (T * (F c * A)) := fun c A => by
    calc _ = F c * (R * T) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hT']; simp only [Matrix.mul_assoc]
  have i1 : ∀ c, F c * F c = F c := hi
  have i1' : ∀ c (A : Matrix κ κ ℝ), F c * (F c * A) = F c * A := fun c A => by rw [← Matrix.mul_assoc, i1]
  have h1' : ∀ c, F c * (R * F c) = 0 := fun c => by rw [← Matrix.mul_assoc, h1]
  have h2' : ∀ c, F c * (R * (R * F c)) = 0 := fun c => by rw [← h2 c]; simp only [Matrix.mul_assoc]
  have h1'' : ∀ c (A : Matrix κ κ ℝ), F c * (R * (F c * A)) = 0 := fun c A => by
    rw [← Matrix.mul_assoc R, ← Matrix.mul_assoc, h1', Matrix.zero_mul]
  have h2'' : ∀ c (A : Matrix κ κ ℝ), F c * (R * (R * (F c * A))) = 0 := fun c A => by
    rw [← Matrix.mul_assoc R (F c), ← Matrix.mul_assoc R, ← Matrix.mul_assoc, h2', Matrix.zero_mul]
  -- values of F W F for the six elements W
  have w1 : ∀ c, F c * (T * F c) = 0 := fun c => by
    have : T * F c = R * (R * (F c * (R * T))) := by rw [hT', rl]
    rw [this, h2'']
  have w2 : ∀ c, F c * (R * (R * (T * F c))) = 0 := fun c => by
    have : R * (R * (T * F c)) = R * (F c * (R * T)) := by rw [hT']
    rw [this, h1'']
  have Eex : prj false R T = (1 / 6 : ℝ) • ((2 : ℝ) • 1 - R - R * R + (2 : ℝ) • T - R * (R * T) - R * T) := by
    simp only [prj, ex, one_pow, one_smul, smul_mul_assoc, mul_sub, mul_smul_comm, mul_add, add_mul, mul_one, one_mul, tr',
      trl, rl]
    module
  have T0 : T * prj false R T = prj false R T := by
    rw [Eex]; simp only [mul_smul_comm, mul_add, mul_sub, mul_one, tr', trl, rl, t2]; module
  have T1 : prj false R T * T = prj false R T := by
    rw [Eex]; simp only [smul_mul_assoc, add_mul, sub_mul, one_mul, Matrix.mul_assoc, t2, mul_one]; module
  have R0 : prj false R T + R * prj false R T + R * (R * prj false R T) = 0 := by
    rw [Eex]; simp only [mul_smul_comm, mul_add, mul_sub, mul_one, rl, r3']; module
  have R1 : prj false R T + prj false R T * R + prj false R T * (R * R) = 0 := by
    rw [Eex]; simp only [smul_mul_assoc, add_mul, sub_mul, one_mul, Matrix.mul_assoc, tr', trl, rl, r3', mul_one]; module
  have hFE : ∀ c, F c * (prj false R T * F c) = (1 / 6 : ℝ) • ((2 : ℝ) • F c - R * (T * F c)) := by
    intro c
    rw [Eex]
    simp only [smul_mul_assoc, mul_smul_comm, sub_mul, add_mul, mul_sub, mul_add, one_mul, Matrix.mul_assoc, i1, h1', h2', w1, w2,
      hTl]
    module
  have t1 : ∀ c, T * F c = R * (R * (F c * (R * T))) := fun c => by rw [hT', rl]
  have t1' : ∀ c (A : Matrix κ κ ℝ), T * (F c * A) = R * (R * (F c * (R * (T * A)))) := fun c A => by rw [hTl, rl]
  have cT : ∀ c, T * I c = I c * T := by
    intro c
    rw [hI]
    simp only [mul_add, add_mul, Matrix.mul_assoc, trl, t1, t1', tr', rl]
    abel
  have cE : ∀ c, prj false R T * I c = I c * prj false R T := fun c => prj_comm false _ _ _ _ _ (cR c) (cT c)
  clear Eex
  generalize prj false R T = E at *
  have T0' : ∀ A : Matrix κ κ ℝ, E * (T * A) = E * A := fun A => by rw [← Matrix.mul_assoc, T1]
  have T2 : ∀ A : Matrix κ κ ℝ, E * (R * (T * A)) = E * (R * (R * A)) := fun A => by
    rw [← T0' (R * (R * A)), trl, trl, rl]
  have R1' : ∀ A : Matrix κ κ ℝ, E * (R * A) = -(E * A) - E * (R * (R * A)) := fun A => by
    have := congrArg (· * A) R1
    simp only [add_mul, zero_mul, Matrix.mul_assoc] at this
    rw [sub_eq_add_neg, ← sub_eq_zero, ← this]; abel
  have R0' : R * (R * E) = -E - R * E := by
    rw [← sub_eq_zero, ← R0]; abel
  have FRE : ∀ c, F c * (R * E) = R * (T * (F c * E)) := fun c => by rw [← hTl, T0]
  have k1 : ∀ c, E * (F c * (R * E)) = E * (R * (R * (F c * E))) := fun c => by rw [FRE, T2]
  have k2 : ∀ c, E * (R * (R * (F c * (R * E)))) = E * (F c * E) := fun c => by rw [FRE, rl, T0']
  refine ⟨fun c => E * F c * ((4 : ℝ) • 1 + (2 : ℝ) • (R * T)), fun c => F c * E,
    (continuous_const.matrix_mul hF).matrix_mul continuous_const, hF.matrix_mul continuous_const, fun c => ?_, fun c => ?_⟩
  · beta_reduce
    have e1 : I c * E = E * (I c * E) := by rw [← cE, ← Matrix.mul_assoc, ee]
    have e2 : E * (R * (F c * (R * (R * E)))) = E * (F c * E) + E * (R * (R * (F c * E))) + E * (R * (R * (F c * E))) + E * (F c * E) := by
      rw [R1', R0']
      simp only [mul_sub, mul_neg, k1, k2]; abel
    rw [e1, hI]
    simp only [mul_add, add_mul, Matrix.mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, hTl, i1', T2, e2, k2]
    module
  · beta_reduce
    have e1 : F c * E * (E * F c * ((4 : ℝ) • 1 + (2 : ℝ) • (R * T))) =
        F c * (E * F c) * ((4 : ℝ) • 1 + (2 : ℝ) • (R * T)) := by
      calc _ = F c * (E * E) * F c * ((4 : ℝ) • 1 + (2 : ℝ) • (R * T)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [ee]; simp only [Matrix.mul_assoc]
    rw [e1, hFE, ← hT']
    have e3 : R * (T * (R * T)) = 1 := by rw [trl, rl, t2]
    simp only [mul_add, smul_mul_assoc, sub_mul, mul_smul_comm, mul_one, Matrix.mul_assoc, e3]
    module

/-- Sum of two orthogonal idempotents. -/
lemma orth_iso (F G : X → Matrix κ κ ℝ) (hF : Continuous F) (hG : Continuous G) (iF : (∀ c, F c * F c = F c)) (iG : (∀ c, G c * G c = G c))
    (h1 : ∀ c, F c * G c = 0) (h2 : ∀ c, G c * F c = 0) :
    (∃ (u : X → Matrix κ (κ ⊕ κ) ℝ) (v : X → Matrix (κ ⊕ κ) κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((F c + G c))) ∧ ∀ c, v c * u c = (fromBlocks (F c) 0 0 (G c))) := by
  refine ⟨fun c => fromCols (F c) (G c), fun c => fromRows (F c) (G c),
    continuous_matrix fun i j => ?_, continuous_matrix fun i j => ?_, fun c => ?_, fun c => ?_⟩
  · rcases j with j | j
    · exact hF.matrix_elem i j
    · exact hG.matrix_elem i j
  · rcases i with i | i
    · exact hF.matrix_elem i j
    · exact hG.matrix_elem i j
  · beta_reduce; rw [fromCols_mul_fromRows, iF, iG]
  · beta_reduce; rw [fromRows_mul_fromCols, iF, iG, h1, h2]
end

/-- The abstract class monoid, as a predicate on a family of classes. -/
def IsCl (X : Type) [TopologicalSpace X] (M : Type) [AddCommMonoid M]
    (cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℝ) → M) : Prop :=
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℝ)
      (f : X → Matrix μ μ ℝ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      (cl κ e = cl μ f ↔ (∃ (u : X → Matrix κ μ ℝ) (v : X → Matrix μ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c))) ∧
    (∀ (κ μ : Type) [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ] (e : X → Matrix κ κ ℝ)
      (f : X → Matrix μ μ ℝ), Continuous e → (∀ c, e c * e c = e c) → Continuous f → (∀ c, f c * f c = f c) →
      cl (κ ⊕ μ) (fun c => fromBlocks (e c) 0 0 (f c)) = cl κ e + cl μ f)

section
variable {X : Type} [TopologicalSpace X] {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℝ) → M} (H : IsCl X M cl)
    {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
include H

lemma cl_orth (F G : X → Matrix κ κ ℝ) (hF : Continuous F) (hG : Continuous G) (iF : (∀ c, F c * F c = F c)) (iG : (∀ c, G c * G c = G c))
    (h1 : ∀ c, F c * G c = 0) (h2 : ∀ c, G c * F c = 0) :
    cl κ (fun c => F c + G c) = cl κ F + cl κ G := by
  rw [← H.2 κ κ F G hF iF hG iG]
  refine (H.1 _ _ _ _ (hF.add hG) (fun c => ?_) (jcont hF hG) (jid iF iG)).2 (orth_iso F G hF hG iF iG h1 h2)
  change (F c + G c) * (F c + G c) = F c + G c
  rw [add_mul, mul_add, mul_add, iF, iG, h1, h2, add_zero, zero_add]

lemma cl_zero (F : X → Matrix κ κ ℝ) (h : ∀ c, F c = 0) : cl κ F = cl (Fin 0) (fun _ => 1) := by
  refine (H.1 _ _ _ _ (by rw [show F = fun _ => 0 from funext h]; exact continuous_const) (fun c => by rw [h, mul_zero])
    continuous_const (fun _ => one_mul 1)).2 ⟨fun _ => 0, fun _ => 0, continuous_const, continuous_const,
      fun c => by simp [h], fun c => Subsingleton.elim _ _⟩

lemma cl_fin (p q : ℕ) : cl (Fin (p + q)) (fun _ => 1) = cl (Fin p) (fun _ => 1) + cl (Fin q) (fun _ => 1) := by
  rw [← H.2 _ _ _ _ continuous_const (fun _ => one_mul 1) continuous_const (fun _ => one_mul 1)]
  refine (H.1 _ _ _ _ continuous_const (fun _ => one_mul 1) (jcont continuous_const continuous_const)
    (jid (fun _ => one_mul 1) (fun _ => one_mul 1))).2 (jperm continuous_const (fun _ => one_mul 1) finSumFinEquiv
      fun c => ?_)
  rw [fromBlocks_one, submatrix_one_equiv]

/-- A finite orthogonal family. -/
lemma cl_sum {K : Type} [DecidableEq K] (F : K → X → Matrix κ κ ℝ) (hF : ∀ k, Continuous (F k))
    (hi : ∀ k, (∀ c, F k c * F k c = F k c)) (ho : ∀ k l, k ≠ l → ∀ c, F k c * F l c = 0) (s : Finset K) :
    cl κ (fun c => ∑ k ∈ s, F k c) = cl (Fin 0) (fun _ => 1) + ∑ k ∈ s, cl κ (F k) := by
  induction s using Finset.induction_on with
  | empty =>
    have h := cl_fin H 0 0
    simp only [Finset.sum_empty, add_zero]
    exact cl_zero H _ fun _ => rfl
  | insert k s hk ih =>
    have e1 : (fun c => ∑ l ∈ insert k s, F l c) = fun c => F k c + ∑ l ∈ s, F l c := by
      funext c; rw [Finset.sum_insert hk]
    rw [e1, Finset.sum_insert hk, add_left_comm, ← ih]
    refine cl_orth H (F k) (fun c => ∑ l ∈ s, F l c) (hF k) (continuous_finsetSum _ fun l _ => hF l) (hi k) ?_ ?_ ?_
    · intro c
      beta_reduce
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l hl => ?_
      rw [Finset.mul_sum, Finset.sum_eq_single_of_mem l hl fun m _ hm => ho l m hm.symm c, hi]
    · intro c
      beta_reduce
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun l hl => ho k l (fun h => hk (h ▸ hl)) c
    · intro c
      beta_reduce
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun l hl => ho l k (fun h => hk (h ▸ hl)) c

lemma cl_const (E : Matrix κ κ ℝ) (hE : E * E = E) : ∃ n : ℕ, cl κ (fun _ => E) = cl (Fin n) (fun _ => 1) := by
  obtain ⟨n, h⟩ := const_triv (X := X) E hE
  exact ⟨n, (H.1 _ _ _ _ continuous_const (fun _ => hE) continuous_const (fun _ => one_mul 1)).2 h⟩

/-- An idempotent and its complement. -/
lemma cl_compl (F : X → Matrix κ κ ℝ) (hF : Continuous F) (hi : (∀ c, F c * F c = F c)) :
    ∃ G : M, ∃ n : ℕ, cl κ F + G = cl (Fin n) (fun _ => 1) := by
  obtain ⟨n, hn⟩ := cl_const H (1 : Matrix κ κ ℝ) (one_mul 1)
  refine ⟨cl κ (fun c => 1 - F c), n, ?_⟩
  rw [← hn, ← cl_orth H F (fun c => 1 - F c) hF (continuous_const.sub hF) hi]
  · congr 1; funext c; simp
  · intro c; beta_reduce; rw [mul_sub, sub_mul, sub_mul, hi, one_mul, one_mul, mul_one]; abel
  · intro c; beta_reduce; rw [mul_sub, hi, mul_one, sub_self]
  · intro c; beta_reduce; rw [sub_mul, hi, one_mul, sub_self]
end

end

section
/-- Clifford relations for a finite family of matrices. -/
def Cl {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℝ) : Prop :=
  (∀ i, g i * g i = 1) ∧ ∀ i j, i ≠ j → g i * g j = -(g j * g i)

/-- The volume element. -/
def vol {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℝ) : Matrix ν ν ℝ :=
  (List.ofFn g).prod

lemma vol_int {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (z : ℝ) (u : Matrix ν μ ℝ) :
    ∀ (m : ℕ) (g : Fin m → Matrix ν ν ℝ) (d : Fin m → Matrix μ μ ℝ),
    (∀ i, g i * u = z • (u * d i)) → vol g * u = z ^ m • (u * vol d) := by
  intro m
  induction m with
  | zero => intro g d _; simp [vol]
  | succ m ih =>
    intro g d h
    have h1 := ih (fun i => g i.succ) (fun i => d i.succ) fun i => h _
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul, pow_succ,
      Matrix.mul_assoc]


section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma CC_ct (r : ℝ) {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1) (k : Fin 3) (y z : Matrix κ κ ℝ) (hy : γ * y = -(y * γ))
    (hz : γ * z = -(z * γ)) (h : y * z = -(z * y)) : CC r γ y * ct γ k z = -(ct γ k z * CC r γ y) := by
  simp only [CC, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, ct_anti hγ _ k y z hy hz h]; module

lemma CC_anti (r : ℝ) {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1) (y z : Matrix κ κ ℝ) (hy : γ * y = -(y * γ))
    (hz : γ * z = -(z * γ)) (h : y * z = -(z * y)) : CC r γ y * CC r γ z = -(CC r γ z * CC r γ y) := by
  have : CC r γ z = r • (ct γ 0 z + ct γ 1 z + ct γ 2 z) := rfl
  rw [this]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, CC_ct r hγ _ y z hy hz h]; module

lemma prod_ct {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1) (r : ℝ) (k : Fin 3) (y : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) :
    ∀ L : List (Matrix κ κ ℝ), (∀ z ∈ L, γ * z = -(z * γ) ∧ y * z = -(z * y)) →
      (L.map (CC r γ)).prod * ct γ k y = (-1 : ℝ) ^ L.length • (ct γ k y * (L.map (CC r γ)).prod) := by
  intro L
  induction L with
  | nil => intro _; simp
  | cons z L ih =>
    intro h
    have h1 := ih fun z' hz' => h z' (List.mem_cons_of_mem _ hz')
    obtain ⟨h2, h3⟩ := h z List.mem_cons_self
    have h4 : z * y = -(y * z) := by rw [h3, neg_neg]
    rw [List.map_cons, List.prod_cons, Matrix.mul_assoc, h1, mul_smul_comm, ← Matrix.mul_assoc,
      CC_ct r hγ k z y h2 hy h4, List.length_cons, pow_succ, Matrix.neg_mul, Matrix.mul_assoc]
    module

/-- Trace of the volume element twisted by the rotation. -/
lemma trk {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1) (r : ℝ) (R : Matrix (κ × κ × κ) (κ × κ × κ) ℝ) (σ : Fin 3 → Fin 3)
    (hR : ∀ y, γ * y = -(y * γ) → ∀ k, R * ct γ k y = ct γ (σ k) y * R)
    (hσ : ∀ t : Fin 3 → ℝ, (∀ j, t j = t (σ j)) → ∀ j, t j = t 0) :
    ∀ L : List (Matrix κ κ ℝ), L.Pairwise (fun y z => y * z = -(z * y)) → (∀ y ∈ L, γ * y = -(y * γ)) →
    ∀ P : Matrix (κ × κ × κ) (κ × κ × κ) ℝ,
    (∀ y ∈ L, ∀ k, ct γ k y * P = (-1 : ℝ) ^ (L.length + 1) • (P * ct γ k y)) →
    trace (P * (L.map (CC r γ)).prod * R) = (3 * r) ^ L.length * trace (P * (L.map (ct γ 0)).prod * R) := by
  intro L
  induction L with
  | nil => intro _ _ P _; simp
  | cons y L ih =>
    intro hp ho P hP
    rw [List.pairwise_cons] at hp
    have oy := ho y List.mem_cons_self
    have oL : ∀ z ∈ L, γ * z = -(z * γ) := fun z hz => ho z (List.mem_cons_of_mem _ hz)
    have hPy := hP y List.mem_cons_self
    let S := (L.map (CC r γ)).prod
    have hS : ∀ k, S * ct γ k y = (-1 : ℝ) ^ L.length • (ct γ k y * S) := fun k =>
      prod_ct hγ r k y oy L fun z hz => ⟨oL z hz, hp.1 z hz⟩
    have pw : (-1 : ℝ) ^ (L.length + 1 + 1) = (-1) ^ L.length := by rw [pow_succ, pow_succ]; ring
    have pp1 : (-1 : ℝ) ^ L.length * (-1) ^ L.length = 1 := by rw [← mul_pow]; norm_num
    have key : ∀ k, trace (P * ct γ k y * S * R) = trace (P * ct γ (σ k) y * S * R) := by
      intro k
      have h1 : P * ct γ k y = (-1 : ℝ) ^ L.length • (ct γ k y * P) := by
        rw [hPy, List.length_cons, pw, smul_smul, pp1, one_smul]
      calc trace (P * ct γ k y * S * R) = (-1 : ℝ) ^ L.length * trace (ct γ k y * (P * S * R)) := by
            rw [h1]; simp only [smul_mul_assoc, trace_smul, smul_eq_mul, Matrix.mul_assoc]
        _ = (-1 : ℝ) ^ L.length * trace (P * (S * (R * ct γ k y))) := by
            rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
        _ = (-1 : ℝ) ^ L.length * trace (P * ((S * ct γ (σ k) y) * R)) := by
            rw [hR y oy]; simp only [Matrix.mul_assoc]
        _ = ((-1 : ℝ) ^ L.length * (-1) ^ L.length) * trace (P * ct γ (σ k) y * S * R) := by
            rw [hS]; simp only [smul_mul_assoc, mul_smul_comm, trace_smul, smul_eq_mul, Matrix.mul_assoc, mul_assoc]
        _ = _ := by rw [pp1, one_mul]
    have k0 := hσ _ key
    have hP' : ∀ z ∈ L, ∀ k, ct γ k z * (P * ct γ 0 y) = (-1 : ℝ) ^ (L.length + 1) • (P * ct γ 0 y * ct γ k z) := by
      intro z hz k
      have h2 : z * y = -(y * z) := by rw [hp.1 z hz, neg_neg]
      rw [← Matrix.mul_assoc, hP z (List.mem_cons_of_mem _ hz), smul_mul_assoc, Matrix.mul_assoc,
        ct_anti hγ k 0 z y (oL z hz) oy h2, List.length_cons, pw, pow_succ, Matrix.mul_neg, Matrix.mul_assoc]
      module
    have h3 := ih hp.2 oL (P * ct γ 0 y) hP'
    have h4 : trace (P * ((y :: L).map (CC r γ)).prod * R) = 3 * r * trace (P * ct γ 0 y * S * R) := by
      rw [List.map_cons, List.prod_cons]
      have : CC r γ y = r • (ct γ 0 y + ct γ 1 y + ct γ 2 y) := rfl
      rw [this]
      have h5 : P * (r • (ct γ 0 y + ct γ 1 y + ct γ 2 y) * S) * R = r • (P * ct γ 0 y * S * R + P * ct γ 1 y * S * R +
          P * ct γ 2 y * S * R) := by
        simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, Matrix.mul_assoc]
      rw [h5, trace_smul, trace_add, trace_add, k0 1, k0 2, smul_eq_mul]; ring
    rw [h4, h3, List.length_cons, pow_succ, List.map_cons, List.prod_cons, Matrix.mul_assoc P]; ring

lemma prod_t3 : ∀ (L : List (Matrix κ κ ℝ)) (γ : Matrix κ κ ℝ), (L.map (ct γ 0)).prod = t3 L.prod 1 1 := by
  intro L γ
  induction L with
  | nil => simp [t3_one]
  | cons y L ih => rw [List.map_cons, List.prod_cons, ih, List.prod_cons]; simp only [ct, t3_mul, mul_one]

/-- The Clifford family on the third tensor power. -/
noncomputable def gg {m : ℕ} (r : ℝ) (g : Fin (m + 1) → Matrix κ κ ℝ) : Fin (m + 1) → Matrix (κ × κ × κ) (κ × κ × κ) ℝ :=
  Fin.cons (t3 (g 0) (g 0) (g 0)) fun i => CC r (g 0) (g i.succ)

lemma gg_cl {m : ℕ} (r : ℝ) (hr : r * r = 1 / 3) (g : Fin (m + 1) → Matrix κ κ ℝ) (hg : Cl g) : Cl (gg r g) := by
  have h0 := hg.1 0
  have ho : ∀ i : Fin m, g 0 * g i.succ = -(g i.succ * g 0) := fun i => hg.2 _ _ (Fin.succ_ne_zero _).symm
  have hc : ∀ i : Fin m, CC r (g 0) (g i.succ) * t3 (g 0) (g 0) (g 0) = -(t3 (g 0) (g 0) (g 0) * CC r (g 0) (g i.succ)) := by
    intro i
    simp only [CC, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, ct_G h0 _ _ (ho i)]; module
  constructor
  · intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [gg, Fin.cons_zero, t3_mul, h0, t3_one]
    · simp only [gg, Fin.cons_succ, CC]
      rw [smul_mul_smul_comm, hr, ct_sq h0 _ (ho i), hg.1]
      simp only [t3_one]; module
  · intro i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · intro h; exact absurd rfl h
    · intro _; simp only [gg, Fin.cons_succ, Fin.cons_zero]; rw [hc, neg_neg]
    · intro _; simp only [gg, Fin.cons_succ, Fin.cons_zero]; exact hc i
    · intro h; simp only [gg, Fin.cons_succ]
      exact CC_anti r h0 _ _ (ho i) (ho j) (hg.2 _ _ h)

lemma gg_tr {N : ℕ} (r : ℝ) (hr : r * r = 1 / 3) (g : Fin (2 * N + 1) → Matrix κ κ ℝ) (hg : Cl g) :
    trace (vol (gg r g) * Rt (g 0)) = 3 ^ N * trace (vol g) ∧
    trace (vol (gg r g) * (Rt (g 0) * Rt (g 0))) = 3 ^ N * trace (vol g) := by
  have h0 := hg.1 0
  let L := List.ofFn fun i : Fin (2 * N) => g i.succ
  have hL : L.length = 2 * N := List.length_ofFn
  have ho : ∀ y ∈ L, g 0 * y = -(y * g 0) := by
    intro y hy
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hy
    exact hg.2 _ _ (Fin.succ_ne_zero _).symm
  have hp : L.Pairwise (fun y z => y * z = -(z * y)) := by
    refine List.pairwise_ofFn.2 fun i j hij => hg.2 _ _ fun h => ?_
    exact hij.ne (Fin.succ_injective _ h)
  have v1 : vol g = g 0 * L.prod := by simp only [vol, List.ofFn_succ, List.prod_cons, L]
  have v2 : vol (gg r g) = t3 (g 0) (g 0) (g 0) * (L.map (CC r (g 0))).prod := by
    simp only [vol, List.ofFn_succ, List.prod_cons, L, List.map_ofFn, gg, Fin.cons_zero, Fin.cons_succ]; rfl
  have hP : ∀ y ∈ L, ∀ k, ct (g 0) k y * t3 (g 0) (g 0) (g 0) =
      (-1 : ℝ) ^ (L.length + 1) • (t3 (g 0) (g 0) (g 0) * ct (g 0) k y) := by
    intro y hy k
    rw [ct_G h0 k y (ho y hy), hL, pow_succ, pow_mul]; norm_num
  have e3 : (3 * r) ^ L.length = 3 ^ N := by
    rw [hL, pow_mul]; congr 1; linear_combination 9 * hr
  have e4 : t3 (g 0) (g 0) (g 0) * (L.map (ct (g 0) 0)).prod = t3 (g 0 * L.prod) (g 0) (g 0) := by
    rw [prod_t3, t3_mul, mul_one]
  have R1 : ∀ y, g 0 * y = -(y * g 0) → ∀ k, Rt (g 0) * ct (g 0) k y = ct (g 0) (![2, 0, 1] k) y * Rt (g 0) := by
    intro y hy k
    obtain ⟨a, b, c⟩ := Rt_ct h0 y hy
    fin_cases k
    · exact a
    · exact b
    · exact c
  constructor
  · rw [v2, trk h0 r (Rt (g 0)) ![2, 0, 1] R1 ?_ L hp ho _ hP, e3, e4, tr_Rt h0, v1]
    intro t ht j
    have a := ht 0; have b := ht 1; have c := ht 2
    simp at a b c
    fin_cases j
    · rfl
    · exact b
    · exact c.trans b
  · rw [v2, trk h0 r (Rt (g 0) * Rt (g 0)) ![1, 2, 0] ?_ ?_ L hp ho _ hP, e3, e4, tr_Rt2 h0, v1]
    · intro y hy k
      rw [Matrix.mul_assoc, R1 y hy, ← Matrix.mul_assoc, R1 y hy, Matrix.mul_assoc]
      fin_cases k <;> rfl
    · intro t ht j
      have a := ht 0; have b := ht 1; have c := ht 2
      simp at a b c
      fin_cases j
      · rfl
      · exact a.symm
      · exact c
end

/-- Linear combination of a family. -/
noncomputable def lc {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℝ) (a : Fin m → ℝ) :
    Matrix ν ν ℝ := ∑ i, a i • g i

lemma lc_sq {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℝ) (hg : Cl g) (a : Fin m → ℝ) :
    lc g a * lc g a = (dotProduct a a) • 1 := by
  have h1 : lc g a * lc g a = ∑ i, ∑ j, (a i * a j) • (g i * g j) := by
    simp only [lc, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    first | rfl | exact Finset.sum_comm
  have h2 : lc g a * lc g a = ∑ i, ∑ j, (a i * a j) • (g j * g i) := by
    rw [h1, Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h3 : (2 : ℝ) • (lc g a * lc g a) = (2 : ℝ) • ((dotProduct a a) • (1 : Matrix ν ν ℝ)) := by
    rw [two_smul]
    nth_rw 1 [h1]
    rw [h2, ← Finset.sum_add_distrib]
    simp only [← Finset.sum_add_distrib, ← smul_add]
    have h4 : ∀ i j, (a i * a j) • (g i * g j + g j * g i) = if i = j then (2 * (a i * a i)) • (1 : Matrix ν ν ℝ) else 0 := by
      intro i j
      by_cases h : i = j
      · subst h; rw [if_pos rfl, hg.1]; module
      · rw [if_neg h, hg.2 i j h, neg_add_cancel, smul_zero]
    simp only [h4, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_smul, ← Finset.mul_sum, smul_smul]
    simp [dotProduct]
  have h5 := congrArg (fun M => (1 / 2 : ℝ) • M) h3
  simpa [smul_smul] using h5

lemma lc_cont {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℝ) :
    Continuous (lc g) := by
  refine continuous_finsetSum _ fun i _ => ?_
  have h : Continuous fun a : Fin m → ℝ => (a i) := continuous_apply i
  exact Continuous.smul (f := fun a : Fin m → ℝ => (a i)) (g := fun _ => g i) h continuous_const

/-- The even-dimensional sphere. -/
abbrev Sp (N : ℕ) := {a : Fin (2 * N + 1) → ℝ // dotProduct a a = 1}

section
variable {N : ℕ} {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Sp N → Matrix κ κ ℝ) → M} (H : IsCl (Sp N) M cl)
include H

lemma lc_one {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℝ) (hg : Cl g) (a : Sp N) :
    lc g a.val * lc g a.val = 1 := by
  rw [lc_sq g hg, a.property]; simp

omit H in
lemma pp_cont {ν X : Type} [Fintype ν] [DecidableEq ν] [TopologicalSpace X] (f : X → Matrix ν ν ℝ) (h : Continuous f) :
    Continuous (fun a => pp (f a)) ∧ Continuous (fun a => mm (f a)) :=
  ⟨(continuous_const.add h).const_smul (1 / 2 : ℝ), (continuous_const.sub h).const_smul (1 / 2 : ℝ)⟩

omit H in
lemma lcS {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℝ) :
    Continuous fun a : Sp N => lc g a.val := (lc_cont g).comp continuous_subtype_val

end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma S3_gr {γ : Matrix κ κ ℝ} (h : γ * γ = 1) : S3 (Rt γ) (St γ) := ⟨Rt3 h, St2 h, St_Rt h⟩

lemma St_CC (r : ℝ) {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1) (y : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) :
    St γ * CC r γ y = CC r γ y * St γ := by
  obtain ⟨a, b, c⟩ := St_ct hγ y hy
  simp only [CC, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, a, b, c]; congr 1; abel

lemma Rt_CC (r : ℝ) {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1) (y : Matrix κ κ ℝ) (hy : γ * y = -(y * γ)) :
    Rt γ * CC r γ y = CC r γ y * Rt γ := by
  obtain ⟨a, b, c⟩ := Rt_ct hγ y hy
  simp only [CC, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, a, b, c]; congr 1; abel

lemma gg_R {m : ℕ} (r : ℝ) (g : Fin (m + 1) → Matrix κ κ ℝ) (hg : Cl g) (i : Fin (m + 1)) :
    Rt (g 0) * gg r g i = gg r g i * Rt (g 0) ∧ St (g 0) * gg r g i = gg r g i * St (g 0) := by
  have ho : ∀ i : Fin m, g 0 * g i.succ = -(g i.succ * g 0) := fun i => hg.2 _ _ (Fin.succ_ne_zero _).symm
  refine Fin.cases ?_ (fun i => ?_) i
  · simp only [gg, Fin.cons_zero]; exact ⟨Rt_even _ _ _ rfl rfl rfl, St_even _ _ _ rfl rfl⟩
  · simp only [gg, Fin.cons_succ]; exact ⟨Rt_CC r (hg.1 0) _ (ho i), St_CC r (hg.1 0) _ (ho i)⟩

/-- The two isotypic parts differ by 3^N in the trace of the volume element. -/
lemma tr_prj {N : ℕ} (r : ℝ) (hr : r * r = 1 / 3) (g : Fin (2 * N + 1) → Matrix κ κ ℝ) (hg : Cl g) :
    trace (vol (gg r g) * prj true (Rt (g 0)) (St (g 0))) =
      trace (vol (gg r g) * prj false (Rt (g 0)) (St (g 0))) + 3 ^ N * trace (vol g) := by
  obtain ⟨g1, g2⟩ := gg_tr r hr g hg
  obtain ⟨r3, t2, tr⟩ := S3_gr (hg.1 0)
  have cR : vol (gg r g) * Rt (g 0) = Rt (g 0) * vol (gg r g) := by
    have := vol_int 1 (Rt (g 0)) _ (gg r g) (gg r g) fun i => by rw [one_smul]; exact (gg_R r g hg i).1.symm
    rwa [one_pow, one_smul] at this
  generalize vol (gg r g) = C at *
  generalize Rt (g 0) = R at *
  generalize St (g 0) = S at *
  have r3' : R * (R * R) = 1 := by rw [← Matrix.mul_assoc, r3]
  have k1 : trace (C * (S * R)) = trace (C * S) := by
    calc trace (C * (S * R)) = trace (C * R * (R * S)) := by rw [tr]; simp only [Matrix.mul_assoc]
      _ = trace (R * (C * (R * S))) := by rw [cR]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (S * R))) := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (R * R) * S)) := by rw [tr]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [r3', Matrix.one_mul]
  have k2 : trace (C * (S * (R * R))) = trace (C * S) := by
    calc trace (C * (S * (R * R))) = trace (R * (C * (S * R))) := by rw [trace_mul_comm R]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (S * R))) := by rw [← Matrix.mul_assoc, ← cR]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (R * R) * S)) := by rw [tr]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [r3', Matrix.one_mul]
  have e : C * prj false R S = (1 / 2 : ℝ) • (C + C * S - (1 / 3 : ℝ) • (C + C * R + C * (R * R))
        - (1 / 3 : ℝ) • (C * S + C * (S * R) + C * (S * (R * R)))) := by
    simp only [prj, ex, one_pow, one_smul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]
    module
  have e' : C * prj true R S = (1 / 3 : ℝ) • (C + C * R + C * (R * R)) := by
    simp only [prj, ex, one_pow, one_smul, mul_smul_comm, mul_add, mul_one]
  rw [e, e']
  simp only [trace_smul, trace_sub, trace_add, k1, k2, g1, g2, smul_eq_mul]
  ring
end

end

section
section
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma Rt_int {γ : Matrix κ κ ℝ} {ε : Matrix ι ι ℝ} (q : Matrix κ ι ℝ) (h : γ * q = q * ε) :
    Rt γ * t3 q q q = t3 q q q * Rt ε := by
  have h1 : pp γ * q = q * pp ε := by
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, Matrix.one_mul, Matrix.mul_one]
  have h2 : mm γ * q = q * mm ε := by
    simp only [mm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]
  rw [Rt, Rt, Matrix.mul_assoc, ro_t3, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1
  simp only [sg, Matrix.add_mul, Matrix.mul_add, t3_mul, h, h1, h2, Matrix.one_mul, Matrix.mul_one]

lemma Rt_ev {ε : Matrix ι ι ℝ} (A B : Matrix ι ι ℝ) (hA : ε * A = A * ε) (hB : ε * B = B * ε) :
    Rt ε * evp A B = evp A B * Rt ε := by
  simp only [evp, mul_add, add_mul, Rt_even _ _ _ hA hA hA, Rt_even _ _ _ hA hB hB, Rt_even _ _ _ hB hB hA,
    Rt_even _ _ _ hB hA hB]; abel

lemma St_int {γ : Matrix κ κ ℝ} {ε : Matrix ι ι ℝ} (q : Matrix κ ι ℝ) (h : γ * q = q * ε) :
    St γ * t3 q q q = t3 q q q * St ε := by
  have h1 : pp γ * q = q * pp ε := by
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, h, Matrix.one_mul, Matrix.mul_one]
  have h2 : mm γ * q = q * mm ε := by
    simp only [mm, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, h, Matrix.one_mul, Matrix.mul_one]
  rw [St, St, Matrix.mul_assoc, swp_t3, ← Matrix.mul_assoc, ← Matrix.mul_assoc]; congr 1
  simp only [ks, Matrix.add_mul, Matrix.mul_add, t3_mul, h, h1, h2, Matrix.one_mul, Matrix.mul_one]

lemma St_ev {ε : Matrix ι ι ℝ} (A B : Matrix ι ι ℝ) (hA : ε * A = A * ε) (hB : ε * B = B * ε) :
    St ε * evp A B = evp A B * St ε := by
  simp only [evp, mul_add, add_mul, St_even _ _ _ hA hA, St_even _ _ _ hA hB, St_even _ _ _ hB hB,
    St_even _ _ _ hB hA]; abel

lemma St_G {γ : Matrix κ κ ℝ} : St γ * t3 γ γ γ = t3 γ γ γ * St γ := St_even _ _ _ rfl rfl

lemma Rt_G {γ : Matrix κ κ ℝ} : Rt γ * t3 γ γ γ = t3 γ γ γ * Rt γ := Rt_even _ _ _ rfl rfl rfl

lemma comm_pp {R G : Matrix κ κ ℝ} (h : R * G = G * R) : R * pp G = pp G * R ∧ R * mm G = mm G * R := by
  constructor
  · simp only [pp, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, h, one_mul, mul_one]
  · simp only [mm, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, h, one_mul, mul_one]

lemma CC_sum {m : ℕ} (r : ℝ) (γ : Matrix κ κ ℝ) (z : Fin m → ℝ) (y : Fin m → Matrix κ κ ℝ) :
    CC r γ (∑ i, z i • y i) = ∑ i, z i • CC r γ (y i) := by
  let φ : Matrix κ κ ℝ →ₗ[ℝ] Matrix (κ × κ × κ) (κ × κ × κ) ℝ :=
    { toFun := CC r γ
      map_add' := fun a b => by simp only [CC, ct, t3_add1, t3_add2, t3_add3]; module
      map_smul' := fun a b => by simp only [CC, ct, t3_sm1, t3_sm2, t3_sm3, RingHom.id_apply]; module }
  have h : φ (∑ i, z i • y i) = ∑ i, z i • φ (y i) := by rw [map_sum]; simp only [map_smul]
  exact h
end

section
variable {X : Type} [TopologicalSpace X] {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]

lemma t3_cont {A B C : X → Matrix κ ι ℝ} (hA : Continuous A) (hB : Continuous B) (hC : Continuous C) :
    Continuous fun a => t3 (A a) (B a) (C a) :=
  continuous_matrix fun i j => (hA.matrix_elem _ _).mul ((hB.matrix_elem _ _).mul (hC.matrix_elem _ _))

lemma CC_cont (r : ℝ) (γ : Matrix κ κ ℝ) {y : X → Matrix κ κ ℝ} (h : Continuous y) : Continuous fun a => CC r γ (y a) := by
  have h1 : Continuous fun a => t3 (y a) 1 1 := t3_cont h continuous_const continuous_const
  have h2 : Continuous fun a => t3 γ (y a) 1 := t3_cont continuous_const h continuous_const
  have h3 : Continuous fun a => t3 γ γ (y a) := t3_cont continuous_const continuous_const h
  exact ((h1.add h2).add h3).const_smul r

/-- Cut of an isomorphism by a commuting idempotent. -/
lemma cut_iso (E : Matrix κ κ ℝ) (ee : E * E = E) (d : X → ℝ) (hd : Continuous d)
    (d0 : ∀ a, d a ≠ 0) (u v I J : X → Matrix κ κ ℝ) (hu : Continuous u) (hv : Continuous v)
    (h1 : ∀ a, u a * v a = d a • I a) (h2 : ∀ a, v a * u a = d a • J a) (Ru : ∀ a, E * u a = u a * E)
    (Rv : ∀ a, E * v a = v a * E) :
    (∃ (u : X → Matrix κ κ ℝ) (v : X → Matrix κ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fun a => (I a * E)) c) ∧ ∀ c, v c * u c = (fun a => (J a * E)) c) := by
  have dc : Continuous fun a => (d a)⁻¹ := hd.inv₀ d0
  refine ⟨fun a => (d a)⁻¹ • (u a * E), fun a => v a * E, ?_, hv.matrix_mul continuous_const, fun a => ?_, fun a => ?_⟩
  · exact Continuous.smul (f := fun a => (d a)⁻¹) (g := fun a => u a * E) dc (hu.matrix_mul continuous_const)
  · beta_reduce
    calc _ = (d a)⁻¹ • (u a * (E * v a) * E) := by simp only [smul_mul_assoc, Matrix.mul_assoc]
      _ = (d a)⁻¹ • (u a * v a * (E * E)) := by rw [Rv a]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [ee, h1, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (d0 a), one_smul]
  · beta_reduce
    calc _ = (d a)⁻¹ • (v a * (E * u a) * E) := by simp only [mul_smul_comm, Matrix.mul_assoc]
      _ = (d a)⁻¹ • (v a * u a * (E * E)) := by rw [Ru a]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [ee, h2, smul_mul_assoc, smul_smul, inv_mul_cancel₀ (d0 a), one_smul]
end

section
variable {X : Type} [TopologicalSpace X] {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℝ) → M} (H : IsCl X M cl)
    {κ : Type} [Fintype κ] [DecidableEq κ]
include H

lemma cl_nsmul (T p q : ℕ) : cl (Fin q) (fun _ => 1) + T • cl (Fin p) (fun _ => 1) = cl (Fin (q + T * p)) (fun _ => 1) := by
  have cs : ∀ a b : ℕ, a = b → cl (Fin a) (fun _ => 1) = cl (Fin b) (fun _ => 1) := by rintro a b rfl; rfl
  induction T with
  | zero => rw [zero_nsmul, add_zero]; exact cs _ _ (by ring)
  | succ T ih => rw [succ_nsmul, ← add_assoc, ih, ← cl_fin H]; exact cs _ _ (by ring)

/-- The even part cut by an eigenprojection. -/
lemma cl_ev (z : Bool) (ε : Matrix κ κ ℝ) (hε : ε * ε = 1) (A B : X → Matrix κ κ ℝ) (hA : Continuous A)
    (hB : Continuous B) (iA : (∀ c, A c * A c = A c)) (iB : (∀ c, B c * B c = B c)) (AB : ∀ c, A c * B c = 0) (BA : ∀ c, B c * A c = 0)
    (eA : ∀ c, ε * A c = A c * ε) (eB : ∀ c, ε * B c = B c * ε) :
    cl (κ × κ × κ) (fun c => evp (A c) (B c) * prj z (Rt ε) (St ε)) =
      cl (κ × κ × κ) (fun c => t3 (A c) (A c) (A c) * prj z (Rt ε) (St ε)) + cl (κ × κ × κ) (fun c => t3 (A c) (B c) (B c)) := by
  have R3 := Rt3 hε
  have ee := prj_idem z _ _ (S3_gr hε)
  let F : X → Matrix (κ × κ × κ) (κ × κ × κ) ℝ := fun c => t3 (A c) (A c) (A c)
  let I : X → Matrix (κ × κ × κ) (κ × κ × κ) ℝ := fun c =>
    t3 (A c) (B c) (B c) + t3 (B c) (B c) (A c) + t3 (B c) (A c) (B c)
  have Fc : Continuous F := t3_cont hA hA hA
  have Ic : Continuous I := ((t3_cont hA hB hB).add (t3_cont hB hB hA)).add (t3_cont hB hA hB)
  have FF : ∀ c, F c * F c = F c := fun c => by simp only [F, t3_mul, iA]
  have II : ∀ c, I c * I c = I c := fun c => by
    simp only [I, add_mul, mul_add, t3_mul, iA, iB, AB, BA, t3_z1, t3_z2, t3_z3, add_zero, zero_add]
  have FI : ∀ c, F c * I c = 0 := fun c => by
    simp only [F, I, mul_add, t3_mul, AB, BA, t3_z1, t3_z2, t3_z3, add_zero]
  have IF : ∀ c, I c * F c = 0 := fun c => by
    simp only [F, I, add_mul, t3_mul, AB, BA, t3_z1, t3_z2, t3_z3, add_zero]
  have RF : ∀ c, Rt ε * F c = F c * Rt ε := fun c => Rt_even _ _ _ (eA c) (eA c) (eA c)
  have RI : ∀ c, Rt ε * I c = I c * Rt ε := fun c => by
    simp only [I, mul_add, add_mul, Rt_even _ _ _ (eA c) (eB c) (eB c), Rt_even _ _ _ (eB c) (eB c) (eA c),
      Rt_even _ _ _ (eB c) (eA c) (eB c)]; abel
  have SF : ∀ c, St ε * F c = F c * St ε := fun c => St_even _ _ _ (eA c) (eA c)
  have SI : ∀ c, St ε * I c = I c * St ε := fun c => by
    simp only [I, mul_add, add_mul, St_even _ _ _ (eA c) (eB c), St_even _ _ _ (eB c) (eB c),
      St_even _ _ _ (eB c) (eA c)]; abel
  have cF := fun c => prj_comm z _ _ _ _ _ (RF c) (SF c)
  have cI := fun c => prj_comm z _ _ _ _ _ (RI c) (SI c)
  have mul4 : ∀ P Q E : Matrix (κ × κ × κ) (κ × κ × κ) ℝ, E * E = E → E * Q = Q * E → P * E * (Q * E) = P * Q * E := by
    intro P Q E h1 h2
    calc _ = P * (E * Q) * E := by simp only [Matrix.mul_assoc]
      _ = P * Q * (E * E) := by rw [h2]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  have iFe : ∀ c, F c * prj z (Rt ε) (St ε) * (F c * prj z (Rt ε) (St ε)) = F c * prj z (Rt ε) (St ε) := fun c => by rw [mul4 _ _ _ ee (cF c), FF]
  have iIe : ∀ c, I c * prj z (Rt ε) (St ε) * (I c * prj z (Rt ε) (St ε)) = I c * prj z (Rt ε) (St ε) := fun c => by rw [mul4 _ _ _ ee (cI c), II]
  have e1 : (fun c => evp (A c) (B c) * prj z (Rt ε) (St ε)) = fun c => F c * prj z (Rt ε) (St ε) + I c * prj z (Rt ε) (St ε) := by
    funext c; rw [← add_mul]; rfl
  rw [e1, cl_orth H (fun c => F c * prj z (Rt ε) (St ε)) (fun c => I c * prj z (Rt ε) (St ε)) (Fc.matrix_mul continuous_const)
    (Ic.matrix_mul continuous_const) iFe iIe
    (fun c => by beta_reduce; rw [mul4 _ _ _ ee (cI c), FI, zero_mul]) (fun c => by beta_reduce; rw [mul4 _ _ _ ee (cF c), IF, zero_mul])]
  congr 1
  have iG : ∀ c, t3 (A c) (B c) (B c) * t3 (A c) (B c) (B c) = t3 (A c) (B c) (B c) := fun c => by simp only [t3_mul, iA, iB]
  have r1 := fun c => Rt_even _ _ _ (eA c) (eB c) (eB c)
  have r2 := fun c => Rt_even _ _ _ (eB c) (eB c) (eA c)
  have q1 : ∀ c, t3 (A c) (B c) (B c) * Rt ε * t3 (A c) (B c) (B c) = 0 := by
    intro c
    rw [Matrix.mul_assoc, r1, ← Matrix.mul_assoc, t3_mul, AB, t3_z1, zero_mul]
  have q2 : ∀ c, t3 (A c) (B c) (B c) * (Rt ε * Rt ε) * t3 (A c) (B c) (B c) = 0 := by
    intro c
    have : t3 (A c) (B c) (B c) * (Rt ε * Rt ε) * t3 (A c) (B c) (B c) =
        t3 (A c) (B c) (B c) * (Rt ε * (Rt ε * t3 (A c) (B c) (B c))) := by simp only [Matrix.mul_assoc]
    rw [this, r1, ← Matrix.mul_assoc (Rt ε), r2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, t3_mul, AB, t3_z1, zero_mul, zero_mul]
  have q3 : ∀ c, I c = t3 (A c) (B c) (B c) + Rt ε * t3 (A c) (B c) (B c) * (Rt ε * Rt ε) + Rt ε * Rt ε * t3 (A c) (B c) (B c) * Rt ε := by
    intro c
    have R3' : Rt ε * (Rt ε * Rt ε) = 1 := by rw [← Matrix.mul_assoc, R3]
    have e1 : Rt ε * t3 (A c) (B c) (B c) * (Rt ε * Rt ε) = t3 (B c) (B c) (A c) := by
      rw [r1, Matrix.mul_assoc, R3', mul_one]
    have e2 : Rt ε * Rt ε * t3 (A c) (B c) (B c) * Rt ε = t3 (B c) (A c) (B c) := by
      rw [Matrix.mul_assoc (Rt ε), r1, ← Matrix.mul_assoc, r2, Matrix.mul_assoc, Matrix.mul_assoc, R3', mul_one]
    rw [e1, e2]

  have q4 : ∀ c, Rt ε * St ε * t3 (A c) (B c) (B c) = t3 (A c) (B c) (B c) * (Rt ε * St ε) := by
    intro c
    rw [Matrix.mul_assoc, St_even _ _ _ (eA c) (eB c), ← Matrix.mul_assoc, Rt_even _ _ _ (eB c) (eA c) (eB c), Matrix.mul_assoc]
  refine (H.1 _ _ _ _ (Ic.matrix_mul continuous_const) iIe (t3_cont hA hB hB) iG).2 ?_
  cases z
  · exact ind_iso_w _ _ (S3_gr hε) _ I (t3_cont hA hB hB) iG q1 q2 q3 q4
  · exact ind_iso 1 (one_pow 3) _ R3 _ I (t3_cont hA hB hB) iG q1 q2 q3
end

end

section
namespace Cx
lemma factor {α : Type} [Fintype α] [DecidableEq α] (e : Matrix α α ℂ) (he : e * e = e) :
    ∃ (n : ℕ) (u : Matrix α (Fin n) ℂ) (v : Matrix (Fin n) α ℂ), u * v = e ∧ v * u = 1 := by
  let f := toLin' e
  have hf : ∀ x, f (f x) = f x := fun x => by
    change toLin' e (toLin' e x) = toLin' e x
    rw [← LinearMap.comp_apply, ← toLin'_mul, he]
  let W := LinearMap.range f
  let φ : W ≃ₗ[ℂ] (Fin (Module.finrank ℂ W) → ℂ) := (Module.finBasis ℂ W).equivFun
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

lemma tr_blk {α β : Type} [Fintype α] [Fintype β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    trace (fromBlocks A 0 0 B) = trace A + trace B := by
  simp [trace, Fintype.sum_sum_type]

/-- Clifford relations for a finite family of matrices. -/
def Cl {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) : Prop :=
  (∀ i, g i * g i = 1) ∧ ∀ i j, i ≠ j → g i * g j = -(g j * g i)

/-- Index type of the standard Clifford module. -/
def DT : ℕ → Type
  | 0 => Unit
  | N + 1 => DT N ⊕ DT N

def dtF : ∀ N, Fintype (DT N)
  | 0 => inferInstanceAs (Fintype Unit)
  | N + 1 => @instFintypeSum _ _ (dtF N) (dtF N)

def dtD : ∀ N, DecidableEq (DT N)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | N + 1 => @instDecidableEqSum _ _ (dtD N) (dtD N)

instance (N : ℕ) : Fintype (DT N) := dtF N
instance (N : ℕ) : DecidableEq (DT N) := dtD N

/-- The standard Clifford module. -/
def dl : ∀ N, Fin (2 * N + 1) → Matrix (DT N) (DT N) ℂ
  | 0 => fun _ => 1
  | N + 1 => Fin.cons (fromBlocks 0 1 1 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)
      (Fin.cons (fromBlocks 0 (Complex.I • 1) (-(Complex.I • 1)) 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)
        (fun i => (fromBlocks (dl N i) 0 0 (-(dl N i)) : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ)))

lemma col_act {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (g : Matrix ν ν ℂ)
    (A B : Matrix ν μ ℂ) (z : ℂ) (p q r s : Matrix μ μ ℂ) (h1 : g * A = z • (A * p + B * r))
    (h2 : g * B = z • (A * q + B * s)) :
    g * fromCols A B = z • (fromCols A B * fromBlocks p q r s) := by
  rw [mul_fromCols, fromCols_mul_fromBlocks, h1, h2]
  ext x (y | y) <;> simp [mul_add]

/-- Every Clifford family is a sum of copies of the standard one and its opposite. -/
lemma classify : ∀ (N : ℕ) {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℂ),
    Cl g → ∃ (K : Type) (_ : Fintype K) (_ : DecidableEq K) (ε : K → ℂ)
      (u : K → Matrix ν (DT N) ℂ) (v : K → Matrix (DT N) ν ℂ),
      (∀ k, ε k = 1 ∨ ε k = -1) ∧ (∀ k l, v k * u l = if k = l then 1 else 0) ∧
      ∑ k, u k * v k = 1 ∧ ∀ i k, g i * u k = ε k • (u k * dl N i) := by
  intro N
  induction N with
  | zero =>
    intro ν _ _ g hg
    have : Unique (DT 0) := inferInstanceAs (Unique Unit)
    have h0 := hg.1 0
    have i1 : ((1 / 2 : ℂ) • (1 + g 0)) * ((1 / 2 : ℂ) • (1 + g 0)) = (1 / 2 : ℂ) • (1 + g 0) := by
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, h0, one_mul, one_mul, mul_one]; module
    have i2 : ((1 / 2 : ℂ) • (1 - g 0)) * ((1 / 2 : ℂ) • (1 - g 0)) = (1 / 2 : ℂ) • (1 - g 0) := by
      rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, h0, one_mul, one_mul, mul_one]; module
    obtain ⟨a, U, V, UV, VU⟩ := factor _ i1
    obtain ⟨b, U', V', UV', VU'⟩ := factor _ i2
    have gU : g 0 * U = U := by
      have : U = (1 / 2 : ℂ) • (1 + g 0) * U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
      have h : g 0 * ((1 / 2 : ℂ) • (1 + g 0)) = (1 / 2 : ℂ) • (1 + g 0) := by
        rw [mul_smul_comm, mul_add, h0, mul_one, add_comm]
      conv_lhs => rw [this]
      rw [← Matrix.mul_assoc, h, ← this]
    have gU' : g 0 * U' = -U' := by
      have : U' = (1 / 2 : ℂ) • (1 - g 0) * U' := by rw [← UV', Matrix.mul_assoc, VU', Matrix.mul_one]
      have h : g 0 * ((1 / 2 : ℂ) • (1 - g 0)) = -((1 / 2 : ℂ) • (1 - g 0)) := by
        rw [mul_smul_comm, mul_sub, h0, mul_one]; module
      conv_lhs => rw [this]
      rw [← Matrix.mul_assoc, h, Matrix.neg_mul, ← this]
    have c1 : V * U' = 0 := by
      have h : V * (g 0 * U') = V * U' := by
        have : V * g 0 = V := by
          have : V = V * ((1 / 2 : ℂ) • (1 + g 0)) := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
          have h : ((1 / 2 : ℂ) • (1 + g 0)) * g 0 = (1 / 2 : ℂ) • (1 + g 0) := by
            rw [smul_mul_assoc, add_mul, h0, one_mul, add_comm]
          conv_lhs => rw [this]
          rw [Matrix.mul_assoc, h, ← this]
        rw [← Matrix.mul_assoc, this]
      rw [gU', Matrix.mul_neg] at h
      have h2 : (2 : ℂ) • (V * U') = 0 := by rw [two_smul]; nth_rw 1 [← h]; simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have c2 : V' * U = 0 := by
      have h : V' * (g 0 * U) = -(V' * U) := by
        have : V' * g 0 = -V' := by
          have : V' = V' * ((1 / 2 : ℂ) • (1 - g 0)) := by rw [← UV', ← Matrix.mul_assoc, VU', Matrix.one_mul]
          have h : ((1 / 2 : ℂ) • (1 - g 0)) * g 0 = -((1 / 2 : ℂ) • (1 - g 0)) := by
            rw [smul_mul_assoc, sub_mul, h0, one_mul]; module
          conv_lhs => rw [this]
          rw [Matrix.mul_assoc, h, Matrix.mul_neg, ← this]
        rw [← Matrix.mul_assoc, this, Matrix.neg_mul]
      rw [gU] at h
      have h2 : (2 : ℂ) • (V' * U) = 0 := by rw [two_smul]; nth_rw 1 [h]; simp
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    refine ⟨Fin a ⊕ Fin b, inferInstance, inferInstance, Sum.elim (fun _ => 1) (fun _ => -1),
      Sum.elim (fun k => U.submatrix id fun _ => k) (fun k => U'.submatrix id fun _ => k),
      Sum.elim (fun k => V.submatrix (fun _ => k) id) (fun k => V'.submatrix (fun _ => k) id), ?_, ?_, ?_, ?_⟩
    · rintro (k | k) <;> simp
    · rintro (k | k) (l | l)
      · ext i j
        have := congrFun (congrFun VU k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V k x * U x l = _
        rw [this]; by_cases h : k = l <;> simp [h, Matrix.one_apply, Subsingleton.elim i j]
      · ext i j
        have := congrFun (congrFun c1 k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V k x * U' x l = _
        rw [this]; simp
      · ext i j
        have := congrFun (congrFun c2 k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V' k x * U x l = _
        rw [this]; simp
      · ext i j
        have := congrFun (congrFun VU' k) l
        rw [Matrix.mul_apply] at this
        change ∑ x, V' k x * U' x l = _
        rw [this]; by_cases h : k = l <;> simp [h, Matrix.one_apply, Subsingleton.elim i j]
    · have h : U * V + U' * V' = 1 := by rw [UV, UV']; module
      rw [← h, Fintype.sum_sum_type]
      refine congrArg₂ _ ?_ ?_
      · ext i j
        rw [Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]; exact Fintype.sum_unique _
      · ext i j
        rw [Matrix.sum_apply, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply]; exact Fintype.sum_unique _
    · intro i k
      obtain rfl : i = 0 := Fin.ext (by have := i.isLt; simp at this ⊢)
      have hd : dl 0 0 = 1 := rfl
      rw [hd, Matrix.mul_one]
      rcases k with k | k
      · ext x j
        have := congrFun (congrFun gU x) k
        simpa [Matrix.mul_apply] using this
      · ext x j
        have := congrFun (congrFun gU' x) k
        simpa [Matrix.mul_apply] using this
  | succ N ih =>
    intro ν _ _ g hg
    let a : Matrix ν ν ℂ := g 0
    let b : Matrix ν ν ℂ := g 1
    let r : Fin (2 * N + 1) → Matrix ν ν ℂ := fun i => g i.succ.succ
    have aa : a * a = 1 := hg.1 0
    have bb : b * b = 1 := hg.1 1
    have ab : a * b = -(b * a) := hg.2 0 1 (by simp [Fin.ext_iff])
    have ar : ∀ i, a * r i = -(r i * a) := fun i => hg.2 0 _ (Fin.succ_ne_zero _).symm
    have br : ∀ i, b * r i = -(r i * b) := fun i => hg.2 1 _ (by
      intro h; have := congrArg Fin.val h; simp at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega)
    have rr : Cl r := ⟨fun i => hg.1 _, fun i j h => hg.2 _ _ (by
      intro h'; exact h (Fin.succ_injective _ (Fin.succ_injective _ h')))⟩
    let J : Matrix ν ν ℂ := Complex.I • (a * b)
    have I2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have JJ : J * J = 1 := by
      simp only [J, smul_mul_smul_comm, I2]
      have : a * b * (a * b) = -1 := by
        calc a * b * (a * b) = a * (b * a) * b := by simp only [Matrix.mul_assoc]
          _ = -(a * a * (b * b)) := by
            have : b * a = -(a * b) := by rw [ab, neg_neg]
            rw [this]; simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]
          _ = -1 := by rw [aa, bb, Matrix.one_mul]
      rw [this]; module
    have aJ : a * J = Complex.I • b := by
      simp only [J, mul_smul_comm, ← Matrix.mul_assoc, aa, Matrix.one_mul]
    have Ja : J * a = -(Complex.I • b) := by
      simp only [J, smul_mul_assoc, ab, Matrix.neg_mul, Matrix.mul_assoc, aa, Matrix.mul_one, smul_neg]
    have rJ : ∀ i, r i * J = J * r i := by
      intro i
      simp only [J, smul_mul_assoc, mul_smul_comm]
      congr 1
      calc r i * (a * b) = (r i * a) * b := by rw [Matrix.mul_assoc]
        _ = -(a * (r i * b)) := by rw [← neg_neg (r i * a), ← ar, Matrix.neg_mul, Matrix.mul_assoc]
        _ = a * b * r i := by rw [← neg_neg (r i * b), ← br, Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    let E : Matrix ν ν ℂ := (1 / 2 : ℂ) • (1 + J)
    have EE : E * E = E := by
      simp only [E]
      rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, JJ, one_mul, one_mul, mul_one]; module
    have rE : ∀ i, r i * E = E * r i := by
      intro i; simp only [E, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, rJ, mul_one, one_mul]
    have JE : J * E = E := by
      simp only [E, mul_smul_comm, mul_add, JJ, mul_one, add_comm]
    have aE : a * E * a = 1 - E := by
      simp only [E, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_one, aJ, aa]
      have : b * a = -(a * b) := by rw [ab, neg_neg]
      rw [this]; simp only [J]; module
    have EaE : E * a * E = 0 := by
      have h1 : a * (E * a * E) = 0 := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, aE, sub_mul, one_mul, EE, sub_self]
      have h2 : a * (a * (E * a * E)) = E * a * E := by rw [← Matrix.mul_assoc, aa, Matrix.one_mul]
      rw [← h2, h1, Matrix.mul_zero]
    obtain ⟨m, U, V, UV, VU⟩ := factor E EE
    have EU : E * U = U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
    have VE : V * E = V := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
    have JU : J * U = U := by rw [← EU, ← Matrix.mul_assoc, JE]
    have UVr : ∀ i, U * (V * r i * U) = r i * U := by
      intro i
      calc U * (V * r i * U) = U * V * r i * U := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [UV, ← rE, Matrix.mul_assoc, EU]
    have VaU : V * a * U = 0 := by
      calc V * a * U = V * E * a * (E * U) := by rw [VE, EU]
        _ = V * (E * a * E) * U := by simp only [Matrix.mul_assoc]
        _ = 0 := by rw [EaE, Matrix.mul_zero, Matrix.zero_mul]
    have rho : Cl fun i => V * r i * U := by
      have key : ∀ i j, V * r i * U * (V * r j * U) = V * (r i * r j) * U := by
        intro i j
        rw [Matrix.mul_assoc (V * r i), UVr]; simp only [Matrix.mul_assoc]
      refine ⟨fun i => ?_, fun i j h => ?_⟩
      · beta_reduce; rw [key, rr.1, Matrix.mul_one, VU]
      · beta_reduce; rw [key, key, rr.2 i j h, Matrix.mul_neg, Matrix.neg_mul]
    obtain ⟨K, _, _, ε, u, v, hε, vu, uv, hu⟩ := ih _ rho
    have ee : ∀ k, ε k * ε k = 1 := by intro k; rcases hε k with h | h <;> rw [h] <;> norm_num
    refine ⟨K, inferInstance, inferInstance, ε,
      fun k => (fromCols (U * u k) (ε k • (a * (U * u k))) : Matrix ν (DT N ⊕ DT N) ℂ),
      fun k => (fromRows (v k * V) (ε k • (v k * V * a)) : Matrix (DT N ⊕ DT N) ν ℂ), hε, ?_, ?_, ?_⟩
    · intro k l
      have z1 : v k * V * (U * u l) = if k = l then 1 else 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc V, VU, Matrix.one_mul, vu]
      have z2 : v k * V * (a * (U * u l)) = 0 := by
        calc _ = v k * (V * a * U) * u l := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [VaU, Matrix.mul_zero, Matrix.zero_mul]
      have z3 : v k * V * a * (U * u l) = 0 := by rw [Matrix.mul_assoc, z2]
      have z4 : v k * V * a * (a * (U * u l)) = if k = l then 1 else 0 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc a, aa, Matrix.one_mul, z1]
      refine (fromRows_mul_fromCols _ _ _ _).trans ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, z1, z2, z3, z4, smul_zero, smul_smul]
      by_cases h : k = l
      · subst h; simp only [if_true, ee, one_smul]; exact fromBlocks_one
      · simp only [h, if_false, smul_zero]; exact fromBlocks_zero
    · have hs : ∑ k, U * u k * (v k * V) = E := by
        have : ∀ k, U * u k * (v k * V) = U * (u k * v k) * V := fun k => by simp only [Matrix.mul_assoc]
        simp only [this]
        rw [← Matrix.sum_mul, ← Matrix.mul_sum, uv, Matrix.mul_one, UV]
      have h1 : ∀ k, (fromCols (U * u k) (ε k • (a * (U * u k))) : Matrix ν (DT N ⊕ DT N) ℂ) *
          (fromRows (v k * V) (ε k • (v k * V * a)) : Matrix (DT N ⊕ DT N) ν ℂ) =
          U * u k * (v k * V) + a * (U * u k * (v k * V)) * a := by
        intro k
        refine (fromCols_mul_fromRows _ _ _ _).trans ?_
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, ee, one_smul, Matrix.mul_assoc]
      refine (Finset.sum_congr rfl fun k _ => h1 k).trans ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hs, aE]; abel
    · intro i k
      have bA : ∀ A : Matrix ν (DT N) ℂ, J * A = A → b * A = -(Complex.I • (a * A)) ∧
          b * (a * A) = Complex.I • A := by
        intro A hA
        have e1 : a * A = Complex.I • (b * A) := by
          conv_lhs => rw [← hA, ← Matrix.mul_assoc, aJ, Matrix.smul_mul]
        have e2 : b * A = -(Complex.I • (a * A)) := by rw [e1, smul_smul, I2]; module
        refine ⟨e2, ?_⟩
        have : b * a = -(a * b) := by rw [ab, neg_neg]
        rw [← Matrix.mul_assoc, this, Matrix.neg_mul, Matrix.mul_assoc, e2, Matrix.mul_neg, neg_neg,
          Matrix.mul_smul, ← Matrix.mul_assoc, aa, Matrix.one_mul]
      have JA : J * (U * u k) = U * u k := by rw [← Matrix.mul_assoc, JU]
      refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun i => ?_) i) i
      · refine col_act a _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, Matrix.mul_one, zero_add, smul_smul, ee, one_smul]
        · rw [Matrix.mul_zero, Matrix.mul_one, add_zero, Matrix.mul_smul, ← Matrix.mul_assoc, aa, Matrix.one_mul]
      · refine col_act b _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, zero_add, (bA _ JA).1, Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, smul_neg,
            smul_comm, smul_smul (ε k), ee, one_smul]
        · rw [Matrix.mul_zero, add_zero, Matrix.mul_smul, (bA _ JA).2, Matrix.mul_smul, Matrix.mul_one]
      · have h1 : r i * (U * u k) = ε k • (U * u k * dl N i) := by
          rw [← Matrix.mul_assoc, ← UVr, Matrix.mul_assoc, hu, Matrix.mul_smul, Matrix.mul_assoc]
        have h2 : r i * (a * (U * u k)) = -(ε k • (a * (U * u k) * dl N i)) := by
          rw [← Matrix.mul_assoc, ← neg_neg (r i * a), ← ar, Matrix.neg_mul, Matrix.mul_assoc, h1, Matrix.mul_smul,
            Matrix.mul_assoc a]
        refine col_act (r i) _ _ _ _ _ _ _ ?_ ?_
        · rw [Matrix.mul_zero, add_zero, h1]
        · rw [Matrix.mul_zero, zero_add, Matrix.mul_smul, h2, Matrix.mul_neg, Matrix.smul_mul]

/-- The volume element. -/
def vol {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℂ) : Matrix ν ν ℂ :=
  (List.ofFn g).prod

lemma vol_int {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (z : ℂ) (u : Matrix ν μ ℂ) :
    ∀ (m : ℕ) (g : Fin m → Matrix ν ν ℂ) (d : Fin m → Matrix μ μ ℂ),
    (∀ i, g i * u = z • (u * d i)) → vol g * u = z ^ m • (u * vol d) := by
  intro m
  induction m with
  | zero => intro g d _; simp [vol]
  | succ m ih =>
    intro g d h
    have h1 := ih (fun i => g i.succ) (fun i => d i.succ) fun i => h _
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [Matrix.mul_assoc, h1, Matrix.mul_smul, ← Matrix.mul_assoc, h, Matrix.smul_mul, smul_smul, pow_succ,
      Matrix.mul_assoc]

lemma vol_diag {μ : Type} [Fintype μ] [DecidableEq μ] : ∀ (m : ℕ) (d : Fin m → Matrix μ μ ℂ),
    vol (fun i => (fromBlocks (d i) 0 0 (-(d i)) : Matrix (μ ⊕ μ) (μ ⊕ μ) ℂ)) =
      fromBlocks (vol d) 0 0 ((-1 : ℂ) ^ m • vol d) := by
  intro m
  induction m with
  | zero => intro d; simp [vol, fromBlocks_one]
  | succ m ih =>
    intro d
    have h1 := ih (fun i => d i.succ)
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [h1, fromBlocks_multiply]
    simp [pow_succ]

lemma tau_ne : ∀ N : ℕ, trace (vol (dl N)) ≠ 0 := by
  intro N
  induction N with
  | zero =>
    have : trace (1 : Matrix Unit Unit ℂ) = 1 := by simp
    have h : vol (dl 0) = (1 : Matrix Unit Unit ℂ) := by simp [vol, dl]; rfl
    rw [h]
    intro h2
    exact one_ne_zero (this.symm.trans h2)
  | succ N ih =>
    have h : vol (dl (N + 1)) = (fromBlocks 0 1 1 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ) *
        ((fromBlocks 0 (Complex.I • 1) (-(Complex.I • 1)) 0 : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ) *
        vol (fun i => (fromBlocks (dl N i) 0 0 (-(dl N i)) : Matrix (DT N ⊕ DT N) (DT N ⊕ DT N) ℂ))) := by
      change (List.ofFn (n := 2 * N + 1 + 1 + 1) _).prod = _
      rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
      rfl
    rw [h, vol_diag, fromBlocks_multiply, fromBlocks_multiply]
    intro h2
    have h4 : (-1 : ℂ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
    simp only [h4, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, Matrix.one_mul, Matrix.neg_mul,
      Matrix.smul_mul, Matrix.mul_smul, neg_smul, one_smul, smul_neg] at h2
    have h3 := (tr_blk _ _).symm.trans h2
    simp only [trace_neg, trace_smul, smul_eq_mul] at h3
    apply ih
    have h5 : (-2 * Complex.I) * trace (vol (dl N)) = 0 := by linear_combination h3
    exact (mul_eq_zero.1 h5).resolve_left (by simp)

lemma tr_class {N : ℕ} {ν K : Type} [Fintype ν] [DecidableEq ν] [Fintype K] [DecidableEq K]
    (g : Fin (2 * N + 1) → Matrix ν ν ℂ) (ε : K → ℂ)
    (u : K → Matrix ν (DT N) ℂ) (v : K → Matrix (DT N) ν ℂ) (hε : ∀ k, ε k = 1 ∨ ε k = -1)
    (vu : ∀ k l, v k * u l = if k = l then 1 else 0) (uv : ∑ k, u k * v k = 1)
    (hu : ∀ i k, g i * u k = ε k • (u k * dl N i)) :
    trace (vol g) = (∑ k, ε k) * trace (vol (dl N)) := by
  have h1 : vol g = ∑ k, ε k • (u k * vol (dl N) * v k) := by
    rw [← Matrix.mul_one (vol g), ← uv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, vol_int (ε k) (u k) _ g (dl N) fun i => hu i k, Matrix.smul_mul]
    congr 1
    rcases hε k with h | h <;> rw [h]
    · simp
    · rw [pow_succ, pow_mul]; norm_num
  rw [h1, trace_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [trace_smul, trace_mul_comm, ← Matrix.mul_assoc, vu, if_pos rfl, Matrix.one_mul, smul_eq_mul]

lemma dt_card (N : ℕ) : 0 < Fintype.card (DT N) := by
  induction N with
  | zero => exact Fintype.card_pos_iff.2 ⟨()⟩
  | succ N ih =>
    obtain ⟨x⟩ := Fintype.card_pos_iff.1 ih
    exact Fintype.card_pos_iff.2 ⟨Sum.inl x⟩

/-- Two Clifford families of the same size with the same trace of the volume element are conjugate. -/
lemma conj {N : ℕ} {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    (g : Fin (2 * N + 1) → Matrix ν ν ℂ) (g' : Fin (2 * N + 1) → Matrix μ μ ℂ) (hg : Cl g) (hg' : Cl g')
    (hc : Fintype.card ν = Fintype.card μ) (ht : trace (vol g) = trace (vol g')) :
    ∃ (P : Matrix ν μ ℂ) (Q : Matrix μ ν ℂ), P * Q = 1 ∧ Q * P = 1 ∧ ∀ i, g i * P = P * g' i := by
  classical
  obtain ⟨K, _, _, ε, u, v, hε, vu, uv, hu⟩ := classify N g hg
  obtain ⟨K', _, _, ε', u', v', hε', vu', uv', hu'⟩ := classify N g' hg'
  have t1 := tr_class g ε u v hε vu uv hu
  have t2 := tr_class g' ε' u' v' hε' vu' uv' hu'
  have s1 : ∑ k, ε k = ∑ k, ε' k := by
    rw [t1, t2] at ht
    exact mul_right_cancel₀ (tau_ne N) ht
  have card1 : ∀ {ν K : Type} [Fintype ν] [DecidableEq ν] [Fintype K] [DecidableEq K] (u : K → Matrix ν (DT N) ℂ)
      (v : K → Matrix (DT N) ν ℂ), (∀ k l, v k * u l = if k = l then 1 else 0) → ∑ k, u k * v k = 1 →
      (Fintype.card ν : ℂ) = Fintype.card K * Fintype.card (DT N) := by
    intro ν K _ _ _ _ u v h1 h2
    have h3 : trace (∑ k, u k * v k) = Fintype.card ν := by rw [h2, trace_one]
    rw [← h3, trace_sum]
    have h4 : ∀ k, trace (u k * v k) = Fintype.card (DT N) := fun k => by rw [trace_mul_comm, h1, if_pos rfl, trace_one]
    rw [Finset.sum_congr rfl fun k _ => h4 k, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have c1 : (Fintype.card K : ℂ) = Fintype.card K' := by
    have h1 := card1 u v vu uv
    have h2 := card1 u' v' vu' uv'
    rw [hc, h2] at h1
    exact (mul_right_cancel₀ (Nat.cast_ne_zero.2 (dt_card N).ne') h1).symm
  have cnt : ∀ {K : Type} [Fintype K] [DecidableEq K] (ε : K → ℂ), (∀ k, ε k = 1 ∨ ε k = -1) →
      2 * (Fintype.card {k // ε k = 1} : ℂ) = ∑ k, ε k + Fintype.card K := by
    intro K _ _ ε h
    have h1 : ∀ k, ε k = 2 * (if ε k = 1 then 1 else 0) - 1 := by
      intro k; rcases h k with h | h
      · rw [h, if_pos rfl]; norm_num
      · rw [h, if_neg (by norm_num)]; norm_num
    rw [Finset.sum_congr rfl fun k _ => h1 k, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
      Fintype.card_subtype, Finset.sum_const, Finset.card_univ]
    simp
  have c2 : Fintype.card {k // ε k = 1} = Fintype.card {k // ε' k = 1} := by
    have h1 := cnt ε hε
    have h2 := cnt ε' hε'
    rw [s1, c1, ← h2] at h1
    exact_mod_cast mul_left_cancel₀ two_ne_zero h1
  have c3 : Fintype.card {k // ¬ ε k = 1} = Fintype.card {k // ¬ ε' k = 1} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, c2, (by exact_mod_cast c1 : Fintype.card K = Fintype.card K')]
  let e1 := Fintype.equivOfCardEq c2
  let e2 := Fintype.equivOfCardEq c3
  let σ : K ≃ K' := (Equiv.sumCompl fun k => ε k = 1).symm.trans ((e1.sumCongr e2).trans (Equiv.sumCompl fun k => ε' k = 1))
  have hσ : ∀ k, ε' (σ k) = ε k := by
    intro k
    obtain ⟨x, rfl⟩ := (Equiv.sumCompl fun k => ε k = 1).surjective k
    rcases x with x | x
    · have : σ ((Equiv.sumCompl fun k => ε k = 1) (Sum.inl x)) = (e1 x).val := by simp [σ]
      rw [this, (e1 x).property]; exact x.property.symm
    · have : σ ((Equiv.sumCompl fun k => ε k = 1) (Sum.inr x)) = (e2 x).val := by simp [σ]
      rw [this, (hε' _).resolve_left (e2 x).property]; exact ((hε _).resolve_left x.property).symm
  have hv' : ∀ i l, v' l * g' i = ε' l • (dl N i * v' l) := by
    intro i l
    calc v' l * g' i = v' l * g' i * ∑ k, u' k * v' k := by rw [uv', Matrix.mul_one]
      _ = ∑ k, ε' k • (v' l * u' k * dl N i * v' k) := by
        rw [Matrix.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_assoc (v' l), ← Matrix.mul_assoc (g' i), hu', Matrix.smul_mul, Matrix.mul_smul]
        simp only [Matrix.mul_assoc]
      _ = _ := by
        rw [Finset.sum_eq_single_of_mem l (Finset.mem_univ l), vu', if_pos rfl, Matrix.one_mul]
        intro k _ hk
        rw [vu', if_neg hk.symm, Matrix.zero_mul, Matrix.zero_mul, smul_zero]
  refine ⟨∑ k, u k * v' (σ k), ∑ k, u' (σ k) * v k, ?_, ?_, fun i => ?_⟩
  · rw [Matrix.sum_mul, ← uv]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v' _), vu', if_pos rfl, Matrix.one_mul]
    · intro l _ hl
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v' _), vu', if_neg (fun h => hl (σ.injective h).symm), Matrix.zero_mul, Matrix.mul_zero]
  · rw [Matrix.sum_mul, ← uv', ← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_sum, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
    · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v _), vu, if_pos rfl, Matrix.one_mul]
    · intro l _ hl
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (v _), vu, if_neg (fun h => hl h.symm), Matrix.zero_mul, Matrix.mul_zero]
  · rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_assoc, hu, Matrix.mul_assoc (u k), hv', hσ, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
end Cx

end

section
lemma tr_prj0 {κ : Type} [Fintype κ] [DecidableEq κ] (C R S : Matrix κ κ ℝ) (hs : S3 R S) (cR : C * R = R * C) (t : ℝ)
    (g1 : trace (C * R) = t) (g2 : trace (C * (R * R)) = t) :
    trace (C * prj true R S) = trace (C * prj false R S) + t := by
  obtain ⟨r3, t2, tr⟩ := hs
  have r3' : R * (R * R) = 1 := by rw [← Matrix.mul_assoc, r3]
  have k1 : trace (C * (S * R)) = trace (C * S) := by
    calc trace (C * (S * R)) = trace (C * R * (R * S)) := by rw [tr]; simp only [Matrix.mul_assoc]
      _ = trace (R * (C * (R * S))) := by rw [cR]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (S * R))) := by rw [trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (R * R) * S)) := by rw [tr]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [r3', Matrix.one_mul]
  have k2 : trace (C * (S * (R * R))) = trace (C * S) := by
    calc trace (C * (S * (R * R))) = trace (R * (C * (S * R))) := by rw [trace_mul_comm R]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (S * R))) := by rw [← Matrix.mul_assoc, ← cR]; simp only [Matrix.mul_assoc]
      _ = trace (C * (R * (R * R) * S)) := by rw [tr]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [r3', Matrix.one_mul]
  have e : C * prj false R S = (1 / 2 : ℝ) • (C + C * S - (1 / 3 : ℝ) • (C + C * R + C * (R * R))
        - (1 / 3 : ℝ) • (C * S + C * (S * R) + C * (S * (R * R)))) := by
    simp only [prj, ex, one_pow, one_smul, mul_smul_comm, smul_mul_assoc, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul]
    module
  have e' : C * prj true R S = (1 / 3 : ℝ) • (C + C * R + C * (R * R)) := by
    simp only [prj, ex, one_pow, one_smul, mul_smul_comm, mul_add, mul_one]
  rw [e, e']
  simp only [trace_smul, trace_sub, trace_add, k1, k2, g1, g2, smul_eq_mul]
  ring

section
variable {κ : Type} [Fintype κ] [DecidableEq κ]

lemma tr_one_prj {γ : Matrix κ κ ℝ} (hγ : γ * γ = 1) :
    trace (prj true (Rt γ) (St γ)) = trace (prj false (Rt γ) (St γ)) + Fintype.card κ := by
  have h := tr_prj0 1 (Rt γ) (St γ) (S3_gr hγ) (by rw [one_mul, mul_one]) (Fintype.card κ) ?_ ?_
  · rwa [one_mul, one_mul] at h
  · rw [one_mul, Rt, sg, add_mul, trace_add, tr_ro, tr_ro, one_mul, one_mul, hγ, one_mul, ← trace_add, pm, trace_one]
  · rw [one_mul, Rt2 hγ]
    simp only [add_mul, trace_add, tr_ro2, one_mul]
    rw [p2 hγ, m2 hγ, Matrix.mul_assoc, Matrix.mul_assoc, pm0 hγ, mp0 hγ, mul_zero, trace_zero, add_zero, add_zero, ← trace_add,
      pm, trace_one]
end

lemma vol_map {m : ℕ} {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin m → Matrix ν ν ℝ) :
    Cx.vol (fun i => Complex.ofRealHom.mapMatrix (g i)) = Complex.ofRealHom.mapMatrix (vol g) := by
  rw [Cx.vol, vol, map_list_prod, List.map_ofFn]; rfl

/-- Real families that are conjugate over the complex numbers are conjugate over the reals. -/
lemma real_conj {M : ℕ} {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    (g : Fin M → Matrix ν ν ℝ) (g' : Fin M → Matrix μ μ ℝ) (hc : Fintype.card ν = Fintype.card μ)
    (P : Matrix ν μ ℂ) (Q : Matrix μ ν ℂ) (h1 : P * Q = 1)
    (hg : ∀ i, (g i).map (fun x : ℝ => (x : ℂ)) * P = P * (g' i).map (fun x : ℝ => (x : ℂ))) :
    ∃ (A : Matrix ν μ ℝ) (B : Matrix μ ν ℝ), A * B = 1 ∧ B * A = 1 ∧ ∀ i, g i * A = A * g' i := by
  let e := Fintype.equivOfCardEq hc
  let X : Matrix ν μ ℝ := P.map Complex.re
  let Y : Matrix ν μ ℝ := P.map Complex.im
  have hX : ∀ i, g i * X = X * g' i := by
    intro i; ext a b
    have := congrArg Complex.re (congrFun (congrFun (hg i) a) b)
    simpa [Matrix.mul_apply, Complex.re_sum, X] using this
  have hY : ∀ i, g i * Y = Y * g' i := by
    intro i; ext a b
    have := congrArg Complex.im (congrFun (congrFun (hg i) a) b)
    simpa [Matrix.mul_apply, Complex.im_sum, Y] using this
  let Z : Matrix ν ν (Polynomial ℝ) := Matrix.of fun a b => Polynomial.C (X a (e b)) + Polynomial.X * Polynomial.C (Y a (e b))
  have ev : ∀ t : ℝ, Z.det.eval t = ((X + t • Y).submatrix id e).det := by
    intro t
    have := RingHom.map_det (Polynomial.evalRingHom t) Z
    refine this.trans (congrArg _ ?_)
    ext a b; simp only [Z, RingHom.mapMatrix_apply, Matrix.map_apply, of_apply, map_add, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X, submatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, id, Polynomial.eval_add, Polynomial.eval_mul]
  have h2 : Polynomial.aeval Complex.I Z.det = (P.submatrix id e).det := by
    have := RingHom.map_det (Polynomial.aeval (R := ℝ) Complex.I).toRingHom Z
    refine this.trans (congrArg _ ?_)
    ext a b
    have : (((P a (e b)).re : ℝ) : ℂ) + Complex.I * (((P a (e b)).im : ℝ) : ℂ) = P a (e b) := by
      rw [mul_comm]; exact Complex.re_add_im _
    simpa [Z, X, Y] using this
  have h3 : (P.submatrix id e).det ≠ 0 := by
    have : P.submatrix id e * Q.submatrix e id = 1 := by rw [submatrix_mul_equiv, h1, submatrix_id_id]
    exact ((isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ this)).ne_zero
  have h4 : ∃ t : ℝ, Z.det.eval t ≠ 0 := by
    by_contra h
    have h5 : Z.det = 0 := Polynomial.funext fun t => by
      by_contra h6; exact h ⟨t, by simpa using h6⟩
    rw [h5, map_zero] at h2
    exact h3 h2.symm
  obtain ⟨t, ht⟩ := h4
  rw [ev] at ht
  let A := X + t • Y
  let A' := A.submatrix id e
  have hA : A = A'.submatrix id e.symm := by ext a b; simp [A']
  have h5 : A * (A'⁻¹).submatrix e.symm id = 1 := by
    rw [hA, submatrix_mul_equiv, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 ht), submatrix_id_id]
  refine ⟨A, (A'⁻¹).submatrix e.symm id, h5, (mul_eq_one_comm_of_equiv e).1 h5, fun i => ?_⟩
  change g i * (X + t • Y) = (X + t • Y) * g' i
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hX, hY]

section
variable {N : ℕ} {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Sp N → Matrix κ κ ℝ) → M} (H : IsCl (Sp N) M cl)
include H

/-- Clifford bundles are classified by the size and the trace of the volume element. -/
lemma cliff_eq {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ]
    (g : Fin (2 * N + 1) → Matrix ν ν ℝ) (g' : Fin (2 * N + 1) → Matrix μ μ ℝ) (hg : Cl g) (hg' : Cl g')
    (hc : Fintype.card ν = Fintype.card μ) (ht : trace (vol g) = trace (vol g')) :
    cl ν (fun a => pp (lc g a.val)) = cl μ (fun a => pp (lc g' a.val)) := by
  have hC : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℝ), Cl g →
      Cx.Cl fun i => Complex.ofRealHom.mapMatrix (g i) := by
    intro ν _ _ g h
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · beta_reduce; rw [← map_mul, h.1, map_one]
    · beta_reduce; rw [← map_mul, h.2 i j hij, map_neg, map_mul]
  have tC : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℝ),
      trace (Cx.vol fun i => Complex.ofRealHom.mapMatrix (g i)) = ((trace (vol g) : ℝ) : ℂ) := by
    intro ν _ _ g
    rw [vol_map]; simp [trace]
  obtain ⟨P, Q, PQ, -, hP⟩ := Cx.conj _ _ (hC g hg) (hC g' hg') hc (by rw [tC, tC, ht])
  obtain ⟨A, B, AB, BA, hA⟩ := real_conj g g' hc P Q PQ hP
  have hl : ∀ a, pp (lc g a) * A = A * pp (lc g' a) := by
    intro a
    have : lc g a * A = A * lc g' a := by
      simp only [lc, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hA]
    simp only [pp, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, this, Matrix.one_mul, Matrix.mul_one]
  have c1 := (pp_cont _ (lcS (N := N) g)).1
  have i1 : ∀ a : Sp N, pp (lc g a.val) * pp (lc g a.val) = pp (lc g a.val) := fun a => p2 (lc_one H g hg a)
  refine (H.1 _ _ _ _ c1 i1 (pp_cont _ (lcS g')).1 fun a => p2 (lc_one H g' hg' a)).2
    ⟨fun a => pp (lc g a.val) * A, fun a => B * pp (lc g a.val), c1.matrix_mul continuous_const,
      continuous_const.matrix_mul c1, fun a => ?_, fun a => ?_⟩
  · beta_reduce
    calc _ = pp (lc g a.val) * (A * B) * pp (lc g a.val) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [AB, Matrix.mul_one, i1]
  · beta_reduce
    calc _ = B * (pp (lc g a.val) * pp (lc g a.val)) * A := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [i1, Matrix.mul_assoc, hl, ← Matrix.mul_assoc, BA, Matrix.one_mul]
end

section
variable {κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] {m : ℕ}

lemma ten_cl (g : Fin m → Matrix κ κ ℝ) (hg : Cl g) (S : Matrix ι ι ℝ) (hS : S * S = 1) : Cl fun i => g i ⊗ₖ S := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · beta_reduce; rw [← mul_kronecker_mul, hg.1, hS, one_kronecker_one]
  · beta_reduce; rw [← mul_kronecker_mul, ← mul_kronecker_mul, hg.2 i j h, hS]; ext a b; simp [kroneckerMap_apply]

lemma ten_vol (S : Matrix ι ι ℝ) : ∀ (m : ℕ) (g : Fin m → Matrix κ κ ℝ), vol (fun i => g i ⊗ₖ S) = vol g ⊗ₖ (S ^ m) := by
  intro m
  induction m with
  | zero => intro g; simp [vol]
  | succ m ih =>
    intro g
    have h1 := ih (fun i => g i.succ)
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [h1, ← mul_kronecker_mul, pow_succ']

lemma ten_tr {N : ℕ} (g : Fin (2 * N + 1) → Matrix κ κ ℝ) (S : Matrix ι ι ℝ) (hS : S * S = 1) :
    trace (vol fun i => g i ⊗ₖ S) = trace (vol g) * trace S := by
  rw [ten_vol, trace_kronecker, pow_succ, pow_mul, pow_two, hS, one_pow, one_mul]

lemma ten_lc (g : Fin m → Matrix κ κ ℝ) (S : Matrix ι ι ℝ) (a : Fin m → ℝ) : lc (fun i => g i ⊗ₖ S) a = lc g a ⊗ₖ S := by
  ext i j
  simp only [lc, Matrix.sum_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, Finset.sum_mul, mul_assoc]

lemma blk_cl (g : Fin m → Matrix κ κ ℝ) (hg : Cl g) (g' : Fin m → Matrix ι ι ℝ) (hg' : Cl g') :
    Cl fun i => (fromBlocks (g i) 0 0 (g' i) : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ) := by
  refine ⟨fun i => ?_, fun i j h => ?_⟩
  · beta_reduce; rw [fromBlocks_multiply, hg.1, hg'.1, ← fromBlocks_one]; simp
  · beta_reduce; rw [fromBlocks_multiply, fromBlocks_multiply, hg.2 i j h, hg'.2 i j h, fromBlocks_neg]; simp

lemma blk_vol : ∀ (m : ℕ) (g : Fin m → Matrix κ κ ℝ) (g' : Fin m → Matrix ι ι ℝ),
    vol (fun i => (fromBlocks (g i) 0 0 (g' i) : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ)) = fromBlocks (vol g) 0 0 (vol g') := by
  intro m
  induction m with
  | zero => intro g g'; simp [vol, fromBlocks_one]
  | succ m ih =>
    intro g g'
    have h1 := ih (fun i => g i.succ) (fun i => g' i.succ)
    simp only [vol, List.ofFn_succ, List.prod_cons] at h1 ⊢
    rw [h1, fromBlocks_multiply]; simp

lemma blk_lc (g : Fin m → Matrix κ κ ℝ) (g' : Fin m → Matrix ι ι ℝ) (a : Fin m → ℝ) :
    pp (lc (fun i => (fromBlocks (g i) 0 0 (g' i) : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ)) a) = fromBlocks (pp (lc g a)) 0 0 (pp (lc g' a)) := by
  have : lc (fun i => (fromBlocks (g i) 0 0 (g' i) : Matrix (κ ⊕ ι) (κ ⊕ ι) ℝ)) a = fromBlocks (lc g a) 0 0 (lc g' a) := by
    ext (i | i) (j | j) <;> simp [lc, Matrix.sum_apply]
  rw [this, pp, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]; simp [pp]
end

section
variable {X : Type} [TopologicalSpace X] {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℝ) → M} (H : IsCl X M cl)
    {κ : Type} [Fintype κ] [DecidableEq κ]
include H

/-- A hyperbolic Clifford bundle is trivial. -/
lemma cl_hyp (h : ℕ) (x : X → Matrix κ κ ℝ) (hx : Continuous x) (xx : ∀ c, x c * x c = 1) :
    ∃ n : ℕ, cl (κ × (Fin h ⊕ Fin h)) (fun c => pp (x c ⊗ₖ (fromBlocks 1 0 0 (-1) : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ))) =
      cl (Fin n) (fun _ => 1) := by
  let S : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ := fromBlocks 1 0 0 (-1)
  let P : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ := fromBlocks 1 0 0 0
  let Q : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ := fromBlocks 0 0 0 1
  let V : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ := fromBlocks 0 0 1 0
  let W : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ := fromBlocks 0 1 0 0
  have SS : S * S = 1 := by simp only [S, fromBlocks_multiply]; rw [← fromBlocks_one]; simp
  have PP : P * P = P := by simp [P, fromBlocks_multiply]
  have VW : V * W = Q := by simp [V, W, Q, fromBlocks_multiply]
  have WV : W * V = P := by simp [V, W, P, fromBlocks_multiply]
  have e1 : (1 : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ) = P + Q := by
    rw [← fromBlocks_one]; simp only [P, Q, fromBlocks_add]; simp
  have e2 : S = P - Q := by simp only [S, P, Q, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]; simp
  have pS : ∀ c, pp (x c ⊗ₖ S) = pp (x c) ⊗ₖ P + mm (x c) ⊗ₖ Q := by
    intro c
    have e3 : (1 : Matrix (κ × (Fin h ⊕ Fin h)) (κ × (Fin h ⊕ Fin h)) ℝ) = 1 ⊗ₖ (P + Q) := by rw [← e1, one_kronecker_one]
    rw [pp, e3, e2]
    ext i j
    simp only [pp, mm, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, kroneckerMap_apply, smul_eq_mul]; ring
  have xS : ∀ c, (x c ⊗ₖ S) * (x c ⊗ₖ S) = 1 := fun c => by rw [← mul_kronecker_mul, xx, SS, one_kronecker_one]
  have cS : Continuous fun c => x c ⊗ₖ S := continuous_matrix fun i j => (hx.matrix_elem _ _).mul continuous_const
  obtain ⟨n, hn⟩ := cl_const H ((1 : Matrix κ κ ℝ) ⊗ₖ P) (by rw [← mul_kronecker_mul, PP, one_mul])
  refine ⟨n, ?_⟩
  rw [← hn]
  have cp := pp_cont x hx
  have ct : ∀ K L : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ, Continuous fun c => pp (x c) ⊗ₖ K + mm (x c) ⊗ₖ L := fun K L =>
    (continuous_matrix fun i j => (cp.1.matrix_elem _ _).mul continuous_const).add
      (continuous_matrix fun i j => (cp.2.matrix_elem _ _).mul continuous_const)
  refine (H.1 _ _ _ _ (pp_cont _ cS).1 (fun c => p2 (xS c)) continuous_const
    (fun c => by rw [← mul_kronecker_mul, PP, one_mul])).2 ⟨fun c => pp (x c) ⊗ₖ P + mm (x c) ⊗ₖ V,
      fun c => pp (x c) ⊗ₖ P + mm (x c) ⊗ₖ W, ct _ _, ct _ _, fun c => ?_, fun c => ?_⟩
  · refine Eq.trans ?_ (pS c).symm
    simp only [mul_add, add_mul, ← mul_kronecker_mul, p2 (xx c), m2 (xx c), pm0 (xx c), mp0 (xx c), PP, VW, zero_kronecker,
      add_zero, zero_add]
  · beta_reduce
    simp only [mul_add, add_mul, ← mul_kronecker_mul, p2 (xx c), m2 (xx c), pm0 (xx c), mp0 (xx c), PP, WV, zero_kronecker,
      add_zero, zero_add]
    rw [← add_kronecker, pm]
end

end

section
/-- The two functors on the third tensor power. -/
noncomputable def TT {X κ : Type} [Fintype κ] [DecidableEq κ] (z : Bool) (e : X → Matrix κ κ ℝ) :
    X → Matrix (κ × κ × κ) (κ × κ × κ) ℝ :=
  match z with
  | true => (fun c => (Matrix.of fun p q : κ × κ × κ => (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2) + (1 : ℝ) * (e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1)) + (1 : ℝ) ^ 2 * (e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1))) / 3 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))
  | false => (fun c => (Matrix.of fun p q : κ × κ × κ => (2 * (e c p.1 q.1 * (e c p.2.1 q.2.1 * e c p.2.2 q.2.2)) + 2 * (e c p.1 q.2.1 * (e c p.2.1 q.1 * e c p.2.2 q.2.2)) - e c p.1 q.2.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.1) - e c p.1 q.2.2 * (e c p.2.1 q.1 * e c p.2.2 q.2.1) - e c p.1 q.2.2 * (e c p.2.1 q.2.1 * e c p.2.2 q.1) - e c p.1 q.1 * (e c p.2.1 q.2.2 * e c p.2.2 q.2.1)) / 6 : Matrix (κ × κ × κ) (κ × κ × κ) ℝ))

section
variable {X : Type} [TopologicalSpace X] {κ μ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
lemma TT_cont (z : Bool) (e : X → Matrix κ κ ℝ) (h : Continuous e) : Continuous (TT z e) := by
  cases z
  · exact cb_cont e h
  · exact cu_cont 1 e h
lemma TT_id (z : Bool) (e : X → Matrix κ κ ℝ) (h : (∀ c, e c * e c = e c)) : (∀ c, (TT z e) c * (TT z e) c = (TT z e) c) := by
  cases z
  · exact cb_id e h
  · exact cu_id 1 (one_pow 3) e h
lemma TT_iso (z : Bool) (e : X → Matrix κ κ ℝ) (f : X → Matrix μ μ ℝ) (h : (∃ (u : X → Matrix κ μ ℝ) (v : X → Matrix μ κ ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ ∀ c, v c * u c = f c)) :
    (∃ (u : X → Matrix (κ × κ × κ) (μ × μ × μ) ℝ) (v : X → Matrix (μ × μ × μ) (κ × κ × κ) ℝ), Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (TT z e) c) ∧ ∀ c, v c * u c = (TT z f) c) := by
  cases z
  · exact cb_iso e f h
  · exact cu_iso 1 (one_pow 3) e f h
end

lemma cut_id {κ : Type} [Fintype κ] [DecidableEq κ] (z : Bool) (R T : Matrix κ κ ℝ) (hs : S3 R T)
    (P : Matrix κ κ ℝ) (hP : P * P = P) (h : R * P = P * R) (h' : T * P = P * T) :
    P * prj z R T * (P * prj z R T) = P * prj z R T := by
  calc _ = P * (prj z R T * P) * prj z R T := by simp only [Matrix.mul_assoc]
    _ = P * P * (prj z R T * prj z R T) := by rw [prj_comm z _ _ _ _ _ h h']; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hP, prj_idem z R T hs]

section
variable {X : Type} [TopologicalSpace X] {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (X → Matrix κ κ ℝ) → M} (H : IsCl X M cl)
    {κ : Type} [Fintype κ] [DecidableEq κ]
include H

lemma cl_cu (z : Bool) (e : X → Matrix κ κ ℝ) (he : Continuous e) (ie : (∀ c, e c * e c = e c)) :
    let ε : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fromBlocks 1 0 0 (-1)
    let A : X → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fun c => fromBlocks (e c) 0 0 0
    cl ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) (fun c => t3 (A c) (A c) (A c) * prj z (Rt ε) (St ε)) = cl (κ × κ × κ) (TT z e) := by
  intro ε A
  have Ac : Continuous A := he.matrix_fromBlocks continuous_const continuous_const continuous_const
  have iA : ∀ c, A c * A c = A c := fun c => by simp only [A, fromBlocks_multiply, ie]; simp
  have Ae : ∀ c, A c * ε = A c := fun c => by simp only [A, ε, fromBlocks_multiply]; simp
  have Ap : ∀ c, A c * pp ε = A c := fun c => by simp only [pp, mul_smul_comm, mul_add, mul_one, Ae]; module
  have Am : ∀ c, A c * mm ε = 0 := fun c => by simp only [mm, mul_smul_comm, mul_sub, mul_one, Ae]; module
  have t1 : ∀ c, t3 (A c) (A c) (A c) * Rt ε = t3 (A c) (A c) (A c) * ro _ := fun c => by
    rw [Rt, ← Matrix.mul_assoc, sg, mul_add, t3_mul, t3_mul, Ap, Am, t3_z3, add_zero, mul_one]
  have t2 : ∀ c, t3 (A c) (A c) (A c) * St ε = t3 (A c) (A c) (A c) * swp _ := fun c => by
    rw [St, ← Matrix.mul_assoc, ks, mul_add, t3_mul, t3_mul, Ap, Am, t3_z1, add_zero, mul_one]
  have h1 : (fun c => t3 (A c) (A c) (A c) * prj z (Rt ε) (St ε)) = TT z A := by
    funext c
    refine (prj_eq z _ _ _ _ _ (t1 c) (t2 c) (ro_t3 _ _ _) (swp_t3 _ _ _)).trans ?_
    cases z
    · exact (cb_eq A c).symm
    · exact (cu_eq 1 A c).symm
  rw [h1]
  refine (H.1 _ _ _ _ (TT_cont z A Ac) (TT_id z A iA) (TT_cont z e he) (TT_id z e ie)).2 (TT_iso z A e ?_)
  refine ⟨fun c => fromRows (e c) 0, fun c => fromCols (e c) 0, continuous_matrix ?_, continuous_matrix ?_, fun c => ?_, fun c => ?_⟩
  · rintro (i | i) j
    · exact he.matrix_elem i j
    · exact continuous_const
  · rintro i (j | j)
    · exact he.matrix_elem i j
    · exact continuous_const
  · beta_reduce; rw [fromRows_mul_fromCols, ie]; simp [A]
  · beta_reduce; rw [fromCols_mul_fromRows, ie]; simp
end

lemma vv_comm {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (ρε : Matrix α α ℝ) (ργ : Matrix β β ℝ)
    (s : ℝ) (D : Matrix α α ℝ) (Q : Matrix β α ℝ) (Q' : Matrix α β ℝ) (Ep Em : Matrix α α ℝ) (Γ P : Matrix β β ℝ)
    (rD : ρε * D = D * ρε) (rEp : ρε * Ep = Ep * ρε) (rEm : ρε * Em = Em * ρε) (rQ : ργ * Q = Q * ρε)
    (rQ' : ρε * Q' = Q' * ργ) (rp : ργ * pp Γ = pp Γ * ργ) (rm : ργ * mm Γ = mm Γ * ργ) (rP : ργ * P = P * ργ) :
    fromBlocks ρε 0 0 ργ * vv s D Q Q' Ep Em Γ P = vv s D Q Q' Ep Em Γ P * fromBlocks ρε 0 0 ργ ∧
    fromBlocks ρε 0 0 ργ * uu s D Q Q' Ep Em Γ P = uu s D Q Q' Ep Em Γ P * fromBlocks ρε 0 0 ργ := by
  constructor
  · simp only [vv, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, rD, Matrix.mul_assoc, rEp, Matrix.mul_assoc]
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, rQ', Matrix.mul_assoc, rm, Matrix.mul_assoc]
    · rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, rP, Matrix.mul_assoc, ← Matrix.mul_assoc (ργ), rp,
        Matrix.mul_assoc (pp Γ), rQ]; simp only [Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, rP, Matrix.mul_assoc, rm, Matrix.mul_assoc]
  · simp only [uu, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [← Matrix.mul_assoc, rD, Matrix.mul_assoc, rEm, Matrix.mul_assoc]
    · rw [Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, rQ', Matrix.mul_assoc, ← Matrix.mul_assoc (ργ), rp,
        Matrix.mul_assoc (pp Γ), rP]; simp only [Matrix.mul_assoc]
    · rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, rm, Matrix.mul_assoc, rQ, Matrix.mul_assoc]
    · rw [← Matrix.mul_assoc, rm, Matrix.mul_assoc, rP, Matrix.mul_assoc]

section
variable {N : ℕ} {M : Type} [AddCommMonoid M]
    {cl : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], (Sp N → Matrix κ κ ℝ) → M} (H : IsCl (Sp N) M cl)
include H

/-- The Clifford bundle on the range of a projection. -/
lemma cl_part {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr : r * r = 1 / 3) (g : Fin (2 * N + 1) → Matrix κ κ ℝ)
    (hg : Cl g) (z : Bool) :
    ∃ (m : ℕ) (ρ : Fin (2 * N + 1) → Matrix (Fin m) (Fin m) ℝ), Cl ρ ∧
      cl (κ × κ × κ) (fun a => pp (lc (gg r g) a.val) * prj z (Rt (g 0)) (St (g 0))) = cl (Fin m) (fun a => pp (lc ρ a.val)) ∧
      trace (vol ρ) = trace (vol (gg r g) * prj z (Rt (g 0)) (St (g 0))) ∧ (m : ℝ) = trace (prj z (Rt (g 0)) (St (g 0))) := by
  have hG := gg_cl r hr g hg
  have ce := fun i => prj_comm z _ _ _ _ _ (gg_R r g hg i).1 (gg_R r g hg i).2
  have ee := prj_idem z _ _ (S3_gr (hg.1 0))
  generalize prj z (Rt (g 0)) (St (g 0)) = E at *
  obtain ⟨m, U, V, UV, VU⟩ := factor E ee
  have EU : E * U = U := by rw [← UV, Matrix.mul_assoc, VU, Matrix.mul_one]
  have VE : V * E = V := by rw [← UV, ← Matrix.mul_assoc, VU, Matrix.one_mul]
  let ρ : Fin (2 * N + 1) → Matrix (Fin m) (Fin m) ℝ := fun i => V * gg r g i * U
  have Uρ : ∀ i, gg r g i * U = U * ρ i := by
    intro i
    calc gg r g i * U = gg r g i * E * U := by rw [Matrix.mul_assoc, EU]
      _ = U * V * gg r g i * U := by rw [← ce, UV]
      _ = _ := by simp only [ρ, Matrix.mul_assoc]
  have hm : ∀ i j, ρ i * ρ j = V * (gg r g i * gg r g j) * U := by
    intro i j
    calc ρ i * ρ j = V * gg r g i * (U * ρ j) := by simp only [ρ, Matrix.mul_assoc]
      _ = _ := by rw [← Uρ]; simp only [Matrix.mul_assoc]
  have hρ : Cl ρ := by
    refine ⟨fun i => by rw [hm, hG.1, Matrix.mul_one, VU], fun i j h => by
      rw [hm, hm, hG.2 i j h, Matrix.mul_neg, Matrix.neg_mul]⟩
  have hlc : ∀ a : Fin (2 * N + 1) → ℝ, V * lc (gg r g) a * U = lc ρ a := by
    intro a
    simp only [lc, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, ρ]
  have cl2 : ∀ a : Fin (2 * N + 1) → ℝ, E * lc (gg r g) a = lc (gg r g) a * E := by
    intro a
    simp only [lc, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, ce]
  have cp : ∀ a : Sp N, E * pp (lc (gg r g) a.val) = pp (lc (gg r g) a.val) * E := fun a => (comm_pp (cl2 a.val)).1
  have ip : ∀ a : Sp N, pp (lc (gg r g) a.val) * pp (lc (gg r g) a.val) = pp (lc (gg r g) a.val) := fun a =>
    p2 (lc_one H _ hG a)
  refine ⟨m, ρ, hρ, ?_, ?_, ?_⟩
  · have pc := (pp_cont _ (lcS (N := N) (gg r g))).1
    refine (H.1 _ _ _ _ (pc.matrix_mul continuous_const) (fun a => ?_) (pp_cont _ (lcS ρ)).1
      (fun a => p2 (lc_one H _ hρ a))).2 ⟨fun a => pp (lc (gg r g) a.val) * U, fun a => V * pp (lc (gg r g) a.val),
        pc.matrix_mul continuous_const, continuous_const.matrix_mul pc, fun a => ?_, fun a => ?_⟩
    · beta_reduce
      calc _ = pp (lc (gg r g) a.val) * (E * pp (lc (gg r g) a.val)) * E := by simp only [Matrix.mul_assoc]
        _ = pp (lc (gg r g) a.val) * pp (lc (gg r g) a.val) * (E * E) := by rw [cp]; simp only [Matrix.mul_assoc]
        _ = _ := by rw [ip, ee]
    · beta_reduce
      calc _ = pp (lc (gg r g) a.val) * (U * V * pp (lc (gg r g) a.val)) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [UV, cp, ← Matrix.mul_assoc, ip]
    · beta_reduce
      calc _ = V * (pp (lc (gg r g) a.val) * pp (lc (gg r g) a.val)) * U := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [ip]
          simp only [pp, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, VU, hlc]
  · have h3 := vol_int 1 U _ (gg r g) ρ fun i => by rw [one_smul]; exact Uρ i
    rw [one_pow, one_smul] at h3
    rw [← UV, ← Matrix.mul_assoc, trace_mul_comm, h3, ← Matrix.mul_assoc, VU, Matrix.one_mul]
  · rw [← UV, trace_mul_comm, VU, trace_one, Fintype.card_fin]

set_option maxHeartbeats 1600000 in
/-- The class equation in the range of a projection. -/
lemma step {κ : Type} [Fintype κ] [DecidableEq κ] (r : ℝ) (hr : r * r = 1 / 3) (g : Fin (2 * N + 1) → Matrix κ κ ℝ)
    (hg : Cl g) : ∃ f1 f2 : M, (∃ f1' : M, ∃ n : ℕ, f1 + f1' = cl (Fin n) (fun _ => 1)) ∧
      (∃ f2' : M, ∃ n : ℕ, f2 + f2' = cl (Fin n) (fun _ => 1)) ∧
      ∀ z : Bool, ∃ k n : ℕ,
        cl (κ × κ × κ) (TT z (fun a : Sp N => pp (lc g a.val))) + f1 + cl (Fin k) (fun _ => 1) =
        cl (Fin n) (fun _ => 1) + f2 + cl (κ × κ × κ) (fun a => pp (lc (gg r g) a.val) * prj z (Rt (g 0)) (St (g 0))) := by
  have hG := hg.1 0
  have ho : ∀ i : Fin (2 * N), g 0 * g i.succ = -(g i.succ * g 0) := fun i => hg.2 _ _ (Fin.succ_ne_zero _).symm
  let γ := g 0
  let y : Fin (2 * N) → Matrix κ κ ℝ := fun i => g i.succ
  have hy : Cl y := ⟨fun i => hg.1 _, fun i j h => hg.2 _ _ fun h' => h (Fin.succ_injective _ h')⟩
  let x : Sp N → Matrix κ κ ℝ := fun a => lc y fun i => a.val i.succ
  let s : Sp N → ℝ := fun a => √((1 + a.val 0) / 2)
  have nrm : ∀ a : Sp N, a.val 0 * a.val 0 + ∑ i : Fin (2 * N), a.val i.succ * a.val i.succ = 1 := fun a => by
    have := a.property
    rw [dotProduct, Fin.sum_univ_succ] at this; exact this
  have nn : ∀ a : Sp N, 0 ≤ ∑ i : Fin (2 * N), a.val i.succ * a.val i.succ := fun a =>
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have lo : ∀ a : Sp N, 0 ≤ (1 + a.val 0) / 2 := fun a => by nlinarith [nrm a, nn a]
  have hi : ∀ a : Sp N, (1 + a.val 0) / 2 ≤ 1 := fun a => by nlinarith [nrm a, nn a]
  have s2 : ∀ a, s a ^ 2 = (1 + a.val 0) / 2 := fun a => Real.sq_sqrt (lo a)
  have s2' : ∀ a, 2 * s a ^ 2 - 1 = a.val 0 := fun a => by rw [s2]; ring
  have hx : ∀ a, γ * x a = -(x a * γ) := fun a => by
    simp only [x, lc, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, y, γ, ho, smul_neg, Finset.sum_neg_distrib]
  have hx' : ∀ a, x a * γ = -(γ * x a) := fun a => by rw [hx, neg_neg]
  have hxx : ∀ a, x a * x a = (4 * s a ^ 2 * (1 - s a ^ 2)) • 1 := fun a => by
    rw [lc_sq y hy]; congr 1
    have h1 : 4 * s a ^ 2 * (1 - s a ^ 2) = 1 - a.val 0 * a.val 0 := by rw [s2]; ring
    rw [h1]
    have := nrm a
    rw [dotProduct]; linarith
  have x0 : ∀ a, s a = 0 → x a = 0 := fun a h => by
    have h1 : a.val 0 = -1 := by
      have h2 := s2' a
      rw [h] at h2
      rw [← h2]; ring
    have h2 : ∑ i : Fin (2 * N), a.val i.succ * a.val i.succ = 0 := by have := nrm a; rw [h1] at this; linarith
    have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg _).1 h2
    refine Finset.sum_eq_zero fun i _ => ?_
    beta_reduce
    rw [mul_self_eq_zero.1 (h3 i (Finset.mem_univ i))]; simp
  have a0c : Continuous fun a : Sp N => a.val 0 := (continuous_apply 0).comp continuous_subtype_val
  have sc : Continuous s := Real.continuous_sqrt.comp ((continuous_const.add a0c).div_const 2)
  have xc : Continuous x := (lc_cont y).comp (continuous_pi fun i => (continuous_apply i.succ).comp continuous_subtype_val)
  have t0 : ∀ a : Sp N, x a + (2 * s a ^ 2 - 1) • γ = lc g a.val := fun a => by
    rw [s2', lc, Fin.sum_univ_succ, add_comm]; rfl
  have T0 : ∀ a : Sp N, CC r γ (x a) + (2 * s a ^ 2 - 1) • t3 γ γ γ = lc (gg r g) a.val := fun a => by
    rw [s2', lc, Fin.sum_univ_succ, add_comm]
    simp only [x, lc, CC_sum, gg, Fin.cons_zero, Fin.cons_succ]; rfl
  let e : Sp N → Matrix κ κ ℝ := fun a => pp (lc g a.val)
  have ec : Continuous e := (pp_cont _ (lcS g)).1
  let ε : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fromBlocks 1 0 0 (-1)
  let A : Sp N → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fun a => fromBlocks (e a) 0 0 0
  let B : Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fromBlocks 0 0 0 (mm γ)
  let h : Sp N → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ := fun a => fromBlocks 0 (e a * mm γ) (mm γ * e a) 0
  let q : Sp N → Matrix κ (κ ⊕ κ) ℝ := fun a => fromCols (pp γ * e a) (s a • mm γ)
  let q' : Sp N → Matrix (κ ⊕ κ) κ ℝ := fun a => fromRows (e a * pp γ) (s a • mm γ)
  have AB : ∀ a, A a + B = fromBlocks (e a) 0 0 (mm γ) := fun a => by simp only [A, B, fromBlocks_add]; simp
  have hε : ε * ε = 1 := eY
  have eA : ∀ a, ε * A a = A a := fun a => by simp only [ε, A, fromBlocks_multiply]; simp
  have Ae : ∀ a, A a * ε = A a := fun a => by simp only [ε, A, fromBlocks_multiply]; simp
  have eB : ε * B = -B := by simp only [ε, B, fromBlocks_multiply, fromBlocks_neg]; simp
  have Be : B * ε = -B := by simp only [ε, B, fromBlocks_multiply, fromBlocks_neg]; simp
  have eAc : ∀ a, ε * A a = A a * ε := fun a => by rw [eA, Ae]
  have eBc : ε * B = B * ε := by rw [eB, Be]
  have AB0 : ∀ a, A a * B = 0 := fun a => by simp only [A, B, fromBlocks_multiply]; simp
  have BA0 : ∀ a, B * A a = 0 := fun a => by simp only [A, B, fromBlocks_multiply]; simp
  have ie : ∀ a, e a * e a = e a := fun a => p2 (lc_one H g hg a)
  have iA : ∀ a, A a * A a = A a := fun a => by simp only [A, fromBlocks_multiply, ie]; simp
  have iB : B * B = B := by simp only [B, fromBlocks_multiply, m2 hG, γ]; simp
  have Ac : Continuous A := ec.matrix_fromBlocks continuous_const continuous_const continuous_const
  have hc : Continuous h := continuous_const.matrix_fromBlocks (ec.matrix_mul continuous_const)
    (continuous_const.matrix_mul ec) continuous_const
  have smc : Continuous fun a => s a • mm γ := Continuous.smul (f := s) (g := fun _ => mm γ) sc continuous_const
  have qc : Continuous q := continuous_matrix fun i j => by
    rcases j with j | j
    · exact (continuous_const.matrix_mul ec).matrix_elem i j
    · exact smc.matrix_elem i j
  have qc' : Continuous q' := continuous_matrix fun i j => by
    rcases i with i | i
    · exact (ec.matrix_mul continuous_const).matrix_elem i j
    · exact smc.matrix_elem i j
  have yd := fun a => ydata (s a) γ (x a) hG (hx' a) (hxx a)
  simp only [t0] at yd
  have cu := fun a => cubedata (s a) r hr γ (x a) ε (A a) B (h a) (q a) (q' a) hG (hx a) (hxx a) hε (eA a) eB
    (by rw [AB]; exact (yd a).2.1) (by rw [AB]; exact (yd a).2.2.1) (by rw [AB]; exact (yd a).2.2.2.1)
    (by rw [AB]; exact (yd a).2.2.2.2.1) (yd a).2.2.2.2.2.1 (by rw [AB]; exact (yd a).2.2.2.2.2.2.1)
    (by rw [AB]; exact (yd a).2.2.2.2.2.2.2.1) (by rw [AB]; exact (yd a).2.2.2.2.2.2.2.2.1)
    (yd a).2.2.2.2.2.2.2.2.2.1 (yd a).2.2.2.2.2.2.2.2.2.2.1 (yd a).2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [AB]; exact (yd a).2.2.2.2.2.2.2.2.2.2.2.2.1) (yd a).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (yd a).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  let δ : Sp N → ℝ := fun a => 1 - s a ^ 2 + s a ^ 8
  have δc : Continuous δ := (continuous_const.sub (sc.pow 2)).add (sc.pow 8)
  have δ0 : ∀ a, δ a ≠ 0 := fun a => by
    have h1 : δ a = 1 - (1 + a.val 0) / 2 + ((1 + a.val 0) / 2) ^ 4 := by
      have : s a ^ 8 = (s a ^ 2) ^ 4 := by ring
      simp only [δ]; rw [this, s2]
    rw [h1]
    refine ne_of_gt ?_
    have h2 := lo a; have h3 := hi a
    rcases h2.eq_or_lt with h4 | h4
    · rw [← h4]; norm_num
    · have := pow_pos h4 4; linarith
  let D := fun a => DD r ε (A a + B) (h a)
  let Q := fun a => t3 (q a) (q a) (q a)
  let Q' := fun a => t3 (q' a) (q' a) (q' a)
  let Ep := fun a => evp (A a) B
  let Em := fun a => evp B (A a)
  let Γ := t3 γ γ γ
  let P := fun a : Sp N => pp (lc (gg r g) a.val)
  have bg := fun a => big (s a) (δ a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (CC r γ (x a)) rfl (cu a).1 (cu a).2.1 (cu a).2.2.1
    (fun h => by rw [x0 a h]; simp only [CC, ct, t3_z1, t3_z2, t3_z3]; simp)
    (cu a).2.2.2.1 (cu a).2.2.2.2.1 (cu a).2.2.2.2.2.1 (cu a).2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.1
    (cu a).2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.1
    (cu a).2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (cu a).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have iEp := fun a => (cu a).2.2.2.2.2.2.1
  have iEm := fun a => (cu a).2.2.2.2.2.2.2.1
  have GG : Γ * Γ = 1 := by simp only [Γ, t3_mul]; rw [show γ * γ = 1 from hG, t3_one]
  have PE : ∀ a : Sp N, pp (CC r γ (x a) + (2 * s a ^ 2 - 1) • Γ) = P a := fun a => congrArg pp (T0 a)
  simp only [PE] at bg
  clear PE
  -- continuity
  have Pc : Continuous P := (pp_cont _ (lcS (gg r g))).1
  have Wc : Continuous fun a => A a + B := Ac.add continuous_const
  have Dc : Continuous D := by
    have h1 : Continuous fun a => t3 (h a) 1 1 := t3_cont hc continuous_const continuous_const
    have h2 : Continuous fun a => t3 ε (h a) 1 := t3_cont continuous_const hc continuous_const
    have h3 : Continuous fun a => t3 ε ε (h a) := t3_cont continuous_const continuous_const hc
    exact (((h1.add h2).add h3).matrix_mul (t3_cont Wc Wc Wc)).const_smul r
  have Qc : Continuous Q := t3_cont qc qc qc
  have Qc' : Continuous Q' := t3_cont qc' qc' qc'
  have Epc : Continuous Ep := (t3_cont Ac Ac Ac).add (((t3_cont Ac continuous_const continuous_const).add
    (t3_cont continuous_const continuous_const Ac)).add (t3_cont continuous_const Ac continuous_const))
  have Emc : Continuous Em := (t3_cont continuous_const continuous_const continuous_const).add
    (((t3_cont continuous_const Ac Ac).add (t3_cont Ac Ac continuous_const)).add (t3_cont Ac continuous_const Ac))
  have scm : ∀ {α β : Type} [Fintype α] [Fintype β] (F : Sp N → Matrix α β ℝ), Continuous F → Continuous fun a => s a • F a := by
    intro α β _ _ F hF; exact Continuous.smul (f := s) (g := F) sc hF
  have vc : Continuous fun a => vv (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) :=
    (Dc.matrix_mul Epc).matrix_fromBlocks (scm _ (Qc'.matrix_mul continuous_const))
      (Pc.matrix_mul (continuous_const.matrix_mul Qc)).neg (Pc.matrix_mul continuous_const)
  have uc : Continuous fun a => uu (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) :=
    (Dc.matrix_mul Emc).matrix_fromBlocks (Qc'.matrix_mul (continuous_const.matrix_mul Pc)).neg
      (scm _ (continuous_const.matrix_mul Qc)) (continuous_const.matrix_mul Pc)
  -- equivariance
  have rEp : ∀ a, Rt ε * Ep a = Ep a * Rt ε := fun a => Rt_ev _ _ (eAc a) eBc
  have rEm : ∀ a, Rt ε * Em a = Em a * Rt ε := fun a => Rt_ev _ _ eBc (eAc a)
  have rD : ∀ a, Rt ε * D a = D a * Rt ε := fun a => by
    obtain ⟨a1, a2, a3⟩ := Rt_ct hε (h a) (yd a).2.2.2.2.2.1
    have eW : ε * (A a + B) = (A a + B) * ε := by rw [mul_add, add_mul, eAc, eBc]
    have a4 := Rt_even _ _ _ eW eW eW
    simp only [D, DD, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (t3 _ _ _) (Rt ε), ← a4, ← Matrix.mul_assoc]; congr 1
    simp only [mul_add, add_mul, a1, a2, a3]; abel
  have sEp : ∀ a, St ε * Ep a = Ep a * St ε := fun a => St_ev _ _ (eAc a) eBc
  have sEm : ∀ a, St ε * Em a = Em a * St ε := fun a => St_ev _ _ eBc (eAc a)
  have sD : ∀ a, St ε * D a = D a * St ε := fun a => by
    obtain ⟨a1, a2, a3⟩ := St_ct hε (h a) (yd a).2.2.2.2.2.1
    have eW : ε * (A a + B) = (A a + B) * ε := by rw [mul_add, add_mul, eAc, eBc]
    have a4 := St_even _ _ (A a + B) eW eW
    simp only [D, DD, mul_smul_comm, smul_mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (t3 _ _ _) (St ε), ← a4, ← Matrix.mul_assoc]; congr 1
    simp only [mul_add, add_mul, a1, a2, a3]; abel
  have sQ : ∀ a, St γ * Q a = Q a * St ε := fun a => St_int _ (yd a).2.2.2.2.2.2.2.2.2.1
  have sQ' : ∀ a, St ε * Q' a = Q' a * St γ := fun a => St_int _ (yd a).2.2.2.2.2.2.2.2.2.2.1
  have sG : St γ * Γ = Γ * St γ := St_G
  have sT : ∀ a : Sp N, St γ * lc (gg r g) a.val = lc (gg r g) a.val * St γ := fun a => by
    rw [← T0, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, St_CC r hG _ (hx a), St_G]
  have sP : ∀ a, St γ * P a = P a * St γ := fun a => (comm_pp (sT a)).1
  have rQ : ∀ a, Rt γ * Q a = Q a * Rt ε := fun a => Rt_int _ (yd a).2.2.2.2.2.2.2.2.2.1
  have rQ' : ∀ a, Rt ε * Q' a = Q' a * Rt γ := fun a => Rt_int _ (yd a).2.2.2.2.2.2.2.2.2.2.1
  have rG : Rt γ * Γ = Γ * Rt γ := Rt_G
  have rT : ∀ a : Sp N, Rt γ * lc (gg r g) a.val = lc (gg r g) a.val * Rt γ := fun a => by
    rw [← T0, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, Rt_CC r hG _ (hx a), Rt_G]
  have rP : ∀ a, Rt γ * P a = P a * Rt γ := fun a => (comm_pp (rT a)).1
  obtain ⟨rp, rm⟩ := comm_pp rG
  obtain ⟨sp, sm⟩ := comm_pp sG
  clear cu yd t0 T0
  clear_value D Q Q' δ s
  let R : Matrix _ _ ℝ := fromBlocks (Rt ε) 0 0 (Rt γ)
  let T : Matrix _ _ ℝ := fromBlocks (St ε) 0 0 (St γ)
  have RT : S3 R T := S3_blk _ _ _ _ (S3_gr hε) (S3_gr hG)
  have cr := fun a => vv_comm (Rt ε) (Rt γ) (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) (rD a) (rEp a) (rEm a) (rQ a) (rQ' a) rp rm (rP a)
  have cs := fun a => vv_comm (St ε) (St γ) (s a) (D a) (Q a) (Q' a) (Ep a) (Em a) Γ (P a) (sD a) (sEp a) (sEm a) (sQ a) (sQ' a) sp sm (sP a)
  have c3 : ∀ {A B C : Sp N → Matrix (κ ⊕ κ) (κ ⊕ κ) ℝ}, (∀ a, A a * A a = A a) → (∀ a, B a * B a = B a) →
      (∀ a, C a * C a = C a) → ∀ a, t3 (A a) (B a) (C a) * t3 (A a) (B a) (C a) = t3 (A a) (B a) (C a) :=
    fun h1 h2 h3 a => by rw [t3_mul, h1, h2, h3]
  refine ⟨cl _ (fun a => t3 (A a) B B), cl _ (fun a => t3 B (A a) (A a)),
    cl_compl H _ (t3_cont Ac continuous_const continuous_const) (c3 iA (fun _ => iB) fun _ => iB),
    cl_compl H _ (t3_cont continuous_const Ac Ac) (c3 (fun _ => iB) iA iA), fun z => ?_⟩
  have cut := cut_iso (prj z R T) (prj_idem z R T RT) δ δc δ0 _ _ _ _ uc vc (fun a => (bg a).1) (fun a => (bg a).2)
    (fun a => prj_comm z _ _ _ _ _ (cr a).2 (cs a).2) (fun a => prj_comm z _ _ _ _ _ (cr a).1 (cs a).1)
  have e1 : ∀ (I : Sp N → Matrix ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) ((κ ⊕ κ) × (κ ⊕ κ) × (κ ⊕ κ)) ℝ)
      (J : Sp N → Matrix (κ × κ × κ) (κ × κ × κ) ℝ), (fun a => fromBlocks (I a) 0 0 (J a) * prj z R T) =
      fun a => fromBlocks (I a * prj z (Rt ε) (St ε)) 0 0 (J a * prj z (Rt γ) (St γ)) := by
    intro I J; funext a
    simp only [R, T, prj_blk, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
  rw [e1 Ep fun _ => mm Γ, e1 Em P] at cut
  have i1 := fun a => cut_id z _ _ (S3_gr hε) _ (iEp a) (rEp a) (sEp a)
  have i2 := fun a => cut_id z _ _ (S3_gr hε) _ (iEm a) (rEm a) (sEm a)
  have i3 := cut_id z _ _ (S3_gr hG) _ (m2 GG) rm sm
  have i4 := fun a : Sp N => cut_id z _ _ (S3_gr hG) (P a) (p2 (lc_one H _ (gg_cl r hr g hg) a)) (rP a) (sP a)
  have k1 : Continuous fun a => Ep a * prj z (Rt ε) (St ε) := Epc.matrix_mul continuous_const
  have k2 : Continuous fun a => Em a * prj z (Rt ε) (St ε) := Emc.matrix_mul continuous_const
  have k4 : Continuous fun a => P a * prj z (Rt γ) (St γ) := Pc.matrix_mul continuous_const
  have E1 := (H.1 _ _ _ _ (jcont k1 continuous_const) (jid i1 fun _ => i3) (jcont k2 k4) (jid i2 i4)).2 cut
  rw [H.2 _ _ _ _ k1 i1 continuous_const fun _ => i3, H.2 _ _ _ _ k2 i2 k4 i4] at E1
  have E2 := cl_ev H z ε hε A (fun _ => B) Ac continuous_const iA (fun _ => iB) AB0 BA0 eAc fun _ => eBc
  have E3 := cl_ev H z ε hε (fun _ => B) A continuous_const Ac (fun _ => iB) iA BA0 AB0 (fun _ => eBc) eAc
  have E4 := cl_cu H z e ec ie
  obtain ⟨k, hk⟩ := cl_const H _ i3
  obtain ⟨m, hm⟩ := cl_const H _ (cut_id z _ _ (S3_gr hε) (t3 B B B) (by rw [t3_mul, iB]) (Rt_even _ _ _ eBc eBc eBc) (St_even _ _ _ eBc eBc))
  refine ⟨k, m, ?_⟩
  rw [← hk, ← hm]
  refine Eq.trans ?_ (E1.trans ?_)
  · refine Eq.trans ?_ (congrArg (· + _) E2.symm)
    beta_reduce
    exact congrArg (· + _ + _) E4.symm
  · exact congrArg (· + _) E3
end

end

section
set_option maxHeartbeats 1600000 in
/-- psi^3 on Clifford bundles. -/
theorem psi3 : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := by
  intro N hN h4 n c hc S e
  let g : Fin (2 * N + 1) → Matrix (Fin n) (Fin n) ℝ := fun i => c (Pi.single i 1)
  have hcg : ∀ a, c a = lc g a := by
    intro a
    have h : a = ∑ i, a i • (Pi.single i (1 : ℝ) : Fin (2 * N + 1) → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [h]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul]
  have hg : Cl g := by
    have pol : ∀ a b, c a * c b + c b * c a = (2 * dotProduct a b) • 1 := by
      intro a b
      have h := hc (a + b)
      have h1 : dotProduct (a + b) (a + b) = dotProduct a a + 2 * dotProduct a b + dotProduct b b := by
        rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm b a]; ring
      rw [map_add, add_mul, mul_add, mul_add, hc a, hc b, h1] at h
      have h2 : c a * c b + c b * c a = ((dotProduct a a) • (1 : Matrix (Fin n) (Fin n) ℝ) + c a * c b +
        (c b * c a + (dotProduct b b) • 1)) - (dotProduct a a) • 1 - (dotProduct b b) • 1 := by abel
      rw [h2, h]; module
    constructor
    · intro i
      have := hc (Pi.single i 1)
      simpa using this
    · intro i j h
      have := pol (Pi.single i 1) (Pi.single j 1)
      have h1 : dotProduct (Pi.single i (1 : ℝ) : Fin (2 * N + 1) → ℝ) (Pi.single j 1) = 0 := by simp [h]
      rw [h1] at this
      exact eq_neg_of_add_eq_zero_left (by simpa using this)
  have he : e = fun a : Sp N => pp (lc g a.val) := by funext a; simp only [e, pp, hcg]
  clear_value e
  subst he
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r * r = 1 / 3 := ⟨√(1 / 3), Real.mul_self_sqrt (by norm_num)⟩
  obtain ⟨M, _, cl, HH⟩ := mon (Sp N)
  have H : IsCl (Sp N) M cl := HH
  have ec : Continuous fun a : Sp N => pp (lc g a.val) := (pp_cont _ (lcS g)).1
  have ie : ∀ a : Sp N, pp (lc g a.val) * pp (lc g a.val) = pp (lc g a.val) := fun a => p2 (lc_one H g hg a)
  obtain ⟨f1, f2, ⟨f1', n1, hf1⟩, -, st⟩ := step H r hr g hg
  obtain ⟨k1, m1, s1⟩ := st true
  obtain ⟨k2, m2, s2⟩ := st false
  obtain ⟨d1, ρ1, c1, u1, v1, w1⟩ := cl_part H r hr g hg true
  obtain ⟨d2, ρ2, c2, u2, v2, w2⟩ := cl_part H r hr g hg false
  rw [u1] at s1
  rw [u2] at s2
  -- sizes and traces
  have hd : d1 = d2 + n := by
    have h := tr_one_prj (hg.1 0)
    rw [← w1, ← w2, Fintype.card_fin] at h
    exact_mod_cast h
  have ht := tr_prj r hr g hg
  rw [← v1, ← v2] at ht
  obtain ⟨h, hh⟩ : ∃ h, 3 ^ N = 2 * h + 1 := (Odd.pow (by decide : Odd 3) : Odd (3 ^ N))
  let S : Matrix (Fin h ⊕ Fin h) (Fin h ⊕ Fin h) ℝ := fromBlocks 1 0 0 (-1)
  have SS : S * S = 1 := by simp only [S, fromBlocks_multiply]; rw [← fromBlocks_one]; simp
  have tS : trace S = 0 := by simp only [S]; rw [tr_blk]; simp
  have xx : ∀ a : Sp N, lc g a.val * lc g a.val = 1 := lc_one H g hg
  have cS := ten_cl g hg S SS
  have cT := ten_cl g hg (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ) (one_mul 1)
  have cmp := cliff_eq H _ _ (blk_cl ρ1 c1 _ cS) (blk_cl ρ2 c2 _ cT)
    (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hh, hd]; ring)
    (by rw [blk_vol, blk_vol, tr_blk, tr_blk, ten_tr g S SS, ten_tr g _ (one_mul 1), tS, ht, trace_one, Fintype.card_fin]
        push_cast; ring)
  simp only [blk_lc] at cmp
  have pc : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℝ), Continuous fun a : Sp N => pp (lc g a.val) :=
    fun g => (pp_cont _ (lcS g)).1
  have pi : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (g : Fin (2 * N + 1) → Matrix ν ν ℝ), Cl g →
      ∀ a : Sp N, pp (lc g a.val) * pp (lc g a.val) = pp (lc g a.val) := fun g h a => p2 (lc_one H g h a)
  rw [H.2 _ _ _ _ (pc ρ1) (pi ρ1 c1) (pc _) (pi _ cS), H.2 _ _ _ _ (pc ρ2) (pi ρ2 c2) (pc _) (pi _ cT)] at cmp
  obtain ⟨y, hy⟩ := cl_hyp H h (fun a : Sp N => lc g a.val) (lcS g) xx
  have e1 : (fun a : Sp N => pp (lc (fun i => g i ⊗ₖ S) a.val)) = fun a : Sp N => pp (lc g a.val ⊗ₖ S) := by
    funext a; rw [ten_lc]
  have e2 : (fun a : Sp N => pp (lc (fun i => g i ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ)) a.val)) =
      fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ) := by
    funext a
    rw [ten_lc]
    ext i j
    simp only [pp, Matrix.smul_apply, Matrix.add_apply, kroneckerMap_apply, smul_eq_mul, ← one_kronecker_one (α := ℝ) (m := Fin n) (n := Fin (3 ^ N))]
    ring
  rw [e1, e2, hy] at cmp
  let c1 := fun m : ℕ => cl (Fin m) (fun _ => (1 : Matrix (Fin m) (Fin m) ℝ))
  have ca : ∀ a b, c1 a + c1 b = c1 (a + b) := fun a b => (cl_fin H a b).symm
  obtain ⟨X, Y, key2⟩ : ∃ X Y : ℕ, cl _ (TT true (fun a : Sp N => pp (lc g a.val))) + c1 X =
      cl _ (TT false (fun a : Sp N => pp (lc g a.val))) +
      (cl (Fin n × Fin (3 ^ N)) (fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ)) + c1 Y) := by
    refine ⟨n1 + k1 + m2 + y, n1 + k2 + m1, ?_⟩
    simp only [← ca]
    simp only [c1]
    rw [← hf1]
    generalize cl (Fin n × Fin n × Fin n) (TT true (fun a : Sp N => pp (lc g a.val))) = A at *
    generalize cl (Fin n × Fin n × Fin n) (TT false (fun a : Sp N => pp (lc g a.val))) = B at *
    calc _ = (A + f1 + cl (Fin k1) (fun _ => 1)) + (f1' + cl (Fin m2) (fun _ => 1) + cl (Fin y) (fun _ => 1)) := by abel
      _ = cl (Fin m1) (fun _ => 1) + f2 + f1' + cl (Fin m2) (fun _ => 1) + (cl (Fin d1) (fun a => pp (lc ρ1 a.val)) + cl (Fin y) (fun _ => 1)) := by
        rw [s1]; abel
      _ = (cl (Fin m2) (fun _ => 1) + f2 + cl (Fin d2) (fun a => pp (lc ρ2 a.val))) + (cl (Fin m1) (fun _ => 1) + f1' +
          cl (Fin n × Fin (3 ^ N)) (fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ))) := by
        rw [cmp]; abel
      _ = _ := by rw [← s2]; abel
  -- ranks
  have base : Sp N := ⟨Pi.single 0 1, by simp⟩
  obtain ⟨s, us, vs, UV, VU⟩ := factor (pp (lc g base.val)) (ie base)
  have tb : trace (pp (lc g base.val)) = s := by rw [← UV, trace_mul_comm, VU, trace_one, Fintype.card_fin]
  have tg : ∀ i, trace (g i) = 0 := by
    intro i
    obtain ⟨j, hj⟩ : ∃ j : Fin (2 * N + 1), i ≠ j := by
      have : Nontrivial (Fin (2 * N + 1)) := Fin.nontrivial_iff_two_le.2 (by omega)
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj.symm⟩
    have h1 : trace (g i) = trace (g i * g j * g j) := by rw [Matrix.mul_assoc, hg.1, Matrix.mul_one]
    have h2 : trace (g i * g j * g j) = -trace (g i) := by
      rw [hg.2 i j hj, Matrix.neg_mul, trace_neg, trace_mul_comm, ← Matrix.mul_assoc, hg.1, Matrix.one_mul]
    have h3 : trace (g i) = -trace (g i) := h1.trans h2
    linear_combination (1 / 2 : ℝ) * h3
  have te : ∀ a : Sp N, trace (pp (lc g a.val)) = (1 / 2 : ℝ) * n := by
    intro a
    simp only [pp, lc, trace_smul, trace_add, trace_one, trace_sum, tg, smul_eq_mul, mul_zero, Finset.sum_const_zero,
      add_zero, Fintype.card_fin]
  have ts : ∀ a : Sp N, trace (pp (lc g a.val)) = s := fun a => by rw [te, ← tb, te]
  have oc : ∀ m : ℕ, ∀ c : Sp N, (1 : Matrix (Fin m) (Fin m) ℝ) * 1 = 1 := fun m _ => one_mul 1
  have A1c := TT_cont true _ ec
  have A1i := TT_id true _ ie
  have Awc := TT_cont false _ ec
  have Awi := TT_id false _ ie
  have tc : Continuous fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ) :=
    continuous_matrix fun i j => (ec.matrix_elem _ _).mul continuous_const
  have ti : ∀ a : Sp N, pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ) * (pp (lc g a.val) ⊗ₖ 1) =
      pp (lc g a.val) ⊗ₖ 1 := fun a => by rw [← mul_kronecker_mul, ie, one_mul]
  have back : ∀ X Y : ℕ, cl _ (TT true (fun a : Sp N => pp (lc g a.val))) + c1 X =
      cl _ (TT false (fun a : Sp N => pp (lc g a.val))) +
      (cl (Fin n × Fin (3 ^ N)) (fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ)) + c1 Y) →
      _ := fun X Y h => by
    rw [← H.2 _ _ _ _ A1c A1i continuous_const (oc X), ← H.2 _ _ _ _ tc ti continuous_const (oc Y),
      ← H.2 _ _ _ _ Awc Awi (jcont tc continuous_const) (jid ti (oc Y))] at h
    exact (H.1 _ _ _ _ (jcont A1c continuous_const) (jid A1i (oc X)) (jcont Awc (jcont tc continuous_const))
      (jid Awi (jid ti (oc Y)))).1 h
  have rk : X + s = 3 ^ N * s + Y := by
    obtain ⟨u, v, -, -, h1, h2⟩ := back X Y key2
    have h3 : trace (u base * v base) = trace (v base * u base) := trace_mul_comm _ _
    rw [h1, h2] at h3
    rw [tr_blk, tr_blk, tr_blk] at h3
    have q1 := cu_tr 1 (one_pow 3) (fun a : Sp N => pp (lc g a.val)) base (ie base)
    have q2 := cb_tr (fun a : Sp N => pp (lc g a.val)) base (ie base)
    replace h3 := (congrArg (· + trace (1 : Matrix (Fin X) (Fin X) ℝ)) q1).symm.trans (h3.trans (congrArg (· + (trace (pp (lc g base.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ)) + trace (1 : Matrix (Fin Y) (Fin Y) ℝ))) q2))
    beta_reduce at h3
    rw [trace_kronecker] at h3
    simp only [ts, trace_one, Fintype.card_fin] at h3
    have h4 : ((X + s : ℕ) : ℝ) = ((3 ^ N * s + Y : ℕ) : ℝ) := by
      push_cast at h3 ⊢
      linear_combination h3
    exact_mod_cast h4
  have key3 : cl _ (TT true (fun a : Sp N => pp (lc g a.val))) + c1 (3 ^ N * s + Y) =
      cl _ (TT false (fun a : Sp N => pp (lc g a.val))) +
      (cl (Fin n × Fin (3 ^ N)) (fun a : Sp N => pp (lc g a.val) ⊗ₖ (1 : Matrix (Fin (3 ^ N)) (Fin (3 ^ N)) ℝ)) + c1 (s + Y)) := by
    rw [← rk, ← ca, ← add_assoc, key2, ← ca s Y]; abel
  obtain ⟨u, v, hu, hv, h1, h2⟩ := back _ _ key3
  refine ⟨s, Y, ts, u, v, hu, hv, fun a => (h1 a).trans (congrArg (fun M => fromBlocks M 0 0 1) ?_), h2⟩
  ext p q
  simp only [TT, of_apply, one_pow, one_mul]

end

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1.H2 := OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2.psi3
