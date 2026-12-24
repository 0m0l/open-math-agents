import OMAReductions.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1
import Mathlib

/-
Every complex vector bundle on S^(2N) has a stable complement given by a linear Clifford map.

1. The bundle is trivial on the two half spheres. This gives a clutching function w on S^(2N-1).
2. Bott periodicity (section Bott): w + c + 1 extends over the ball for a linear map c with
   c a (c a)* = |a|^2. The proof uses Laurent approximation, linearization and spectral idempotents.
3. The Clifford map (t, x) to ((t, c x), (c x*, -t)) has a positive eigenbundle with clutching function c.
   So the direct sum has a global frame.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1


open scoped BigOperators ContinuousMap Kronecker
open Matrix

section
section iso
variable {r : ℕ} {α β γ α' β' : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ] [Fintype α'] [DecidableEq α'] [Fintype β'] [DecidableEq β']

lemma iso_symm {D : Matrix α α ℂ} {T : Matrix β β ℂ} {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ}
    {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℂ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℂ) * u c * (T : Matrix β β ℂ) ∧
        v c₂ = (T : Matrix β β ℂ) * v c * (D : Matrix α α ℂ))) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ (∀ c, v c * u c = e c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (T : Matrix β β ℂ) * u c * (D : Matrix α α ℂ) ∧
        v c₂ = (D : Matrix α α ℂ) * v c * (T : Matrix β β ℂ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  exact ⟨v, u, hv, hu, h2, h1, fun a b h => ⟨(h3 a b h).2, (h3 a b h).1⟩⟩

lemma conj_mul (D : Matrix α α ℂ) (T : Matrix β β ℂ) (W : Matrix γ γ ℂ) (u : Matrix α β ℂ)
    (v : Matrix β γ ℂ) (h : T * T = 1) : (D * u * T) * (T * v * W) = D * (u * v) * W := by
  calc _ = D * u * (T * T) * v * W := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma iso_trans {D : Matrix α α ℂ} {T : Matrix β β ℂ} {W : Matrix γ γ ℂ}
    {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ} {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℂ} {g : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix γ γ ℂ}
    (he : ∀ a, e a * e a = e a) (hT : T * T = 1) (hg : ∀ a, g a * g a = g a)
    (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℂ) * u c * (T : Matrix β β ℂ) ∧
        v c₂ = (T : Matrix β β ℂ) * v c * (D : Matrix α α ℂ))) (h' : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β γ ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix γ β ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = f c) ∧ (∀ c, v c * u c = g c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (T : Matrix β β ℂ) * u c * (W : Matrix γ γ ℂ) ∧
        v c₂ = (W : Matrix γ γ ℂ) * v c * (T : Matrix β β ℂ))) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α γ ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix γ α ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = g c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℂ) * u c * (W : Matrix γ γ ℂ) ∧
        v c₂ = (W : Matrix γ γ ℂ) * v c * (D : Matrix α α ℂ)) := by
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

lemma iso_sum {D : Matrix α α ℂ} {T : Matrix β β ℂ} {D' : Matrix α' α' ℂ} {T' : Matrix β' β' ℂ}
    {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ} {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℂ} {e' : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α' α' ℂ}
    {f' : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β' β' ℂ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℂ) * u c * (T : Matrix β β ℂ) ∧
        v c₂ = (T : Matrix β β ℂ) * v c * (D : Matrix α α ℂ))) (h' : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α' β' ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β' α' ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e' c) ∧ (∀ c, v c * u c = f' c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D' : Matrix α' α' ℂ) * u c * (T' : Matrix β' β' ℂ) ∧
        v c₂ = (T' : Matrix β' β' ℂ) * v c * (D' : Matrix α' α' ℂ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (α ⊕ α') (β ⊕ β') ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (β ⊕ β') (α ⊕ α') ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (e c) 0 0 (e' c))) ∧ (∀ c, v c * u c = (fromBlocks (f c) 0 0 (f' c))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks D 0 0 D') : Matrix (α ⊕ α') (α ⊕ α') ℂ) * u c * ((fromBlocks T 0 0 T') : Matrix (β ⊕ β') (β ⊕ β') ℂ) ∧
        v c₂ = ((fromBlocks T 0 0 T') : Matrix (β ⊕ β') (β ⊕ β') ℂ) * v c * ((fromBlocks D 0 0 D') : Matrix (α ⊕ α') (α ⊕ α') ℂ)) := by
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

lemma iso_ten {D : Matrix α α ℂ} {T : Matrix β β ℂ} {D' : Matrix α' α' ℂ} (hD' : D' * D' = 1)
    {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ} {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℂ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℂ) * u c * (T : Matrix β β ℂ) ∧
        v c₂ = (T : Matrix β β ℂ) * v c * (D : Matrix α α ℂ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (α × α') (β × α') ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (β × α') (α × α') ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (e c ⊗ₖ (1 : Matrix α' α' ℂ))) ∧ (∀ c, v c * u c = (f c ⊗ₖ (1 : Matrix α' α' ℂ))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((D ⊗ₖ D') : Matrix (α × α') (α × α') ℂ) * u c * ((T ⊗ₖ D') : Matrix (β × α') (β × α') ℂ) ∧
        v c₂ = ((T ⊗ₖ D') : Matrix (β × α') (β × α') ℂ) * v c * ((D ⊗ₖ D') : Matrix (α × α') (α × α') ℂ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  refine ⟨fun a => u a ⊗ₖ (1 : Matrix α' α' ℂ), fun a => v a ⊗ₖ (1 : Matrix α' α' ℂ),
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

lemma iso_refl_one {D : Matrix α α ℂ} (hD : D * D = 1) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((1 : Matrix α α ℂ))) ∧ (∀ c, v c * u c = ((1 : Matrix α α ℂ))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℂ) * u c * (D : Matrix α α ℂ) ∧
        v c₂ = (D : Matrix α α ℂ) * v c * (D : Matrix α α ℂ)) :=
  ⟨fun _ => 1, fun _ => 1, continuous_const, continuous_const, by simp, by simp, by simp [hD]⟩

end iso

section cube
variable {κ μ ν τ : Type} [Fintype κ] [DecidableEq κ] [Fintype μ] [DecidableEq μ]
  [Fintype ν] [DecidableEq ν]

lemma cube_mul (u : Matrix κ μ ℂ) (v : Matrix μ ν ℂ) : (u ⊗ₖ (u ⊗ₖ u)) * (v ⊗ₖ (v ⊗ₖ v)) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) := by
  simp only [← mul_kronecker_mul]

lemma cube_cont {X : Type} [TopologicalSpace X] {u : X → Matrix κ μ ℂ} (h : Continuous u) :
    Continuous fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) := by
  refine continuous_matrix fun i j => ?_
  exact (h.matrix_elem _ _).mul ((h.matrix_elem _ _).mul (h.matrix_elem _ _))

lemma mul_rot (M : Matrix τ (κ × κ × κ) ℂ) : M * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) = M.submatrix id (fun x => (x.2.1, x.2.2, x.1)) :=
  mul_submatrix_one (Equiv.refl _) (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) M

lemma rot_mul (M : Matrix (κ × κ × κ) τ ℂ) :
    ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * M = M.submatrix (fun x => (x.2.2, x.1, x.2.1)) id := by
  have h : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) = (1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix
      (fun x => (x.2.2, x.1, x.2.1)) (Equiv.refl _) := by
    ext ⟨x, y, z⟩ ⟨x', y', z'⟩
    simp only [submatrix_apply, Matrix.one_apply, id, Equiv.refl_apply, Prod.mk.injEq]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.1, h.2.1⟩, fun h => ⟨h.2.1, h.2.2, h.1⟩⟩
  rw [h]
  exact one_submatrix_mul _ (Equiv.refl _) M

lemma rot_cube (u : Matrix κ μ ℂ) : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * (u ⊗ₖ (u ⊗ₖ u)) = (u ⊗ₖ (u ⊗ₖ u)) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) := by
  rw [rot_mul, mul_rot]
  ext x y
  change u x.2.2 y.1 * (u x.1 y.2.1 * u x.2.1 y.2.2) = u x.1 y.2.1 * (u x.2.1 y.2.2 * u x.2.2 y.1)
  ring

lemma rot3 : ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) = 1 := by
  rw [mul_rot, mul_rot]
  rfl

lemma eig_cube (x : ℂ) (u : Matrix κ μ ℂ) : ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))) * (u ⊗ₖ (u ⊗ₖ u)) = (u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)))) := by
  have h := rot_cube u
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) = R at *
  generalize ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) = R' at *
  generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]

lemma eig_idem (x : ℂ) (hx : x ^ 3 = 1) : ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))) = ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))) := by
  have h := rot3 (κ := κ)
  generalize ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) = R at *
  have h4 : R * R * (R * R) = R := by rw [← mul_assoc, h, one_mul]
  have h' : R * (R * R) = 1 := by rw [← mul_assoc, h]
  have hx4 : x ^ 2 * x ^ 2 = x := by linear_combination x * hx
  have hx3 : x * x ^ 2 = 1 := by linear_combination hx
  have hx3' : x ^ 2 * x = 1 := by linear_combination hx
  have e : (1 + x • R + x ^ 2 • (R * R)) * (1 + x • R + x ^ 2 • (R * R))
      = (3 : ℂ) • (1 + x • R + x ^ 2 • (R * R)) := by
    simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, h, h', h4, hx4, hx3, hx3']
    rw [show x * x = x ^ 2 by ring]
    module
  rw [smul_mul_smul_comm, e, smul_smul]
  congr 1
  norm_num

lemma iso_eig {r : ℕ} {D : Matrix κ κ ℂ} {T : Matrix μ μ ℂ} {e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℂ}
    {f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix μ μ ℂ} (x : ℂ) (hx : x ^ 3 = 1) (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ μ ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix μ κ ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix κ κ ℂ) * u c * (T : Matrix μ μ ℂ) ∧
        v c₂ = (T : Matrix μ μ ℂ) * v c * (D : Matrix κ κ ℂ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (κ × κ × κ) (μ × μ × μ) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (μ × μ × μ) (κ × κ × κ) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (((e c) ⊗ₖ ((e c) ⊗ₖ (e c))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))))) ∧ (∀ c, v c * u c = (((f c) ⊗ₖ ((f c) ⊗ₖ (f c))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)))))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((D ⊗ₖ (D ⊗ₖ D)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * u c * ((T ⊗ₖ (T ⊗ₖ T)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) ∧
        v c₂ = ((T ⊗ₖ (T ⊗ₖ T)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) * v c * ((D ⊗ₖ (D ⊗ₖ D)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) := by
  obtain ⟨u, v, hu, hv, h1, h2, h3⟩ := h
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (u : Matrix α β ℂ) (v : Matrix β α ℂ),
      (u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) * ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ)))) * ((v ⊗ₖ (v ⊗ₖ v)) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ) + x ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ) * ((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ))))) = ((u * v) ⊗ₖ ((u * v) ⊗ₖ (u * v))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ) + x ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ) * ((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ)))) := by
    intro α β _ _ _ _ u v
    have a1 := eig_cube x v
    have a2 := eig_idem (κ := α) x hx
    have a3 := cube_mul u v
    rw [← a3]
    generalize ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ) + x ^ 2 • (((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ) * ((1 : Matrix (α × α × α) (α × α × α) ℂ).submatrix id (fun x : α × α × α => (x.2.1, x.2.2, x.1)) : Matrix (α × α × α) (α × α × α) ℂ)))) = P at *
    generalize ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) * ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ)))) = P' at *
    generalize (u ⊗ₖ (u ⊗ₖ u)) = C at *
    generalize (v ⊗ₖ (v ⊗ₖ v)) = C' at *
    calc _ = C * (P' * C') * P := by simp only [Matrix.mul_assoc]
      _ = C * C' * (P * P) := by rw [a1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [a2]
  have key2 : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
      (D : Matrix α α ℂ) (T : Matrix β β ℂ) (u : Matrix α β ℂ),
      ((D * u * T) ⊗ₖ ((D * u * T) ⊗ₖ (D * u * T))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) * ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ)))) = (D ⊗ₖ (D ⊗ₖ D)) * ((u ⊗ₖ (u ⊗ₖ u)) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) * ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ))))) * (T ⊗ₖ (T ⊗ₖ T)) := by
    intro α β _ _ _ _ D T u
    rw [← cube_mul, ← cube_mul]
    have a1 := eig_cube x T
    generalize ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) + x ^ 2 • (((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ) * ((1 : Matrix (β × β × β) (β × β × β) ℂ).submatrix id (fun x : β × β × β => (x.2.1, x.2.2, x.1)) : Matrix (β × β × β) (β × β × β) ℂ)))) = P at *
    generalize (D ⊗ₖ (D ⊗ₖ D)) = C at *
    generalize (u ⊗ₖ (u ⊗ₖ u)) = C' at *
    generalize (T ⊗ₖ (T ⊗ₖ T)) = C'' at *
    simp only [Matrix.mul_assoc, a1]
  refine ⟨fun a => ((u a) ⊗ₖ ((u a) ⊗ₖ (u a))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) + x ^ 2 • (((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ) * ((1 : Matrix (μ × μ × μ) (μ × μ × μ) ℂ).submatrix id (fun x : μ × μ × μ => (x.2.1, x.2.2, x.1)) : Matrix (μ × μ × μ) (μ × μ × μ) ℂ)))), fun a => ((v a) ⊗ₖ ((v a) ⊗ₖ (v a))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)))),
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

lemma tr_eig (s : κ → ℂ) (hs : ∀ i, s i * (s i * s i) = s i) (x : ℂ) :
    trace (((diagonal s) ⊗ₖ ((diagonal s) ⊗ₖ (diagonal s))) * ((1 / 3 : ℂ) • (1 + x • ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) + x ^ 2 • (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ))))) =
      (1 / 3) * ((∑ i, s i) ^ 3 + (x + x ^ 2) * ∑ i, s i) := by
  rw [diagonal_kronecker_diagonal, diagonal_kronecker_diagonal]
  have t0 : trace (diagonal (fun i : κ × κ × κ => s i.1 * (s i.2.1 * s i.2.2))) = (∑ i, s i) ^ 3 := by
    rw [trace_diagonal, Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have t1 : trace (diagonal (fun i : κ × κ × κ => s i.1 * (s i.2.1 * s i.2.2)) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ)) =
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
  have t2 : trace (diagonal (fun i : κ × κ × κ => s i.1 * (s i.2.1 * s i.2.2)) * (((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ) * ((1 : Matrix (κ × κ × κ) (κ × κ × κ) ℂ).submatrix id (fun x : κ × κ × κ => (x.2.1, x.2.2, x.1)) : Matrix (κ × κ × κ) (κ × κ × κ) ℂ))) =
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

lemma tr_blk {α β : Type} [Fintype α] [Fintype β] (A : Matrix α α ℂ) (B : Matrix β β ℂ) :
    trace (fromBlocks A 0 0 B) = trace A + trace B := by
  simp [trace, Fintype.sum_sum_type]

end cube

end

section
variable {r : ℕ}

/-- An idempotent matrix has a rank factorization. -/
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

lemma ex_std {κ : Type} [Fintype κ] [DecidableEq κ] (e0 D : Matrix κ κ ℂ) (hi : e0 * e0 = e0)
    (hc : e0 = D * e0 * D) (hD : D * D = 1) (r : ℕ) : ∃ p q : ℕ,
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ (Fin p ⊕ Fin q) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin p ⊕ Fin q) κ ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (e0)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix κ κ ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * v c * (D : Matrix κ κ ℂ)) ∧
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
  have hm : ((1 / 2 : ℂ) • (e0 - D * e0)) * ((1 / 2 : ℂ) • (e0 - D * e0)) =
      (1 / 2 : ℂ) • (e0 - D * e0) := by
    rw [smul_mul_smul_comm, sub_mul, mul_sub, mul_sub, hi, hDe, hee, hee']
    module
  have hp : ((1 / 2 : ℂ) • (e0 + D * e0)) * ((1 / 2 : ℂ) • (e0 + D * e0)) =
      (1 / 2 : ℂ) • (e0 + D * e0) := by
    rw [smul_mul_smul_comm, add_mul, mul_add, mul_add, hi, hDe, hee, hee']
    module
  have hmp : ((1 / 2 : ℂ) • (e0 - D * e0)) * ((1 / 2 : ℂ) • (e0 + D * e0)) = 0 := by
    rw [smul_mul_smul_comm, sub_mul, mul_add, mul_add, hi, hDe, hee, hee']
    module
  have hpm : ((1 / 2 : ℂ) • (e0 + D * e0)) * ((1 / 2 : ℂ) • (e0 - D * e0)) = 0 := by
    rw [smul_mul_smul_comm, add_mul, mul_sub, mul_sub, hi, hDe, hee, hee']
    module
  have hDD : D * (D * e0) = e0 := by rw [← mul_assoc, hD, one_mul]
  have hDm : D * ((1 / 2 : ℂ) • (e0 - D * e0)) = -((1 / 2 : ℂ) • (e0 - D * e0)) := by
    rw [mul_smul_comm, mul_sub, hDD]
    module
  have hDp : D * ((1 / 2 : ℂ) • (e0 + D * e0)) = (1 / 2 : ℂ) • (e0 + D * e0) := by
    rw [mul_smul_comm, mul_add, hDD]
    module
  have hsum : (1 / 2 : ℂ) • (e0 - D * e0) + (1 / 2 : ℂ) • (e0 + D * e0) = e0 := by module
  have hmD : ((1 / 2 : ℂ) • (e0 - D * e0)) * D = -((1 / 2 : ℂ) • (e0 - D * e0)) := by
    rw [← hDm, mul_smul_comm, smul_mul_assoc, sub_mul, mul_sub, mul_assoc D e0 D, ← hcom]
  have hpD : ((1 / 2 : ℂ) • (e0 + D * e0)) * D = (1 / 2 : ℂ) • (e0 + D * e0) := by
    nth_rewrite 2 [← hDp]
    rw [mul_smul_comm, smul_mul_assoc, add_mul, mul_add, mul_assoc D e0 D, ← hcom]
  have tm : trace e0 = trace ((1 / 2 : ℂ) • (e0 - D * e0)) + trace ((1 / 2 : ℂ) • (e0 + D * e0)) := by
    rw [trace_smul, trace_sub, trace_smul, trace_add, smul_eq_mul, smul_eq_mul]; ring
  have tp : trace (D * e0) =
      trace ((1 / 2 : ℂ) • (e0 + D * e0)) - trace ((1 / 2 : ℂ) • (e0 - D * e0)) := by
    rw [trace_smul, trace_smul, trace_sub, trace_add, smul_eq_mul, smul_eq_mul]; ring
  generalize (1 / 2 : ℂ) • (e0 - D * e0) = m at *
  generalize (1 / 2 : ℂ) • (e0 + D * e0) = l at *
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

lemma sgn_sq {p q : ℕ} : (fromBlocks (-1) 0 0 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) *
    fromBlocks (-1) 0 0 1 = 1 := by
  rw [fromBlocks_multiply]; simp

lemma to_std {κ : Type} [Fintype κ] [DecidableEq κ] (D : Matrix κ κ ℂ)
    (hD : D * D = 1) (r p q : ℕ) (h0 : trace (1 : Matrix κ κ ℂ) = p + q) (h1 : trace D = q - p) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ (Fin p ⊕ Fin q) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin p ⊕ Fin q) κ ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix κ κ ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) * v c * (D : Matrix κ κ ℂ)) := by
  obtain ⟨p', q', h, k0, k1⟩ := ex_std (1 : Matrix κ κ ℂ) D (one_mul 1) (by rw [mul_one, hD]) hD r
  rw [mul_one] at k1
  have e1 : (p' : ℂ) = p := by linear_combination (h0 - k0 - h1 + k1) / 2
  have e2 : (q' : ℂ) = q := by linear_combination (h0 - k0 + h1 - k1) / 2
  obtain rfl : p' = p := by exact_mod_cast e1
  obtain rfl : q' = q := by exact_mod_cast e2
  exact h

lemma tr_sgn (p q : ℕ) :
    trace (fromBlocks (-1) 0 0 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = q - p := by
  rw [tr_blk, trace_neg, trace_one, trace_one, Fintype.card_fin, Fintype.card_fin]; ring

lemma tr_one (p q : ℕ) : trace (1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) = p + q := by
  rw [trace_one]; simp

lemma blk_sq {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A * A = 1) (hB : B * B = 1) :
    fromBlocks A 0 0 B * fromBlocks A 0 0 B = 1 := by
  rw [fromBlocks_multiply]; simp [hA, hB]

lemma std_add (r p q p' q' : ℕ) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) (Fin (p + p') ⊕ Fin (q + q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (p + p') ⊕ Fin (q + q')) ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (fromBlocks (-1) 0 0 1) 0 0 (fromBlocks (-1) 0 0 1)) : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (p + p') ⊕ Fin (q + q')) (Fin (p + p') ⊕ Fin (q + q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (p + p') ⊕ Fin (q + q')) (Fin (p + p') ⊕ Fin (q + q')) ℂ) * v c * ((fromBlocks (fromBlocks (-1) 0 0 1) 0 0 (fromBlocks (-1) 0 0 1)) : Matrix ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ((Fin p ⊕ Fin q) ⊕ (Fin p' ⊕ Fin q')) ℂ)) := by
  refine to_std _ (blk_sq sgn_sq sgn_sq) r _ _ ?_ ?_
  · rw [trace_one]
    simp only [Fintype.card_sum, Fintype.card_fin]
    push_cast; ring
  · rw [tr_blk, tr_sgn, tr_sgn]
    push_cast; ring

lemma std_sum {P Q P' Q' R S R' S' : ℕ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ))) (k : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R) ⊕ Fin (S)) (Fin (R') ⊕ Fin (S')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R') ⊕ Fin (S')) (Fin (R) ⊕ Fin (S)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R') ⊕ Fin (S')) (Fin (R') ⊕ Fin (S')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R') ⊕ Fin (S')) (Fin (R') ⊕ Fin (S')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℂ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P + R) ⊕ Fin (Q + S)) (Fin (P' + R') ⊕ Fin (Q' + S')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P' + R') ⊕ Fin (Q' + S')) (Fin (P + R) ⊕ Fin (Q + S)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P + R) ⊕ Fin (Q + S)) (Fin (P + R) ⊕ Fin (Q + S)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P' + R') ⊕ Fin (Q' + S')) (Fin (P' + R') ⊕ Fin (Q' + S')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P' + R') ⊕ Fin (Q' + S')) (Fin (P' + R') ⊕ Fin (Q' + S')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P + R) ⊕ Fin (Q + S)) (Fin (P + R) ⊕ Fin (Q + S)) ℂ)) := by
  have h1 := iso_sum h k
  simp only [fromBlocks_one] at h1
  have o : ∀ {κ : Type} [Fintype κ] [DecidableEq κ], (1 : Matrix κ κ ℂ) * 1 = 1 := by
    intro κ _ _; exact one_mul 1
  exact iso_trans (fun _ => o) (blk_sq sgn_sq sgn_sq) (fun _ => o)
    (iso_trans (fun _ => o) (blk_sq sgn_sq sgn_sq) (fun _ => o) (iso_symm (std_add r P Q R S)) h1)
    (std_add r P' Q' R' S')

lemma std_refl (P Q : ℕ) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)) := iso_refl_one sgn_sq

lemma std_trans {P Q P' Q' R S : ℕ} (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ))) (k : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (R) ⊕ Fin (S)) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R) ⊕ Fin (S)) (Fin (P') ⊕ Fin (Q')) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ))) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (R) ⊕ Fin (S)) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (R) ⊕ Fin (S)) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (R) ⊕ Fin (S)) (Fin (R) ⊕ Fin (S)) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)) :=
  iso_trans (fun _ => one_mul 1) sgn_sq (fun _ => one_mul 1) h k

/-- Clifford matrices. -/
lemma cliff (r : ℕ) : ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ)
    (A B : (Fin (r + 1) → ℝ) → Matrix κ κ ℂ), Fintype.card κ = 2 ^ r ∧
    Continuous A ∧ Continuous B ∧ (∀ x, A (-x) = -A x) ∧ (∀ x, B (-x) = -B x) ∧
    (∀ x, A x * B x = ((dotProduct x x : ℝ) : ℂ) • 1) ∧
    (∀ x, B x * A x = ((dotProduct x x : ℝ) : ℂ) • 1) := by
  induction r with
  | zero =>
    have hc : Continuous fun x : Fin (0 + 1) → ℝ => ((x 0 : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_apply 0)).smul continuous_const
    refine ⟨Fin 1, inferInstance, inferInstance, fun x => ((x 0 : ℝ) : ℂ) • 1,
      fun x => ((x 0 : ℝ) : ℂ) • 1, by simp, hc, hc, ?_, ?_, ?_, ?_⟩ <;> intro x
    · simp
    · simp
    · beta_reduce
      rw [show dotProduct x x = x 0 * x 0 by simp [dotProduct], Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Complex.ofReal_mul]
    · beta_reduce
      rw [show dotProduct x x = x 0 * x 0 by simp [dotProduct], Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, smul_smul, Complex.ofReal_mul]
  | succ r ih =>
    obtain ⟨κ, _, _, A, B, hκ, hA, hB, nA, nB, hAB, hBA⟩ := ih
    have hi : Continuous fun x : Fin (r + 1 + 1) → ℝ => fun i : Fin (r + 1) => x i.succ :=
      continuous_pi fun i => continuous_apply _
    have ht : Continuous fun x : Fin (r + 1 + 1) → ℝ => ((x 0 : ℝ) : ℂ) • (1 : Matrix κ κ ℂ) :=
      (Complex.continuous_ofReal.comp (continuous_apply 0)).smul continuous_const
    have hdot : ∀ x : Fin (r + 1 + 1) → ℝ, dotProduct x x =
        x 0 * x 0 + dotProduct (fun i : Fin (r + 1) => x i.succ) (fun i => x i.succ) := by
      intro x
      simp only [dotProduct]
      rw [Fin.sum_univ_succ]
    refine ⟨κ ⊕ κ, inferInstance, inferInstance,
      fun x => fromBlocks (A fun i => x i.succ) (((x 0 : ℝ) : ℂ) • 1) (-(((x 0 : ℝ) : ℂ) • 1))
        (B fun i => x i.succ),
      fun x => fromBlocks (B fun i => x i.succ) (-(((x 0 : ℝ) : ℂ) • 1)) (((x 0 : ℝ) : ℂ) • 1)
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

lemma cliff_iso (r : ℕ) : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (2 ^ r) ⊕ Fin (0)) (Fin (0) ⊕ Fin (2 ^ r)) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (0) ⊕ Fin (2 ^ r)) (Fin (2 ^ r) ⊕ Fin (0)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (2 ^ r) ⊕ Fin (0)) (Fin (2 ^ r) ⊕ Fin (0)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (2 ^ r)) (Fin (0) ⊕ Fin (2 ^ r)) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (2 ^ r)) (Fin (0) ⊕ Fin (2 ^ r)) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (2 ^ r) ⊕ Fin (0)) (Fin (2 ^ r) ⊕ Fin (0)) ℂ)) := by
  obtain ⟨κ, i1, i2, A, B, hκ, hA, hB, nA, nB, hAB, hBA⟩ := cliff r
  have h1 := to_std (-1 : Matrix κ κ ℂ) (by simp) r (2 ^ r) 0 (by rw [trace_one, hκ]; simp)
    (by rw [trace_neg, trace_one, hκ]; simp)
  have h2 := to_std (1 : Matrix κ κ ℂ) (by simp) r 0 (2 ^ r) (by rw [trace_one, hκ]; simp)
    (by rw [trace_one, hκ]; simp)
  have h3 : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = ((1 : Matrix κ κ ℂ))) ∧ (∀ c, v c * u c = ((1 : Matrix κ κ ℂ))) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((-1) : Matrix κ κ ℂ) * u c * (1 : Matrix κ κ ℂ) ∧
        v c₂ = (1 : Matrix κ κ ℂ) * v c * ((-1) : Matrix κ κ ℂ)) := by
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

lemma rep_cliff (r m : ℕ) : ∀ k : ℕ, k = m * 2 ^ r → (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (k) ⊕ Fin (0)) (Fin (0) ⊕ Fin (k)) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (0) ⊕ Fin (k)) (Fin (k) ⊕ Fin (0)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (k) ⊕ Fin (0)) (Fin (k) ⊕ Fin (0)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (k)) (Fin (0) ⊕ Fin (k)) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (0) ⊕ Fin (k)) (Fin (0) ⊕ Fin (k)) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (k) ⊕ Fin (0)) (Fin (k) ⊕ Fin (0)) ℂ)) := by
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
lemma odd_mem (M p : ℤ) (h : ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)) ∧ (P : ℤ) - P' = M * (2 * p - 1) ∧
    (Q' : ℤ) - Q = M * (2 * p - 1)) :
    ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)) ∧ (P : ℤ) - P' = M ∧ (Q' : ℤ) - Q = M := by
  obtain ⟨Zr, hZ⟩ : ∃ Zr : AddSubgroup ℤ, ∀ d, d ∈ Zr ↔ ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)) ∧
      (P : ℤ) - P' = d ∧ (Q' : ℤ) - Q = d := ⟨
    { carrier := {d | ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)) ∧ (P : ℤ) - P' = d ∧ (Q' : ℤ) - Q = d}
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
lemma clutch (r M : ℕ) (h : ∃ P Q P' Q' : ℕ, (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P') ⊕ Fin (Q')) ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P) ⊕ Fin (Q)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ) * u c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) ∧
        v c₂ = ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P') ⊕ Fin (Q')) (Fin (P') ⊕ Fin (Q')) ℂ) * v c * ((fromBlocks (-1) 0 0 1) : Matrix (Fin (P) ⊕ Fin (Q)) (Fin (P) ⊕ Fin (Q)) ℂ)) ∧ (P : ℤ) - P' = M ∧
    (Q' : ℤ) - Q = M) :
    ∃ q : ℕ, ∃ F : C({a : Fin (r + 1) → ℝ // dotProduct a a = 1}, Matrix (Fin M ⊕ Fin q) (Fin M ⊕ Fin q) ℂ),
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
        (Fin (0 + 0) ⊕ Fin (Q + M + (P' + t))) ℂ) = 1 := by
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
lemma inv_cont {X κ : Type} [TopologicalSpace X] [Fintype κ] [DecidableEq κ]
    (A : X → Matrix κ κ ℂ) (hA : Continuous A) (h : ∀ x, IsUnit (A x).det) :
    ∃ B : X → Matrix κ κ ℂ, Continuous B ∧ (∀ x, A x * B x = 1) ∧ ∀ x, B x * A x = 1 := by
  refine ⟨fun x => ((A x).det)⁻¹ • (A x).adjugate, ?_, fun x => ?_, fun x => ?_⟩
  · exact (hA.matrix_det.inv₀ fun x => (h x).ne_zero).smul hA.matrix_adjugate
  · beta_reduce
    rw [Matrix.mul_smul, mul_adjugate, smul_smul, inv_mul_cancel₀ (h x).ne_zero, one_smul]
  · beta_reduce
    rw [Matrix.smul_mul, adjugate_mul, smul_smul, inv_mul_cancel₀ (h x).ne_zero, one_smul]

/-- Homotopy invariance for families of idempotents over a compact space. -/
lemma transport {X κ : Type} [PseudoMetricSpace X] [CompactSpace X] [Fintype κ] [DecidableEq κ]
    (e : X → ℝ → Matrix κ κ ℂ) (hc : Continuous fun p : X × ℝ => e p.1 p.2)
    (hi : ∀ x s, e x s * e x s = e x s) :
    ∃ g h : X → Matrix κ κ ℂ, Continuous g ∧ Continuous h ∧ (∀ x, g x * h x = 1) ∧
      (∀ x, h x * g x = 1) ∧ ∀ x, g x * e x 0 = e x 1 * g x := by
  let z : X → ℝ → ℝ → Matrix κ κ ℂ := fun x s t => e x t * e x s + (1 - e x t) * (1 - e x s)
  have hz : Continuous fun p : X × ℝ × ℝ => z p.1 p.2.1 p.2.2 := by
    have h1 : Continuous fun p : X × ℝ × ℝ => e p.1 p.2.1 :=
      hc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
    have h2 : Continuous fun p : X × ℝ × ℝ => e p.1 p.2.2 :=
      hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
    exact (h2.matrix_mul h1).add ((continuous_const.sub h2).matrix_mul (continuous_const.sub h1))
  let I := Set.Icc (0 : ℝ) 1
  let δ : X × I × I → ℂ := fun p => (z p.1 p.2.1 p.2.2).det
  have hδ : Continuous δ := by
    have h3 : Continuous fun p : X × I × I => ((p.1, (p.2.1 : ℝ), (p.2.2 : ℝ)) : X × ℝ × ℝ) := by
      fun_prop
    exact (hz.comp h3).matrix_det
  have hu := CompactSpace.uniformContinuous_of_continuous hδ
  obtain ⟨ε, hε, hd⟩ := Metric.uniformContinuous_iff.1 hu 1 one_pos
  have hdiag : ∀ x s, (z x s s).det = 1 := by
    intro x s
    have h4 : z x s s = 1 := by
      change e x s * e x s + (1 - e x s) * (1 - e x s) = 1
      rw [mul_sub, sub_mul, sub_mul, hi]
      simp only [one_mul, mul_one]
      abel_nf
    rw [h4, det_one]
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hNp : (0 : ℝ) < N := lt_trans (by positivity) hN
  have key : ∀ n : ℕ, n ≤ N → ∃ g h : X → Matrix κ κ ℂ, Continuous g ∧ Continuous h ∧
      (∀ x, g x * h x = 1) ∧ (∀ x, h x * g x = 1) ∧
      ∀ x, g x * e x 0 = e x ((n : ℝ) / N) * g x := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ => 1, fun _ => 1, continuous_const, continuous_const, by simp, by simp, by simp⟩
    | succ n ih =>
      intro hn
      obtain ⟨g, h, hg, hh, gh, hg', gi⟩ := ih (by omega)
      have hs : (n : ℝ) / N ∈ I := ⟨by positivity, by
        rw [div_le_one hNp]; exact_mod_cast (by omega : n ≤ N)⟩
      have ht : ((n + 1 : ℕ) : ℝ) / N ∈ I := ⟨by positivity, by
        rw [div_le_one hNp]; exact_mod_cast hn⟩
      have hcz : Continuous fun x => z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) :=
        hz.comp (f := fun x : X => (x, (n : ℝ) / N, ((n + 1 : ℕ) : ℝ) / N))
          (continuous_id.prodMk continuous_const)
      have hun : ∀ x, IsUnit (z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)).det := by
        intro x
        rw [isUnit_iff_ne_zero]
        intro h0
        have h5 := hd (a := (x, ⟨_, hs⟩, ⟨_, hs⟩)) (b := (x, ⟨_, hs⟩, ⟨_, ht⟩)) (by
          rw [Prod.dist_eq, Prod.dist_eq]
          simp only [dist_self]
          rw [max_lt_iff, max_lt_iff]
          refine ⟨hε, hε, ?_⟩
          rw [Subtype.dist_eq, Real.dist_eq]
          have h6 : (n : ℝ) / N - ((n + 1 : ℕ) : ℝ) / N = -(1 / N) := by
            push_cast; ring
          change |(n : ℝ) / N - ((n + 1 : ℕ) : ℝ) / N| < ε
          rw [h6, abs_neg, abs_of_pos (by positivity)]
          exact (one_div_lt hε hNp).1 hN)
        change dist (z x _ _).det (z x _ _).det < 1 at h5
        rw [hdiag, h0] at h5
        simp at h5
      obtain ⟨y, hy, zy, yz⟩ := inv_cont _ hcz hun
      refine ⟨fun x => z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) * g x, fun x => h x * y x,
        hcz.matrix_mul hg, hh.matrix_mul hy, fun x => ?_, fun x => ?_, fun x => ?_⟩
      · calc _ = z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N) * (g x * h x) * y x := by
              simp only [mul_assoc]
          _ = _ := by rw [gh, mul_one, zy]
      · calc _ = h x * (y x * z x ((n : ℝ) / N) (((n + 1 : ℕ) : ℝ) / N)) * g x := by
              simp only [mul_assoc]
          _ = _ := by rw [yz, mul_one, hg']
      · have h7 : ∀ s t, z x s t * e x s = e x t * z x s t := by
          intro s t
          change (e x t * e x s + (1 - e x t) * (1 - e x s)) * e x s =
            e x t * (e x t * e x s + (1 - e x t) * (1 - e x s))
          have a1 : (1 - e x s) * e x s = 0 := by rw [sub_mul, hi, one_mul, sub_self]
          have a2 : e x t * (1 - e x t) = 0 := by rw [mul_sub, hi, mul_one, sub_self]
          rw [add_mul, mul_add, mul_assoc, hi, mul_assoc (1 - e x t), a1, ← mul_assoc (e x t), hi,
            ← mul_assoc (e x t), a2, mul_zero, zero_mul]
        beta_reduce
        rw [mul_assoc, gi, ← mul_assoc, h7, mul_assoc]
  obtain ⟨g, h, hg, hh, gh, hg', gi⟩ := key N le_rfl
  refine ⟨g, h, hg, hh, gh, hg', fun x => ?_⟩
  rw [gi, div_self hNp.ne']

/-- Gluing over the two hemispheres. -/
lemma glue {r : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (D : Matrix α α ℂ) (T : Matrix β β ℂ) (hD : D * D = 1) (hT : T * T = 1)
    (e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ) (he : ∀ a b : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, b.val = -a.val → e b = D * e a * D)
    (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℂ) (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℂ) (hu : Continuous u)
    (hv : Continuous v) (uv : ∀ a, 0 ≤ a.val 0 → u a * v a = e a)
    (vu : ∀ a : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, 0 ≤ a.val 0 → v a * u a = 1)
    (hb : ∀ a b : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, a.val 0 = 0 → b.val = -a.val → u b = D * u a * T) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α β ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β α ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = e c) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (D : Matrix α α ℂ) * u c * (T : Matrix β β ℂ) ∧
        v c₂ = (T : Matrix β β ℂ) * v c * (D : Matrix α α ℂ)) := by
  let ng : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → {a : Fin (r + 1) → ℝ // dotProduct a a = 1} := fun a => ⟨-a.val, by simpa using a.property⟩
  have hng : Continuous ng := continuous_subtype_val.neg.subtype_mk _
  have ng2 : ∀ a, ng (ng a) = a := fun a => Subtype.ext (neg_neg _)
  have h0 : Continuous fun a : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} => a.val 0 := (continuous_apply 0).comp continuous_subtype_val
  have hvb : ∀ a b : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, a.val 0 = 0 → b.val = -a.val →
      v b = T * v a * D := by
    intro a b ha hab
    have hb0 : b.val 0 = 0 := by rw [hab]; simp [ha]
    have k1 : u b * (T * v a * D) = e b := by
      rw [hb a b ha hab, conj_mul _ _ _ _ _ hT, uv a ha.ge, ← he a b hab]
    calc v b = v b * u b * v b := by rw [vu b hb0.ge, Matrix.one_mul]
      _ = v b * (u b * (T * v a * D)) := by
        rw [Matrix.mul_assoc, uv b hb0.ge, k1]
      _ = _ := by rw [← Matrix.mul_assoc, vu b hb0.ge, Matrix.one_mul]
  have e1 : ∀ a : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, e a = D * e (ng a) * D := fun a =>
    he (ng a) a (by simp [ng])
  refine ⟨fun a => if 0 ≤ a.val 0 then u a else D * u (ng a) * T,
    fun a => if 0 ≤ a.val 0 then v a else T * v (ng a) * D, ?_, ?_,
    fun a => ?_, fun a => ?_, fun a b hab => ?_⟩
  · refine Continuous.if_le hu ?_ continuous_const h0 fun a ha => hb (ng a) a ?_ ?_
    · exact (continuous_const.matrix_mul (hu.comp hng)).matrix_mul continuous_const
    · simp [ng, ← ha]
    · simp [ng]
  · refine Continuous.if_le hv ?_ continuous_const h0 fun a ha => hvb (ng a) a ?_ ?_
    · exact (continuous_const.matrix_mul (hv.comp hng)).matrix_mul continuous_const
    · simp [ng, ← ha]
    · simp [ng]
  · beta_reduce
    split_ifs with h
    · exact uv a h
    · have h' : 0 ≤ (ng a).val 0 := by simp only [ng, Pi.neg_apply]; linarith
      rw [conj_mul _ _ _ _ _ hT, uv _ h', ← e1]
  · beta_reduce
    split_ifs with h
    · exact vu a h
    · have h' : 0 ≤ (ng a).val 0 := by simp only [ng, Pi.neg_apply]; linarith
      rw [conj_mul _ _ _ _ _ hD, vu _ h', Matrix.mul_one, hT]
  · beta_reduce
    have hb1 : b = ng a := Subtype.ext hab
    subst hb1
    have hn : (ng a).val 0 = -a.val 0 := rfl
    rw [ng2]
    have inv : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (s : Matrix α α ℂ) (t : Matrix β β ℂ) (M : Matrix α β ℂ), s * s = 1 →
        t * t = 1 → s * (s * M * t) * t = M := by
      intro α β _ _ _ _ s t M h1 h2
      calc _ = (s * s) * M * (t * t) := by
            simp only [Matrix.mul_assoc]
        _ = M := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rcases lt_trichotomy (a.val 0) 0 with h | h | h
    · have h1 : 0 ≤ (ng a).val 0 := by rw [hn]; linarith
      rw [if_pos h1, if_pos h1, if_neg (not_le.2 h), if_neg (not_le.2 h),
        inv _ _ _ hD hT, inv _ _ _ hT hD]
      exact ⟨rfl, rfl⟩
    · have h1 : 0 ≤ (ng a).val 0 := by rw [hn, h]; simp
      rw [if_pos h1, if_pos h1, if_pos h.ge, if_pos h.ge]
      exact ⟨hb a _ h hab, hvb a _ h hab⟩
    · have h1 : ¬ 0 ≤ (ng a).val 0 := by rw [hn]; linarith
      rw [if_neg h1, if_neg h1, if_pos h.le, if_pos h.le]
      exact ⟨rfl, rfl⟩

end

section
/-- A radial path from the closed upper hemisphere to the pole. -/
lemma path (r : ℕ) : ∃ H : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} × ℝ → {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, Continuous H ∧
    (∀ a : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, 0 ≤ a.val 0 → H (a, 0) = a) ∧
    ∀ a : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, (H (a, 1)).val = Pi.single 0 1 := by
  let σ : ℝ → ℝ := fun s => max 0 (min 1 s)
  have σ0 : ∀ s, 0 ≤ σ s := fun s => le_max_left _ _
  have σ1 : ∀ s, σ s ≤ 1 := fun s => max_le zero_le_one (min_le_left _ _)
  let p : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} × ℝ → Fin (r + 1) → ℝ := fun y i =>
    (1 - σ y.2) * (if i = 0 then |y.1.val 0| else y.1.val i) + σ y.2 * (if i = 0 then 1 else 0)
  have hσ : Continuous σ := by fun_prop
  have hp : Continuous p := by
    refine continuous_pi fun i => ?_
    have h1 : ∀ i, Continuous fun y : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} × ℝ => y.1.val i := fun i =>
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    have h2 : Continuous fun y : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} × ℝ => σ y.2 := hσ.comp continuous_snd
    by_cases hi : i = 0
    · simp only [p, hi, if_true]
      exact ((continuous_const.sub h2).mul (h1 0).abs).add (h2.mul continuous_const)
    · simp only [p, hi, if_false]
      exact ((continuous_const.sub h2).mul (h1 i)).add (h2.mul continuous_const)
  have hd : Continuous fun y => dotProduct (p y) (p y) := by
    simp only [dotProduct]
    exact continuous_finset_sum _ fun i _ =>
      ((continuous_apply i).comp hp).mul ((continuous_apply i).comp hp)
  have hne : ∀ y, 0 < dotProduct (p y) (p y) := by
    intro y
    have h0 : 0 ≤ dotProduct (p y) (p y) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    refine lt_of_le_of_ne h0 fun h => ?_
    have h1 : p y = 0 := dotProduct_self_eq_zero.1 h.symm
    have h2 := congrFun h1 0
    simp only [p, if_true, Pi.zero_apply, mul_one] at h2
    have h3 : 0 ≤ (1 - σ y.2) * |y.1.val 0| :=
      mul_nonneg (by linarith [σ1 y.2]) (abs_nonneg _)
    have h4 : σ y.2 = 0 := by linarith [σ0 y.2]
    have h5 : y.1.val = 0 := by
      funext i
      have h6 := congrFun h1 i
      simp only [p, h4, Pi.zero_apply, sub_zero, one_mul, zero_mul, add_zero] at h6
      by_cases hi : i = 0
      · subst hi
        simpa using h6
      · simpa [hi] using h6
    have h7 := y.1.property
    rw [h5] at h7
    simp at h7
  refine ⟨fun y => ⟨(√(dotProduct (p y) (p y)))⁻¹ • p y, ?_⟩, ?_, ?_, ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
      Real.mul_self_sqrt (hne y).le, inv_mul_cancel₀ (hne y).ne']
  · refine Continuous.subtype_mk ?_ _
    exact (hd.sqrt.inv₀ fun y => (Real.sqrt_pos.2 (hne y)).ne').smul hp
  · intro a ha
    have h1 : p (a, 0) = a.val := by
      funext i
      have : σ 0 = 0 := by simp [σ]
      by_cases hi : i = 0
      · subst hi; simp [p, this, abs_of_nonneg ha]
      · simp [p, this, hi]
    apply Subtype.ext
    simp only [h1, a.property, Real.sqrt_one, inv_one, one_smul]
  · intro a
    have h1 : p (a, 1) = Pi.single 0 1 := by
      funext i
      have : σ 1 = 1 := by simp [σ]
      by_cases hi : i = 0
      · subst hi; simp [p, this]
      · simp [p, this, hi]
    simp only [h1]
    simp

/-- A bundle is trivial over the closed upper hemisphere. -/
lemma triv {r : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] (e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℂ)
    (hc : Continuous e) (hi : ∀ a, e a * e a = e a) :
    ∃ (n : ℕ) (U : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix κ (Fin n) ℂ) (V : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin n) κ ℂ),
      Continuous U ∧ Continuous V ∧ (∀ a, 0 ≤ a.val 0 → U a * V a = e a) ∧ ∀ a, V a * U a = 1 := by
  obtain ⟨H, hH, H0, H1⟩ := path r
  have hcs : CompactSpace {a : Fin (r + 1) → ℝ // dotProduct a a = 1} := by
    refine (isCompact_iff_compactSpace (s := {a : Fin (r + 1) → ℝ | dotProduct a a = 1})).1 ?_
    refine (isCompact_univ_pi fun _ : Fin (r + 1) => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
    · refine isClosed_eq ?_ continuous_const
      simp only [dotProduct]
      exact continuous_finset_sum _ fun i _ => (continuous_apply i).mul (continuous_apply i)
    · intro a ha i _
      have h1 : a i * a i ≤ 1 := by
        rw [← (show dotProduct a a = 1 from ha)]
        exact Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _)
          (Finset.mem_univ i)
      exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) zero_le_one |>.trans le_rfl)
  obtain ⟨g, h, hg, hh, gh, hg', gi⟩ := transport (fun a s => e (H (a, s))) (hc.comp hH)
    (fun a s => hi _)
  have hpole : (Pi.single 0 1 : Fin (r + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  obtain ⟨n, u, v, uv, vu⟩ := factor (e ⟨_, hpole⟩) (hi _)
  refine ⟨n, fun a => h a * u, fun a => v * g a, hh.matrix_mul continuous_const,
    continuous_const.matrix_mul hg, fun a ha => ?_, fun a => ?_⟩
  · have h1 := gi a
    beta_reduce at h1
    rw [H0 a ha, show H (a, 1) = ⟨_, hpole⟩ from Subtype.ext (H1 a), ← uv] at h1
    calc h a * u * (v * g a) = h a * (u * v * g a) := by simp only [Matrix.mul_assoc]
      _ = (h a * g a) * e a := by rw [← h1, Matrix.mul_assoc]
      _ = e a := by rw [hg', Matrix.one_mul]
  · calc v * g a * (h a * u) = v * (g a * h a) * u := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [gh, Matrix.mul_one, vu]

end

section
/-- One cell: an isomorphism with a standard bundle over the equator extends, after adding a trivial
bundle, when the clutching matrix extends over the ball. -/
lemma cell (m : ℕ) (hE : (∀ (n : ℕ) (w : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin n) (Fin n) ℂ), Continuous w → (∀ a, IsUnit (w a).det) →
      ∃ (t d : ℕ) (c : (Fin (m + 1) → ℝ) → Matrix (Fin d) (Fin d) ℂ), (∀ x, c (-x) = -c x) ∧
        ∃ W : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1} → Matrix ((Fin n ⊕ Fin d) ⊕ Fin t) ((Fin n ⊕ Fin d) ⊕ Fin t) ℂ,
          Continuous W ∧ (∀ x, IsUnit (W x).det) ∧ ∀ (a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}), x.val = a.val →
            W x = fromBlocks (fromBlocks (w a) 0 0 (c a.val)) 0 0 1))
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} → Matrix κ κ ℂ) (hc : Continuous e)
    (hi : ∀ a, e a * e a = e a) (he : ∀ a b : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1}, b.val = -a.val → e b = e a)
    (n0 : ℕ) (D : Matrix (Fin n0) (Fin n0) ℂ) (hD : D * D = 1)
    (u : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} → Matrix κ (Fin n0) ℂ) (v : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin n0) κ ℂ)
    (hu : Continuous u) (hv : Continuous v)
    (uv : ∀ (a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}) (b : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1}), b.val = Fin.cons 0 a.val → u a * v a = e b)
    (vu : ∀ a, v a * u a = 1) (hub : ∀ a b : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}, b.val = -a.val → u b = u a * D) :
    ∃ (t d : ℕ) (D' : Matrix ((Fin n0 ⊕ Fin d) ⊕ Fin t) ((Fin n0 ⊕ Fin d) ⊕ Fin t) ℂ),
      D' * D' = 1 ∧ (∃ (u : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} → Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((Fin n0 ⊕ Fin d) ⊕ Fin t) ℂ)
      (v : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} → Matrix ((Fin n0 ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (fromBlocks (e c) 0 0 1) 0 0 1)) ∧ (∀ c, v c * u c = (1)) ∧
      ∀ c c₂ : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (1 : Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℂ) * u c * (D' : Matrix ((Fin n0 ⊕ Fin d) ⊕ Fin t) ((Fin n0 ⊕ Fin d) ⊕ Fin t) ℂ) ∧
        v c₂ = (D' : Matrix ((Fin n0 ⊕ Fin d) ⊕ Fin t) ((Fin n0 ⊕ Fin d) ⊕ Fin t) ℂ) * v c * (1 : Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℂ)) := by
  let inc : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} → {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} := fun a => ⟨Fin.cons 0 a.val, by
    have := a.property
    simp only [dotProduct] at this ⊢
    rw [Fin.sum_univ_succ]
    simpa using this⟩
  have hinc : Continuous inc := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa using continuous_const
    · change Continuous fun a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} => a.val i
      exact (continuous_apply i).comp continuous_subtype_val
  have inc0 : ∀ a, (inc a).val 0 = 0 := fun a => rfl
  obtain ⟨n, U, V, hU, hV, UV, VU⟩ := triv e hc hi
  have hpole : (Pi.single 0 1 : Fin (m + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
  obtain rfl : n = n0 := by
    have h1 : trace (U (inc ⟨_, hpole⟩) * V (inc ⟨_, hpole⟩)) =
        trace (u ⟨_, hpole⟩ * v ⟨_, hpole⟩) := by
      rw [UV _ (inc0 _).ge, uv ⟨_, hpole⟩ (inc ⟨_, hpole⟩) rfl]
    rw [trace_mul_comm, VU, trace_mul_comm, vu, trace_one, trace_one, Fintype.card_fin,
      Fintype.card_fin] at h1
    exact_mod_cast h1
  have hww : ∀ a, (V (inc a) * u a) * (v a * U (inc a)) = 1 := by
    intro a
    calc _ = V (inc a) * (u a * v a) * U (inc a) := by simp only [Matrix.mul_assoc]
      _ = (V (inc a) * U (inc a)) * (V (inc a) * U (inc a)) := by
        rw [uv a (inc a) rfl, ← UV _ (inc0 a).ge]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [VU, Matrix.one_mul]
  obtain ⟨t, d, c, hcn, W, hW, Wu, Wb⟩ := hE n (fun a => V (inc a) * u a)
    ((hV.comp hinc).matrix_mul hu)
    (fun a => (isUnit_iff_isUnit_det _).1 (IsUnit.of_mul_eq_one _ (hww a)))
  obtain ⟨W', hW', WW, WW'⟩ := inv_cont W hW Wu
  let tl : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} → {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1} := fun a => ⟨fun i => a.val i.succ, by
    have := a.property
    simp only [dotProduct] at this ⊢
    rw [Fin.sum_univ_succ] at this
    nlinarith [mul_self_nonneg (a.val 0)]⟩
  have htl : Continuous tl := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  have hDD : (fromBlocks (fromBlocks D 0 0 (-1)) 0 0 1 :
      Matrix ((Fin n ⊕ Fin d) ⊕ Fin t) ((Fin n ⊕ Fin d) ⊕ Fin t) ℂ) *
      fromBlocks (fromBlocks D 0 0 (-1)) 0 0 1 = 1 :=
    blk_sq (blk_sq hD (by simp)) (one_mul 1)
  refine ⟨t, d, fromBlocks (fromBlocks D 0 0 (-1)) 0 0 1, hDD, ?_⟩
  let UU : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} → Matrix ((κ ⊕ Fin d) ⊕ Fin t) ((Fin n ⊕ Fin d) ⊕ Fin t) ℂ :=
    fun b => fromBlocks (fromBlocks (U b) 0 0 1) 0 0 1
  let VV : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} → Matrix ((Fin n ⊕ Fin d) ⊕ Fin t) ((κ ⊕ Fin d) ⊕ Fin t) ℂ :=
    fun b => fromBlocks (fromBlocks (V b) 0 0 1) 0 0 1
  have hUU : Continuous UU := (hU.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_fromBlocks continuous_const continuous_const continuous_const
  have hVV : Continuous VV := (hV.matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_fromBlocks continuous_const continuous_const continuous_const
  have UV2 : ∀ a, 0 ≤ a.val 0 → UU a * VV a = fromBlocks (fromBlocks (e a) 0 0 1) 0 0 1 := by
    intro a ha
    simp only [UU, VV, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, UV a ha]
  have VU2 : ∀ a, VV a * UU a = 1 := by
    intro a
    simp only [UU, VV, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, VU, fromBlocks_one]
  have key : ∀ (a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}) (b : {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1}), b.val = Fin.cons 0 a.val →
      UU b * W (tl b) = fromBlocks (fromBlocks (u a) 0 0 (c a.val)) 0 0 1 := by
    intro a b hab
    obtain rfl : b = inc a := Subtype.ext hab
    rw [Wb a (tl (inc a)) (by funext i; simp [tl, inc])]
    have h1 : U (inc a) * (V (inc a) * u a) = u a := by
      rw [← Matrix.mul_assoc, UV _ (inc0 a).ge, ← uv a _ rfl, Matrix.mul_assoc, vu, Matrix.mul_one]
    simp only [UU, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.one_mul, h1]
  refine glue (r := m + 1) 1 _ (one_mul 1) hDD _ ?_ (fun b => UU b * W (tl b))
    (fun b => W' (tl b) * VV b) (hUU.matrix_mul (hW.comp htl)) ((hW'.comp htl).matrix_mul hVV)
    ?_ ?_ ?_
  · intro a b hab
    beta_reduce
    rw [he a b hab, Matrix.one_mul, Matrix.mul_one]
  · intro a ha
    calc UU a * W (tl a) * (W' (tl a) * VV a) = UU a * (W (tl a) * W' (tl a)) * VV a := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [WW, Matrix.mul_one, UV2 a ha]
  · intro a ha
    calc W' (tl a) * VV a * (UU a * W (tl a)) = W' (tl a) * (VV a * UU a) * W (tl a) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [VU2, Matrix.mul_one, WW']
  · intro a b ha hab
    let a' : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} := ⟨fun i => a.val i.succ, by
      have := a.property
      simp only [dotProduct] at this ⊢
      rw [Fin.sum_univ_succ, ha] at this
      simpa using this⟩
    let b' : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} := ⟨-a'.val, by simpa using a'.property⟩
    have h1 : a.val = Fin.cons 0 a'.val := by
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ha
      · simp [a']
    have h2 : b.val = Fin.cons 0 b'.val := by
      rw [hab]
      funext i
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using ha
      · simp [b', a']
    beta_reduce
    rw [key a' a h1, key b' b h2, hub a' b' rfl, hcn, Matrix.one_mul]
    simp [fromBlocks_multiply]

end

lemma blk_idem {α β : Type} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A * A = A) (hB : B * B = B) :
    fromBlocks A 0 0 B * fromBlocks A 0 0 B = fromBlocks A 0 0 B := by
  rw [fromBlocks_multiply]; simp [hA, hB]


/-- Bott periodicity, spheres of even dimension: an invertible complex matrix function on the sphere
S^(2 k) extends, after adding an identity block, to an invertible matrix function on the ball. -/
def H1 : Prop :=
  ∀ k N : ℕ,
    let S := {a : Fin (2 * k + 1) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (2 * k + 1) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix (Fin N) (Fin N) ℂ), (∀ a, IsUnit (w a).det) →
      ∃ t : ℕ, ∃ W : C(B, Matrix (Fin N ⊕ Fin t) (Fin N ⊕ Fin t) ℂ), (∀ x, IsUnit (W x).det) ∧
        ∀ (a : S) (x : B), x.val = a.val → W x = fromBlocks (w a) 0 0 1

/-- Bott periodicity, spheres of odd dimension: an invertible complex matrix function on the sphere
S^(2 k + 1) extends to an invertible matrix function on the ball, after adding an identity block and
the restriction of a real linear map c (copies of a Clifford matrix generate the homotopy group). -/
def H2 : Prop :=
  ∀ k N : ℕ,
    let S := {a : Fin (2 * k + 2) → ℝ // dotProduct a a = 1}
    let B := {x : Fin (2 * k + 2) → ℝ // dotProduct x x ≤ 1}
    ∀ w : C(S, Matrix (Fin N) (Fin N) ℂ), (∀ a, IsUnit (w a).det) →
      ∃ (t d : ℕ) (c : (Fin (2 * k + 2) → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ),
        ∃ W : C(B, Matrix ((Fin N ⊕ Fin d) ⊕ Fin t) ((Fin N ⊕ Fin d) ⊕ Fin t) ℂ),
          (∀ x, IsUnit (W x).det) ∧ ∀ (a : S) (x : B), x.val = a.val →
            W x = fromBlocks (fromBlocks (w a) 0 0 (c a.val)) 0 0 1

lemma ext_all (h1 : H1) (h2 : H2) (m : ℕ) : (∀ (n : ℕ) (w : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} → Matrix (Fin n) (Fin n) ℂ), Continuous w → (∀ a, IsUnit (w a).det) →
      ∃ (t d : ℕ) (c : (Fin (m + 1) → ℝ) → Matrix (Fin d) (Fin d) ℂ), (∀ x, c (-x) = -c x) ∧
        ∃ W : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1} → Matrix ((Fin n ⊕ Fin d) ⊕ Fin t) ((Fin n ⊕ Fin d) ⊕ Fin t) ℂ,
          Continuous W ∧ (∀ x, IsUnit (W x).det) ∧ ∀ (a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1}) (x : {x : Fin (m + 1) → ℝ // dotProduct x x ≤ 1}), x.val = a.val →
            W x = fromBlocks (fromBlocks (w a) 0 0 (c a.val)) 0 0 1) := by
  intro n w hw hu
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · obtain ⟨t, W, Wu, Wb⟩ := h1 k n ⟨w, hw⟩ hu
    let φ : (Fin n ⊕ Fin 0) ⊕ Fin t ≃ Fin n ⊕ Fin t :=
      (Equiv.sumEmpty (Fin n) (Fin 0)).sumCongr (Equiv.refl _)
    refine ⟨t, 0, fun _ => 0, fun _ => by simp, fun x => (W x).submatrix φ φ,
      W.continuous.matrix_submatrix _ _, fun x => ?_, fun a x hx => ?_⟩
    · rw [det_submatrix_equiv_self]; exact Wu x
    · beta_reduce
      rw [Wb a x hx]
      ext i j
      rcases i with (i | i) | i
      · rcases j with (j | j) | j
        · simp [φ]
        · exact j.elim0
        · simp [φ]
      · exact i.elim0
      · rcases j with (j | j) | j
        · simp [φ]
        · exact j.elim0
        · simp [φ]
  · obtain ⟨t, d, c, W, Wu, Wb⟩ := h2 k n ⟨w, hw⟩ hu
    exact ⟨t, d, c, fun x => map_neg c x, W, W.continuous, Wu, Wb⟩

lemma flat {r : ℕ} {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] (t d : ℕ)
    (T : Matrix β β ℂ) (e : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix α α ℂ) (f : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β β ℂ)
    (h : (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix ((α ⊕ Fin t) ⊕ Fin d) β ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β ((α ⊕ Fin t) ⊕ Fin d) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (fromBlocks (e c) 0 0 1) 0 0 1)) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (1 : Matrix ((α ⊕ Fin t) ⊕ Fin d) ((α ⊕ Fin t) ⊕ Fin d) ℂ) * u c * (T : Matrix β β ℂ) ∧
        v c₂ = (T : Matrix β β ℂ) * v c * (1 : Matrix ((α ⊕ Fin t) ⊕ Fin d) ((α ⊕ Fin t) ⊕ Fin d) ℂ))) :
    (∃ (u : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix (α ⊕ Fin (t + d)) β ℂ)
      (v : {a : Fin (r + 1) → ℝ // dotProduct a a = 1} → Matrix β (α ⊕ Fin (t + d)) ℂ),
      Continuous u ∧ Continuous v ∧ (∀ c, u c * v c = (fromBlocks (e c) 0 0 1)) ∧ (∀ c, v c * u c = f c) ∧
      ∀ c c₂ : {a : Fin (r + 1) → ℝ // dotProduct a a = 1}, c₂.val = -c.val →
        u c₂ = (1 : Matrix (α ⊕ Fin (t + d)) (α ⊕ Fin (t + d)) ℂ) * u c * (T : Matrix β β ℂ) ∧
        v c₂ = (T : Matrix β β ℂ) * v c * (1 : Matrix (α ⊕ Fin (t + d)) (α ⊕ Fin (t + d)) ℂ)) := by
  let φ : α ⊕ Fin (t + d) ≃ (α ⊕ Fin t) ⊕ Fin d :=
    ((Equiv.refl α).sumCongr finSumFinEquiv.symm).trans (Equiv.sumAssoc α (Fin t) (Fin d)).symm
  have hφ : ∀ A : Matrix α α ℂ, (fromBlocks (fromBlocks A 0 0 1) 0 0 1 :
      Matrix ((α ⊕ Fin t) ⊕ Fin d) ((α ⊕ Fin t) ⊕ Fin d) ℂ).submatrix φ φ = fromBlocks A 0 0 1 := by
    intro A
    ext i j
    rcases i with i | i
    · rcases j with j | j
      · simp [φ]
      · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
        rcases j with j | j <;> simp [φ]
    · obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
      rcases j with j | j
      · rcases i with i | i <;> simp [φ]
      · obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
        rcases i with i | i <;> rcases j with j | j <;> simp [φ, Matrix.one_apply, Fin.ext_iff] <;> omega
  obtain ⟨u, v, hu, hv, uv, vu, hb⟩ := h
  refine ⟨fun a => (u a).submatrix φ id, fun a => (v a).submatrix id φ, hu.matrix_submatrix _ _,
    hv.matrix_submatrix _ _, fun a => ?_, fun a => ?_, fun a b hab => ⟨?_, ?_⟩⟩
  · beta_reduce
    rw [← hφ, ← uv a]
    exact submatrix_mul_equiv (u a) (v a) φ (Equiv.refl β) φ
  · beta_reduce
    rw [← vu a]
    exact (submatrix_mul_equiv (v a) (u a) id φ id)
  · beta_reduce
    rw [(hb a b hab).1, Matrix.one_mul, Matrix.one_mul]
    rfl
  · beta_reduce
    rw [(hb a b hab).2, Matrix.mul_one, Matrix.mul_one]
    rfl

theorem reduce : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 r
  induction r with
  | zero =>
    intro N S e hc hi he
    have hpole : (Pi.single 0 1 : Fin (0 + 1) → ℝ) ⬝ᵥ Pi.single 0 1 = 1 := by simp
    have hconst : ∀ a, e a = e ⟨_, hpole⟩ := by
      intro a
      have h3 : a.val 0 * a.val 0 = 1 := by simpa [dotProduct] using a.property
      rcases mul_self_eq_one_iff.1 h3 with h | h
      · congr 1
        apply Subtype.ext
        funext i
        obtain rfl : i = 0 := Fin.ext (by omega)
        rw [h]; simp
      · refine he ⟨_, hpole⟩ a ?_
        funext i
        obtain rfl : i = 0 := Fin.ext (by omega)
        rw [h]; simp
    obtain ⟨p, q, ⟨u, v, hu, hv, uv, vu, hb⟩, -, -⟩ := ex_std
      (fromBlocks (e ⟨_, hpole⟩) 0 0 (1 : Matrix (Fin 0) (Fin 0) ℂ)) 1
      (blk_idem (hi _) (one_mul 1)) (by rw [Matrix.one_mul, Matrix.mul_one]) (one_mul 1) 0
    refine ⟨0, p, q, u, v, hu, hv, fun a => ?_, vu, fun a b hab => ⟨?_, ?_⟩⟩
    · rw [uv, hconst a]
    · rw [(hb a b hab).1, Matrix.one_mul]
    · rw [(hb a b hab).2, Matrix.mul_one]
  | succ m ih =>
    intro N S e hc hi he
    let inc : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} → {a : Fin (m + 1 + 1) → ℝ // dotProduct a a = 1} := fun a => ⟨Fin.cons 0 a.val, by
      have := a.property
      simp only [dotProduct] at this ⊢
      rw [Fin.sum_univ_succ]
      simpa using this⟩
    have hinc : Continuous inc := by
      refine Continuous.subtype_mk ?_ _
      refine continuous_pi fun i => ?_
      refine Fin.cases ?_ (fun i => ?_) i
      · simpa using continuous_const
      · change Continuous fun a : {a : Fin (m + 1) → ℝ // dotProduct a a = 1} => a.val i
        exact (continuous_apply i).comp continuous_subtype_val
    obtain ⟨t, p, q, u, v, hu, hv, uv, vu, hb⟩ := ih N (fun a => e (inc a)) (hc.comp hinc)
      (fun a => hi _) (fun a b hab => he _ _ (by
        funext i
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [inc]
        · simp [inc, hab]))
    let ψ : Fin (p + q) ≃ Fin p ⊕ Fin q := finSumFinEquiv.symm
    let D : Matrix (Fin (p + q)) (Fin (p + q)) ℂ := (fromBlocks (-1) 0 0 1).submatrix ψ ψ
    have hD : D * D = 1 := by
      have h3 := submatrix_mul_equiv (fromBlocks (-1) 0 0 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ)
        (fromBlocks (-1) 0 0 1 : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ) ψ ψ ψ
      rw [sgn_sq] at h3
      exact h3.trans (submatrix_one_equiv ψ)
    obtain ⟨t2, d, D', hD', hI⟩ := cell m (ext_all h1 h2 m) (κ := Fin N ⊕ Fin t)
      (fun a => fromBlocks (e a) 0 0 1)
      (hc.matrix_fromBlocks continuous_const continuous_const continuous_const)
      (fun a => blk_idem (hi a) (one_mul 1)) (fun a b hab => by beta_reduce; rw [he a b hab])
      (p + q) D hD (fun a => (u a).submatrix id ψ) (fun a => (v a).submatrix ψ id)
      (hu.matrix_submatrix _ _) (hv.matrix_submatrix _ _)
      (fun a b hab => by
        obtain rfl : b = inc a := Subtype.ext hab
        beta_reduce
        rw [← uv a]
        exact submatrix_mul_equiv (u a) (v a) id ψ id)
      (fun a => by
        have h3 := submatrix_mul_equiv (v a) (u a) ψ (Equiv.refl _) ψ
        rw [vu a] at h3
        exact h3.trans (submatrix_one_equiv ψ))
      (fun a b hab => by
        beta_reduce
        rw [(hb a b hab).1]
        exact (submatrix_mul_equiv (u a) _ id ψ ψ).symm)
    obtain ⟨P, Q, hS, -, -⟩ := ex_std (1 : Matrix ((Fin (p + q) ⊕ Fin d) ⊕ Fin t2)
      ((Fin (p + q) ⊕ Fin d) ⊕ Fin t2) ℂ) D' (one_mul 1) (by rw [Matrix.mul_one, hD']) hD' (m + 1)
    have hT := iso_trans (r := m + 1) (fun a => blk_idem (blk_idem (blk_idem (hi a) (one_mul 1))
      (one_mul 1)) (one_mul 1)) hD' (fun _ => one_mul 1) hI hS
    obtain ⟨u', v', hu', hv', uv', vu', hb'⟩ :=
      flat t (d + t2) _ _ _ (flat d t2 _ (fun a => fromBlocks (e a) 0 0 1) _ hT)
    refine ⟨t + (d + t2), P, Q, u', v', hu', hv', uv', vu', fun a b hab => ⟨?_, ?_⟩⟩
    · rw [(hb' a b hab).1, Matrix.one_mul]
    · rw [(hb' a b hab).2, Matrix.mul_one]


namespace Bott
open Filter Topology

section spectral
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

lemma sq_step (X Y : A) (hXY : Commute X Y) (z : ℂ) :
    (Y + z • X) * (Y + (-z) • X) = Y ^ 2 + (-z ^ 2) • X ^ 2 := by
  have h := hXY.eq
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h, smul_smul, sq, smul_add]
  module

lemma unit_pow (b : A) (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) + z • b)) (k : ℕ) :
    ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) ^ 2 ^ k + z • b ^ 2 ^ k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    intro w hw
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-w) (n := 2) (by norm_num)
    have hz1 : ‖z‖ = 1 := by
      have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz, norm_neg, hw]
      nlinarith [norm_nonneg z]
    have hc : Commute (b ^ 2 ^ k) ((1 - b) ^ 2 ^ k) :=
      ((Commute.one_right b).sub_right (Commute.refl b)).pow_pow _ _
    have h1 := (ih z hz1).mul (ih (-z) (by rw [norm_neg, hz1]))
    rw [sq_step _ _ hc, hz, neg_neg, ← pow_mul, ← pow_mul, ← pow_succ] at h1
    exact h1

/-- the approximations of the spectral idempotent -/
noncomputable def Q (b : A) (k : ℕ) (w : ℂ) : A :=
  (w • b ^ 2 ^ k) * Ring.inverse ((1 - b) ^ 2 ^ k + w • b ^ 2 ^ k)

lemma Q_step (b : A) (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) + z • b)) (k : ℕ) (z : ℂ)
    (hz : ‖z‖ = 1) : (2 : ℂ) • Q b (k + 1) (-z ^ 2) = Q b k z + Q b k (-z) := by
  have hc : Commute (b ^ 2 ^ k) ((1 - b) ^ 2 ^ k) :=
    ((Commute.one_right b).sub_right (Commute.refl b)).pow_pow _ _
  have u1 := unit_pow b h k z hz
  have u2 := unit_pow b h k (-z) (by rw [norm_neg, hz])
  have u3 := unit_pow b h (k + 1) (-z ^ 2) (by rw [norm_neg, norm_pow, hz, one_pow])
  have e3 : (1 - b) ^ 2 ^ (k + 1) + (-z ^ 2) • b ^ 2 ^ (k + 1) =
      ((1 - b) ^ 2 ^ k + z • b ^ 2 ^ k) * ((1 - b) ^ 2 ^ k + (-z) • b ^ 2 ^ k) := by
    rw [sq_step _ _ hc, ← pow_mul, ← pow_mul, ← pow_succ]
  unfold Q
  rw [show b ^ 2 ^ (k + 1) = b ^ 2 ^ k * b ^ 2 ^ k by rw [pow_succ, pow_mul, sq]] at *
  set X := b ^ 2 ^ k
  set Y := (1 - b) ^ 2 ^ k
  have cD : Commute (Y + z • X) (Y + (-z) • X) := by
    have a1 : Commute Y (Y + (-z) • X) := (Commute.refl Y).add_right (hc.symm.smul_right _)
    have a2 : Commute X (Y + (-z) • X) := hc.add_right ((Commute.refl X).smul_right _)
    exact a1.add_left (a2.smul_left _)
  refine u3.mul_right_cancel ?_
  rw [smul_mul_assoc, mul_assoc, Ring.inverse_mul_cancel _ u3, mul_one, e3, add_mul,
    mul_assoc (z • X), ← mul_assoc (Ring.inverse _) (Y + z • X), Ring.inverse_mul_cancel _ u1,
    one_mul, cD.eq, mul_assoc ((-z) • X), ← mul_assoc (Ring.inverse _) (Y + (-z) • X),
    Ring.inverse_mul_cancel _ u2, one_mul]
  simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  module

lemma Q_lip0 (b : A) (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) + z • b)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s t : ℝ, ‖Q b 0 (Complex.exp (s * Complex.I)) -
      Q b 0 (Complex.exp (t * Complex.I))‖ ≤ L * |s - t| := by
  let R : ℂ → A := fun z => Ring.inverse ((1 - b) + z • b)
  have hR : ContinuousOn R (Metric.sphere 0 1) := by
    intro z hz
    have hz1 : ‖z‖ = 1 := by simpa using hz
    obtain ⟨u, hu⟩ := h z hz1
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    have h2 : ContinuousAt (fun z : ℂ => (1 - b) + z • b) z := by fun_prop
    exact (ContinuousAt.comp (f := fun z : ℂ => (1 - b) + z • b) h1 h2).continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn hR
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1 (by simp))
  refine ⟨‖b‖ * C * ‖1 - b‖ * C, by positivity, fun s t => ?_⟩
  set w := Complex.exp (s * Complex.I) with hw
  set v := Complex.exp (t * Complex.I) with hv
  have nw : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I s
  have nv : ‖v‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hd : ‖w - v‖ ≤ |s - t| := by
    have e1 : w - v = v * (Complex.exp (Complex.I * ((s - t : ℝ) : ℂ)) - 1) := by
      rw [mul_sub, mul_one, hv, ← Complex.exp_add, hw]
      congr 2
      push_cast; ring
    rw [e1, norm_mul, nv, one_mul]
    exact (Real.norm_exp_I_mul_ofReal_sub_one_le).trans (by rw [Real.norm_eq_abs])
  have cb : ∀ z : ℂ, Commute b ((1 - b) + z • b) := fun z =>
    ((Commute.one_right b).sub_right (Commute.refl b)).add_right ((Commute.refl b).smul_right z)
  have e2 : Q b 0 w - Q b 0 v = (w - v) • (b * R w * (1 - b) * R v) := by
    have uw := h w nw
    have uv := h v nv
    have k1 : w • ((1 - b) + v • b) - v • ((1 - b) + w • b) = (w - v) • (1 - b) := by module
    have k2 : R w * (w • ((1 - b) + v • b) - v • ((1 - b) + w • b)) * R v = w • R w - v • R v := by
      rw [mul_sub, sub_mul, mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_mul_assoc,
        mul_assoc, Ring.mul_inverse_cancel _ uv, mul_one, Ring.inverse_mul_cancel _ uw, one_mul]
    rw [k1] at k2
    simp only [Q, pow_zero, pow_one]
    change (w • b) * R w - (v • b) * R v = _
    rw [mul_assoc b, mul_assoc b]
    rw [show (w - v) • (b * (R w * (1 - b) * R v)) = b * (R w * ((w - v) • (1 - b)) * R v) by
      simp only [mul_smul_comm, smul_mul_assoc], k2]
    simp only [mul_sub, mul_smul_comm, smul_mul_assoc]
  rw [e2, norm_smul]
  have b1 : ‖b * R w * (1 - b) * R v‖ ≤ ‖b‖ * C * ‖1 - b‖ * C := by
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul ?_ (hC v (by simpa using nv)) (norm_nonneg _) (by positivity)
    refine (norm_mul_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    refine (norm_mul_le _ _).trans ?_
    exact mul_le_mul_of_nonneg_left (hC w (by simpa using nw)) (norm_nonneg _)
  rw [mul_comm]
  exact mul_le_mul b1 hd (norm_nonneg _) (by positivity)

lemma Q_rec (b : A) (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) + z • b)) (k : ℕ) (t : ℝ) :
    Q b (k + 1) (Complex.exp (t * Complex.I)) = (1 / 2 : ℂ) •
      (Q b k (Complex.exp (((t + Real.pi) / 2 : ℝ) * Complex.I)) +
       Q b k (Complex.exp (((t + Real.pi) / 2 + Real.pi : ℝ) * Complex.I))) := by
  have e1 : Complex.exp (((t + Real.pi) / 2 + Real.pi : ℝ) * Complex.I) =
      -Complex.exp (((t + Real.pi) / 2 : ℝ) * Complex.I) := by
    rw [show (((t + Real.pi) / 2 + Real.pi : ℝ) : ℂ) * Complex.I =
      ((t + Real.pi) / 2 : ℝ) * Complex.I + Real.pi * Complex.I by push_cast; ring,
      Complex.exp_add, Complex.exp_pi_mul_I]
    ring
  have e2 : -Complex.exp (((t + Real.pi) / 2 : ℝ) * Complex.I) ^ 2 =
      Complex.exp (t * Complex.I) := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * (((t + Real.pi) / 2 : ℝ) * Complex.I) =
      t * Complex.I + Real.pi * Complex.I by push_cast; ring, Complex.exp_add,
      Complex.exp_pi_mul_I]
    ring
  rw [e1, ← Q_step b h k _ (Complex.norm_exp_ofReal_mul_I _), e2, smul_smul]
  norm_num

lemma Q_lip (b : A) (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) + z • b)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ k : ℕ, ∀ s t : ℝ, ‖Q b k (Complex.exp (s * Complex.I)) -
      Q b k (Complex.exp (t * Complex.I))‖ ≤ L * (1 / 2) ^ k * |s - t| := by
  obtain ⟨L, hL, h0⟩ := Q_lip0 b h
  refine ⟨L, hL, fun k => ?_⟩
  induction k with
  | zero => simpa using h0
  | succ k ih =>
    intro s t
    rw [Q_rec b h, Q_rec b h, ← smul_sub, add_sub_add_comm, norm_smul]
    have i1 := ih ((s + Real.pi) / 2) ((t + Real.pi) / 2)
    have i2 := ih ((s + Real.pi) / 2 + Real.pi) ((t + Real.pi) / 2 + Real.pi)
    have a1 : |(s + Real.pi) / 2 - (t + Real.pi) / 2| = |s - t| / 2 := by
      rw [show (s + Real.pi) / 2 - (t + Real.pi) / 2 = (s - t) / 2 by ring, abs_div, abs_two]
    have a2 : |(s + Real.pi) / 2 + Real.pi - ((t + Real.pi) / 2 + Real.pi)| = |s - t| / 2 := by
      rw [← a1]; congr 1; ring
    rw [a1] at i1
    rw [a2] at i2
    have i3 := (norm_add_le _ _).trans (add_le_add i1 i2)
    have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [n2, pow_succ]
    linarith

/-- The spectral idempotent of the half plane `Re > 1/2`. -/
lemma spectral (b : A) (h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) + z • b)) :
    ∃ P : A, P * P = P ∧ Tendsto (fun k => Q b k 1) atTop (𝓝 P) := by
  obtain ⟨L, hL, hk⟩ := Q_lip b h
  have x0 : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp
  have xp : Complex.exp (((Real.pi : ℝ) : ℂ) * Complex.I) = -1 := Complex.exp_pi_mul_I
  have hC : CauchySeq fun k => Q b k 1 := by
    refine cauchySeq_of_le_geometric (1 / 2) (L * (2 * Real.pi)) (by norm_num) fun k => ?_
    rw [dist_comm, dist_eq_norm]
    have e := Q_rec b h k 0
    rw [x0] at e
    have e' : Q b (k + 1) 1 - Q b k 1 = (1 / 2 : ℂ) •
        ((Q b k (Complex.exp (((0 + Real.pi) / 2 : ℝ) * Complex.I)) - Q b k 1) +
         (Q b k (Complex.exp (((0 + Real.pi) / 2 + Real.pi : ℝ) * Complex.I)) - Q b k 1)) := by
      rw [e]; module
    rw [e', norm_smul]
    have i1 := hk k ((0 + Real.pi) / 2) 0
    have i2 := hk k ((0 + Real.pi) / 2 + Real.pi) 0
    rw [x0] at i1 i2
    rw [abs_of_nonneg (by have := Real.pi_pos; linarith)] at i1 i2
    have i3 := (norm_add_le _ _).trans (add_le_add i1 i2)
    have n2 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [n2]
    have i4 : 0 ≤ L * (1 / 2) ^ k * Real.pi := by have := Real.pi_pos; positivity
    linarith
  obtain ⟨P, hP⟩ := cauchySeq_tendsto_of_complete hC
  have hd : Tendsto (fun k => Q b k 1 - Q b k (-1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => L * (1 / 2) ^ k * Real.pi) (fun k => ?_) ?_
    · have := hk k 0 Real.pi
      rw [x0, xp, zero_sub, abs_neg, abs_of_pos Real.pi_pos] at this
      exact this
    · have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
        (by norm_num)).const_mul L).mul_const Real.pi
      simpa using this
  have key : ∀ k, Q b k 1 + Q b k (-1) = (2 : ℂ) • (Q b k (-1) * Q b k 1) := by
    intro k
    have u1 := unit_pow b h k 1 (by simp)
    have u2 := unit_pow b h k (-1) (by simp)
    have hc : Commute (b ^ 2 ^ k) ((1 - b) ^ 2 ^ k) :=
      ((Commute.one_right b).sub_right (Commute.refl b)).pow_pow _ _
    unfold Q
    set X := b ^ 2 ^ k
    set Y := (1 - b) ^ 2 ^ k
    have a2 : ∀ z : ℂ, Commute X (Y + z • X) := fun z =>
      hc.add_right ((Commute.refl X).smul_right _)
    have cD : Commute (Y + (-1 : ℂ) • X) (Y + (1 : ℂ) • X) := by
      have a1 : Commute Y (Y + (1 : ℂ) • X) := (Commute.refl Y).add_right (hc.symm.smul_right _)
      exact a1.add_left ((a2 1).smul_left _)
    refine (u1.mul u2).mul_right_cancel ?_
    have k1 : (-1 : ℂ) • X * Ring.inverse (Y + (-1 : ℂ) • X) * ((1 : ℂ) • X *
        Ring.inverse (Y + (1 : ℂ) • X)) * ((Y + (1 : ℂ) • X) * (Y + (-1 : ℂ) • X)) =
        ((-1 : ℂ) • X) * ((1 : ℂ) • X) := by
      calc _ = (-1 : ℂ) • X * Ring.inverse (Y + (-1 : ℂ) • X) * ((1 : ℂ) • X) *
            (Ring.inverse (Y + (1 : ℂ) • X) * (Y + (1 : ℂ) • X)) * (Y + (-1 : ℂ) • X) := by
              simp only [mul_assoc]
        _ = (-1 : ℂ) • X * Ring.inverse (Y + (-1 : ℂ) • X) * (((1 : ℂ) • X) *
            (Y + (-1 : ℂ) • X)) := by
              rw [Ring.inverse_mul_cancel _ u1, mul_one]; simp only [mul_assoc]
        _ = (-1 : ℂ) • X * (Ring.inverse (Y + (-1 : ℂ) • X) * (Y + (-1 : ℂ) • X)) *
            ((1 : ℂ) • X) := by
              rw [((a2 (-1)).smul_left 1).eq]; simp only [mul_assoc]
        _ = _ := by rw [Ring.inverse_mul_cancel _ u2, mul_one]
    rw [smul_mul_assoc (2 : ℂ), k1, add_mul, mul_assoc ((1 : ℂ) • X),
      ← mul_assoc (Ring.inverse _) (Y + (1 : ℂ) • X),
      Ring.inverse_mul_cancel _ u1, one_mul, ← cD.eq, mul_assoc ((-1 : ℂ) • X),
      ← mul_assoc (Ring.inverse _) (Y + (-1 : ℂ) • X), Ring.inverse_mul_cancel _ u2, one_mul]
    simp only [mul_add, smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
    module
  have hm : Tendsto (fun k => Q b k (-1)) atTop (𝓝 P) := by
    have := hP.sub hd
    simpa using this
  have l1 := hP.add hm
  have l2 := (hm.mul hP).const_smul (2 : ℂ)
  rw [funext key] at l1
  have l3 := tendsto_nhds_unique l1 l2
  refine ⟨P, ?_, hP⟩
  have l4 : (2 : ℂ) • P = (2 : ℂ) • (P * P) := by rw [← l3, two_smul]
  exact (smul_right_injective A (two_ne_zero (α := ℂ)) l4).symm

end spectral
end Bott

namespace Bott
open Filter Topology Matrix

section loops
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- invertible matrix functions -/
def Inv (Y ι : Type) [TopologicalSpace Y] [Fintype ι] [DecidableEq ι] :
    Set C(Y, Matrix ι ι ℂ) := {f | ∀ y, IsUnit (f y).det}

/-- a homotopy gives a path -/
lemma mkpath {Y : Type} [TopologicalSpace Y] (H : ℝ × Y → Matrix ι ι ℂ) (hH : Continuous H)
    (hu : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ y, IsUnit (H (t, y)).det) (f g : C(Y, Matrix ι ι ℂ))
    (h0 : ∀ y, H (0, y) = f y) (h1 : ∀ y, H (1, y) = g y) : JoinedIn (Inv Y ι) f g := by
  let F : C(unitInterval × Y, Matrix ι ι ℂ) :=
    ⟨fun p => H ((p.1 : ℝ), p.2), hH.comp (by fun_prop)⟩
  refine ⟨⟨F.curry, ?_, ?_⟩, fun t y => hu t t.2 y⟩
  · ext y : 1
    exact h0 y
  · ext y : 1
    exact h1 y

lemma mappath {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] {f g : C(Y, Matrix ι ι ℂ)}
    (h : JoinedIn (Inv Y ι) f g) (Φ : C(Y, Matrix ι ι ℂ) → C(Y', Matrix κ κ ℂ)) (hΦ : Continuous Φ)
    (hm : ∀ f ∈ Inv Y ι, Φ f ∈ Inv Y' κ) : JoinedIn (Inv Y' κ) (Φ f) (Φ g) := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.map hΦ, fun t => hm _ (hp t)⟩

/-- pointwise operations on functions are continuous -/
lemma cont_op {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [LocallyCompactSpace Y]
    (Φ : C(Y, Matrix ι ι ℂ) → C(Y', Matrix κ κ ℂ))
    (h : Continuous fun p : C(Y, Matrix ι ι ℂ) × Y' => Φ p.1 p.2) : Continuous Φ :=
  ContinuousMap.continuous_of_continuous_uncurry _ h

/-- block sum with the identity -/
noncomputable def st (κ : Type) [Fintype κ] [DecidableEq κ] {Y : Type} [TopologicalSpace Y]
    (f : C(Y, Matrix ι ι ℂ)) : C(Y, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :=
  ⟨fun y => fromBlocks (f y) 0 0 1,
    f.continuous.matrix_fromBlocks continuous_const continuous_const continuous_const⟩

lemma st_mem {Y : Type} [TopologicalSpace Y] {f : C(Y, Matrix ι ι ℂ)} (h : f ∈ Inv Y ι) :
    st κ f ∈ Inv Y (ι ⊕ κ) := fun y => by
  change IsUnit (fromBlocks (f y) 0 0 1).det
  rw [det_fromBlocks_zero₂₁, det_one, mul_one]; exact h y

lemma st_path {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] {f g : C(Y, Matrix ι ι ℂ)}
    (h : JoinedIn (Inv Y ι) f g) : JoinedIn (Inv Y (ι ⊕ κ)) (st κ f) (st κ g) := by
  refine mappath h (st κ) (cont_op _ ?_) fun f hf => st_mem hf
  have : Continuous fun p : C(Y, Matrix ι ι ℂ) × Y => p.1 p.2 := by fun_prop
  exact this.matrix_fromBlocks continuous_const continuous_const continuous_const

/-- polynomials of degree at most `J` in the circle variable -/
def Pol {X : Type} [TopologicalSpace X] {ι : Type} [Fintype ι] [DecidableEq ι] : ℕ → C(Circle × X, Matrix ι ι ℂ) → Prop
  | 0, f => ∃ a : C(X, Matrix ι ι ℂ), ∀ z x, f (z, x) = a x
  | J + 1, f => ∃ (a : C(X, Matrix ι ι ℂ)) (q : C(Circle × X, Matrix ι ι ℂ)), Pol J q ∧
      ∀ z x, f (z, x) = a x + (z : ℂ) • q (z, x)

noncomputable def blk {Y : Type} [TopologicalSpace Y] (a : C(Y, Matrix ι ι ℂ)) (b : C(Y, Matrix ι κ ℂ))
    (c : C(Y, Matrix κ ι ℂ)) (d : C(Y, Matrix κ κ ℂ)) : C(Y, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :=
  ⟨fun y => fromBlocks (a y) (b y) (c y) (d y),
    a.continuous.matrix_fromBlocks b.continuous c.continuous d.continuous⟩

lemma pol_blk (J : ℕ) : ∀ (q : C(Circle × X, Matrix ι ι ℂ)) (c : Matrix ι ι ℂ), Pol J q →
    Pol J (blk 0 q (ContinuousMap.const _ c) 0) := by
  induction J with
  | zero =>
    rintro q c ⟨a, ha⟩
    exact ⟨blk 0 a (ContinuousMap.const _ c) 0, fun z x => by simp [blk, ha]⟩
  | succ J ih =>
    rintro q c ⟨a, q', hq', h⟩
    refine ⟨blk 0 a (ContinuousMap.const _ c) 0, blk 0 q' (ContinuousMap.const _ 0) 0,
      ih q' 0 hq', fun z x => ?_⟩
    simp [blk, h, fromBlocks_smul, fromBlocks_add]

/-- Higman's trick -/
lemma higman (a q : Matrix ι ι ℂ) (z : ℂ) (t : ℂ) :
    (fromBlocks (1 : Matrix ι ι ℂ) (-(t • q)) 0 (1 : Matrix ι ι ℂ) *
      fromBlocks a q (-(z • (1 : Matrix ι ι ℂ))) (1 : Matrix ι ι ℂ)) *
      fromBlocks (1 : Matrix ι ι ℂ) 0 ((t * z) • (1 : Matrix ι ι ℂ)) (1 : Matrix ι ι ℂ) =
      fromBlocks (a + (t * z) • q + (t * z) • q - (t * t * z) • q) (q - t • q) (-(z • 1) + (t * z) • 1) 1 := by
  simp only [fromBlocks_multiply]
  congr 1
  all_goals simp
  all_goals module

lemma lin_step (f q : C(Circle × X, Matrix ι ι ℂ)) (a : C(X, Matrix ι ι ℂ)) (hf : f ∈ Inv _ ι)
    (h : ∀ z x, f (z, x) = a x + (z : ℂ) • q (z, x)) :
    ∃ g : C(Circle × X, Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ), JoinedIn (Inv _ (ι ⊕ ι)) (st ι f) g ∧
      ∀ z x, g (z, x) = fromBlocks (a x) (q (z, x)) (-((z : ℂ) • 1)) 1 := by
  let g : C(Circle × X, Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) :=
    ⟨fun p => fromBlocks (a p.2) (q p) (-((p.1 : ℂ) • 1)) 1, by
      refine Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩
  refine ⟨g, JoinedIn.symm (mkpath (fun p => (fromBlocks 1 (-((p.1 : ℂ) • q p.2)) 0 1 * g p.2) *
    fromBlocks 1 0 (((p.1 : ℂ) * (p.2.1 : ℂ)) • 1) 1) ?_ ?_ _ _ ?_ ?_), fun z x => rfl⟩
  · refine ((Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop)).matrix_mul (by fun_prop)).matrix_mul
      (Continuous.matrix_fromBlocks (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop))
  · intro t _ y
    have k : (fromBlocks 1 (-(((1 : ℝ) : ℂ) • q y)) 0 1 * g y) *
        fromBlocks 1 0 ((((1 : ℝ) : ℂ) * (y.1 : ℂ)) • 1) 1 = fromBlocks (f y) 0 0 1 := by
      change (_ * fromBlocks (a y.2) (q y) (-((y.1 : ℂ) • 1)) 1) * _ = _
      rw [higman]
      obtain ⟨z, x⟩ := y
      rw [h]
      simp
    have k1 := congrArg det k
    rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂,
      det_fromBlocks_zero₂₁] at k1
    simp only [det_one, mul_one, one_mul] at k1
    rw [det_mul, det_mul, det_fromBlocks_zero₂₁, det_fromBlocks_zero₁₂]
    simp only [det_one, mul_one, one_mul]
    rw [k1]; exact hf y
  · intro y; simp
  · intro y
    change (_ * fromBlocks (a y.2) (q y) (-((y.1 : ℂ) • 1)) 1) * _ = fromBlocks (f y) 0 0 1
    rw [higman]
    obtain ⟨z, x⟩ := y
    rw [h]
    simp

/-- Every polynomial loop is stably a linear loop. -/
lemma linearize (J : ℕ) : ∀ (ι : Type) [Fintype ι] [DecidableEq ι]
    (f : C(Circle × X, Matrix ι ι ℂ)), f ∈ Inv _ ι → Pol (J + 1) f →
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (g : C(Circle × X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)),
      JoinedIn (Inv _ (ι ⊕ κ)) (st κ f) g ∧ ∃ a b : C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ),
        ∀ z x, g (z, x) = a x + (z : ℂ) • b x := by
  induction J with
  | zero =>
    rintro ι _ _ f hf ⟨a, q, ⟨b, hb⟩, h⟩
    refine ⟨Fin 0, inferInstance, inferInstance, st _ f, JoinedIn.refl (st_mem hf),
      st _ a, blk b 0 0 0, fun z x => ?_⟩
    simp [st, blk, h, hb, fromBlocks_smul, fromBlocks_add]
  | succ J ih =>
    rintro ι _ _ f hf ⟨a, q, ⟨a', q', hq', h'⟩, h⟩
    obtain ⟨g, hg, eg⟩ := lin_step f q a hf h
    have pg : Pol (J + 1) g := by
      refine ⟨blk a a' 0 1, blk 0 q' (ContinuousMap.const _ (-1)) 0, pol_blk J q' (-1) hq',
        fun z x => ?_⟩
      rw [eg, h']
      simp [blk, fromBlocks_smul, fromBlocks_add]
    obtain ⟨κ, i1, i2, g', hg', a1, b1, e1⟩ := ih (ι ⊕ ι) g hg.mem.2 pg
    let φ := (Equiv.sumAssoc ι ι κ).symm
    let Φ : C(Circle × X, Matrix ((ι ⊕ ι) ⊕ κ) ((ι ⊕ ι) ⊕ κ) ℂ) →
        C(Circle × X, Matrix (ι ⊕ (ι ⊕ κ)) (ι ⊕ (ι ⊕ κ)) ℂ) := fun f =>
      ⟨fun y => (f y).submatrix φ φ, f.continuous.matrix_submatrix _ _⟩
    refine ⟨ι ⊕ κ, inferInstance, inferInstance, Φ g', ?_,
      ⟨fun x => (a1 x).submatrix φ φ, a1.continuous.matrix_submatrix _ _⟩,
      ⟨fun x => (b1 x).submatrix φ φ, b1.continuous.matrix_submatrix _ _⟩, fun z x => ?_⟩
    · have k := mappath ((st_path (κ := κ) hg).trans hg') Φ (cont_op _ ?_) ?_
      · have e : Φ (st κ (st ι f)) = st (ι ⊕ κ) f := by
          ext y i j
          rcases i with i | i | i <;> rcases j with j | j | j <;>
            simp [Φ, st, φ, Matrix.one_apply]
        rwa [e] at k
      · have : Continuous fun p : C(Circle × X, Matrix ((ι ⊕ ι) ⊕ κ) ((ι ⊕ ι) ⊕ κ) ℂ) ×
          (Circle × X) => p.1 p.2 := by fun_prop
        exact this.matrix_submatrix _ _
      · intro f hf y
        change IsUnit ((f y).submatrix φ φ).det
        rw [det_submatrix_equiv_self]; exact hf y
    · change (g' (z, x)).submatrix φ φ = _
      rw [e1]; rfl

end loops
end Bott

namespace Bott
open Filter Topology Matrix Polynomial

section laurent
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

/-- `z ^ K * g` is a polynomial in `z` -/
def Lp (g : C(Circle × X, ℂ)) : Prop :=
  ∃ (K : ℕ) (p : Polynomial C(X, ℂ)), ∀ (z : Circle) x,
    (z : ℂ) ^ K * g (z, x) = (p.eval (ContinuousMap.const X (z : ℂ))) x

lemma Lp_const (a : C(X, ℂ)) (g : C(Circle × X, ℂ)) (h : ∀ z x, g (z, x) = a x) : Lp g :=
  ⟨0, C a, fun z x => by simp [h]⟩

lemma Lp_mul {g h : C(Circle × X, ℂ)} (hg : Lp g) (hh : Lp h) : Lp (g * h) := by
  obtain ⟨K, p, hp⟩ := hg
  obtain ⟨L, q, hq⟩ := hh
  refine ⟨K + L, p * q, fun z x => ?_⟩
  rw [eval_mul, ContinuousMap.mul_apply, ContinuousMap.mul_apply, ← hp, ← hq]; ring

lemma Lp_shift {g : C(Circle × X, ℂ)} (hg : Lp g) : ∃ K, ∀ N, K ≤ N →
    ∃ (p : Polynomial C(X, ℂ)), ∀ (z : Circle) x,
    (z : ℂ) ^ N * g (z, x) = (p.eval (ContinuousMap.const X (z : ℂ))) x := by
  obtain ⟨K, p, hp⟩ := hg
  refine ⟨K, fun N hN => ⟨Polynomial.X ^ (N - K) * p, fun z x => ?_⟩⟩
  rw [eval_mul, ContinuousMap.mul_apply, ← hp, eval_pow, eval_X, ContinuousMap.pow_apply,
    ContinuousMap.const_apply, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hN]

lemma Lp_add {g h : C(Circle × X, ℂ)} (hg : Lp g) (hh : Lp h) : Lp (g + h) := by
  obtain ⟨K, hK⟩ := Lp_shift hg
  obtain ⟨L, hL⟩ := Lp_shift hh
  obtain ⟨p, hp⟩ := hK (K + L) (by omega)
  obtain ⟨q, hq⟩ := hL (K + L) (by omega)
  refine ⟨K + L, p + q, fun z x => ?_⟩
  rw [eval_add, ContinuousMap.add_apply, ContinuousMap.add_apply, ← hp, ← hq]; ring

lemma Lp_dense (f : C(Circle × X, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ g, Lp g ∧ ∀ y, ‖g y - f y‖ < ε := by
  let zc : C(Circle × X, ℂ) := ⟨fun y => (y.1 : ℂ), by fun_prop⟩
  let S : Set C(Circle × X, ℂ) := {zc} ∪ Set.range fun a : C(X, ℂ) =>
    (⟨fun y => a y.2, by fun_prop⟩ : C(Circle × X, ℂ))
  have hA := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
    (𝕜 := ℂ) (StarAlgebra.adjoin ℂ S) (by
      rintro ⟨z, x⟩ ⟨z', x'⟩ hne
      by_cases hz : z = z'
      · have hx : x ≠ x' := fun h => hne (by rw [hz, h])
        obtain ⟨a, ha⟩ := exists_continuous_zero_one_of_isClosed (isClosed_singleton (x := x))
          (isClosed_singleton (x := x')) (by simpa using hx)
        let a' : C(X, ℂ) := ⟨fun x => ((a x : ℝ) : ℂ), by fun_prop⟩
        refine ⟨_, ⟨⟨fun y => a' y.2, by fun_prop⟩, StarAlgebra.subset_adjoin ℂ S
          (Or.inr ⟨a', rfl⟩), rfl⟩, ?_⟩
        have h1 := ha.1 (Set.mem_singleton x)
        have h2 := ha.2.1 (Set.mem_singleton x')
        simp only [ContinuousMap.coe_mk, a']
        rw [h1, h2]
        simp
      · refine ⟨_, ⟨zc, StarAlgebra.subset_adjoin ℂ S (Or.inl rfl), rfl⟩, ?_⟩
        intro h
        exact hz (Subtype.ext h))
  have hf : f ∈ (StarAlgebra.adjoin ℂ S).topologicalClosure := by rw [hA]; trivial
  have hf' : f ∈ closure (StarAlgebra.adjoin ℂ S : Set C(Circle × X, ℂ)) := hf
  obtain ⟨g, hg, hd⟩ := Metric.mem_closure_iff.1 hf' ε hε
  have key : Lp g ∧ Lp (star g) := by
    refine StarAlgebra.adjoin_induction (p := fun g _ => Lp g ∧ Lp (star g)) ?_ ?_ ?_ ?_ ?_ hg
    · rintro g (rfl | ⟨a, rfl⟩)
      · refine ⟨⟨0, Polynomial.X, fun z x => by simp [zc]⟩, ⟨1, 1, fun z x => ?_⟩⟩
        have h1 : (z : ℂ) * (starRingEnd ℂ) (z : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
        simpa [zc] using h1
      · exact ⟨Lp_const a _ fun z x => rfl, Lp_const (star a) _ fun z x => rfl⟩
    · intro r
      exact ⟨Lp_const (algebraMap ℂ _ r) _ fun z x => rfl,
        Lp_const (star (algebraMap ℂ _ r)) _ fun z x => rfl⟩
    · intro x y _ _ hx hy
      rw [star_add]
      exact ⟨Lp_add hx.1 hy.1, Lp_add hx.2 hy.2⟩
    · intro x y _ _ hx hy
      rw [star_mul]
      exact ⟨Lp_mul hx.1 hy.1, Lp_mul hy.2 hx.2⟩
    · intro x _ hx
      rw [star_star]
      exact ⟨hx.2, hx.1⟩
  refine ⟨g, key.1, fun y => ?_⟩
  rw [← dist_eq_norm, dist_comm]
  exact (ContinuousMap.dist_apply_le_dist y).trans_lt hd

/-- matrix version: after multiplication with a power of `z` -/
lemma laurent {ι : Type} [Fintype ι] (f : C(Circle × X, Matrix ι ι ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ (K J : ℕ) (a : ℕ → C(X, Matrix ι ι ℂ)), ∀ (z : Circle) x i j,
      ‖(z : ℂ) ^ K * f (z, x) i j - (∑ m ∈ Finset.range (J + 2), (z : ℂ) ^ m • a m x) i j‖ < ε := by
  have h1 : ∀ i j, ∃ K, ∀ N, K ≤ N → ∃ (p : Polynomial C(X, ℂ)), ∀ (z : Circle) x,
      ‖(z : ℂ) ^ N * f (z, x) i j - (p.eval (ContinuousMap.const X (z : ℂ))) x‖ < ε := by
    intro i j
    obtain ⟨g, hg, hd⟩ := Lp_dense ⟨fun y => f y i j, by fun_prop⟩ ε hε
    obtain ⟨K, hK⟩ := Lp_shift hg
    refine ⟨K, fun N hN => ?_⟩
    obtain ⟨p, hp⟩ := hK N hN
    refine ⟨p, fun z x => ?_⟩
    rw [← hp, ← mul_sub, norm_mul, norm_pow, Circle.norm_coe, one_pow, one_mul, norm_sub_rev]
    exact hd (z, x)
  choose K hK using h1
  let N := ∑ i, ∑ j, K i j
  have hN : ∀ i j, K i j ≤ N := fun i j =>
    (Finset.single_le_sum (f := fun j => K i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, K i j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  choose p hp using fun i j => hK i j N (hN i j)
  let J := ∑ i, ∑ j, (p i j).natDegree
  have hJ : ∀ i j, (p i j).natDegree ≤ J := fun i j =>
    (Finset.single_le_sum (f := fun j => (p i j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, (p i j).natDegree) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i))
  refine ⟨N, J, fun m => ⟨fun x i j => (p i j).coeff m x, ?_⟩, fun z x i j => ?_⟩
  · exact continuous_matrix fun i j => ((p i j).coeff m).continuous
  · have h2 := hp i j z x
    rw [eval_eq_sum_range' (n := J + 2) (by have := hJ i j; omega)] at h2
    convert h2 using 3
    rw [Matrix.sum_apply, ContinuousMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp [mul_comm]
    rfl

end laurent
end Bott

namespace Bott
open Filter Topology Matrix

section eig
variable {σ : Type} [Fintype σ] [DecidableEq σ]

noncomputable def lam (P : Matrix σ σ ℂ) (z : ℂ) : Matrix σ σ ℂ := (1 - P) + z • P

lemma lam_mul (P : Matrix σ σ ℂ) (hP : P * P = P) (z w : ℂ) :
    lam P z * lam P w = lam P (z * w) := by
  simp only [lam, add_mul, mul_add, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hP, one_mul,
    mul_one, smul_smul, smul_sub]
  module

lemma lam_one (P : Matrix σ σ ℂ) : lam P 1 = 1 := by simp [lam]

lemma lam_det (P : Matrix σ σ ℂ) (hP : P * P = P) (z : ℂ) (hz : z ≠ 0) : IsUnit (lam P z).det := by
  have h := congrArg det (lam_mul P hP z z⁻¹)
  rw [mul_inv_cancel₀ hz, lam_one, det_one, det_mul] at h
  exact IsUnit.of_mul_eq_one _ h

lemma eig_lim (b P : Matrix σ σ ℂ) (q : ℕ → Matrix σ σ ℂ)
    (hq : ∀ k, q k * ((1 - b) ^ 2 ^ k + b ^ 2 ^ k) = b ^ 2 ^ k)
    (hl : Tendsto q atTop (𝓝 P)) (μ : ℂ) (v : σ → ℂ) (hv : b *ᵥ v = μ • v) :
    (‖μ‖ < ‖1 - μ‖ → P *ᵥ v = 0) ∧ (‖1 - μ‖ < ‖μ‖ → P *ᵥ v = v) := by
  have pw : ∀ (c : Matrix σ σ ℂ) (ν : ℂ), c *ᵥ v = ν • v → ∀ n : ℕ, c ^ n *ᵥ v = ν ^ n • v := by
    intro c ν h n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have hv' : (1 - b) *ᵥ v = (1 - μ) • v := by rw [sub_mulVec, one_mulVec, hv, sub_smul, one_smul]
  have h1 : ∀ k, ((1 - μ) ^ 2 ^ k + μ ^ 2 ^ k) • (q k *ᵥ v) = μ ^ 2 ^ k • v := by
    intro k
    rw [← pw b μ hv, ← hq k, ← mulVec_mulVec, add_mulVec, pw _ _ hv', pw _ _ hv, ← add_smul,
      mulVec_smul]
  have hlv : Tendsto (fun k => q k *ᵥ v) atTop (𝓝 (P *ᵥ v)) := by
    have hc : Continuous fun M : Matrix σ σ ℂ => M *ᵥ v := by fun_prop
    exact (hc.tendsto P).comp hl
  have two : Tendsto (fun k : ℕ => 2 ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  constructor
  · intro hμ
    have h0 : (1 - μ) ≠ 0 := by
      intro h; rw [h, norm_zero] at hμ; exact absurd (norm_nonneg μ) (not_le.2 hμ)
    have hr : Tendsto (fun k : ℕ => (μ / (1 - μ)) ^ 2 ^ k) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 h0)).2 hμ)).comp two
    have h2 : ∀ k, q k *ᵥ v = (μ / (1 - μ)) ^ 2 ^ k • (v - q k *ᵥ v) := by
      intro k
      have h3 : (1 - μ) ^ 2 ^ k ≠ 0 := pow_ne_zero _ h0
      have h4 := h1 k
      rw [add_smul] at h4
      rw [div_pow, div_eq_inv_mul, ← smul_smul, smul_sub, ← h4, add_sub_cancel_right, smul_smul,
        inv_mul_cancel₀ h3, one_smul]
    have h5 := hr.smul (hlv.const_sub v)
    rw [zero_smul] at h5
    exact tendsto_nhds_unique hlv (h5.congr fun k => (h2 k).symm)
  · intro hμ
    have h0 : μ ≠ 0 := by
      intro h; rw [h, norm_zero] at hμ; exact absurd (norm_nonneg _) (not_le.2 hμ)
    have hr : Tendsto (fun k : ℕ => ((1 - μ) / μ) ^ 2 ^ k) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by
        rw [norm_div]; exact (div_lt_one (norm_pos_iff.2 h0)).2 hμ)).comp two
    have h2 : ∀ k, v - q k *ᵥ v = ((1 - μ) / μ) ^ 2 ^ k • (q k *ᵥ v) := by
      intro k
      have h3 : μ ^ 2 ^ k ≠ 0 := pow_ne_zero _ h0
      have h4 := h1 k
      rw [add_smul, ← eq_sub_iff_add_eq, ← smul_sub] at h4
      rw [div_pow, div_eq_inv_mul, ← smul_smul, h4, smul_smul, inv_mul_cancel₀ h3, one_smul]
    have h5 := hr.smul hlv
    rw [zero_smul] at h5
    have h6 := tendsto_nhds_unique (hlv.const_sub v) (h5.congr fun k => (h2 k).symm)
    exact (sub_eq_zero.1 h6).symm

/-- The straight line between a matrix without spectrum on `Re = 1/2` and its idempotent. -/
lemma line_unit (b P : Matrix σ σ ℂ) (q : ℕ → Matrix σ σ ℂ)
    (hq : ∀ k, q k * ((1 - b) ^ 2 ^ k + b ^ 2 ^ k) = b ^ 2 ^ k) (hqb : ∀ k, q k * b = b * q k)
    (hl : Tendsto q atTop (𝓝 P)) (hP : P * P = P)
    (hb : ∀ z : ℂ, ‖z‖ = 1 → IsUnit (lam b z).det) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : ℂ)
    (hz : ‖z‖ = 1) : IsUnit (lam (((1 - t : ℝ) : ℂ) • b + (t : ℂ) • P) z).det := by
  rcases eq_or_lt_of_le ht.1 with rfl | t0
  · simpa using hb z hz
  rcases eq_or_lt_of_le ht.2 with rfl | t1
  · have := lam_det P hP z (by rintro rfl; simp at hz)
    simpa using this
  have hPb : P * b = b * P := by
    have l1 := hl.mul_const b
    have l2 := hl.const_mul b
    rw [funext hqb] at l1
    exact tendsto_nhds_unique l1 l2
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  set β := ((1 - t : ℝ) : ℂ) • b + (t : ℂ) • P with hβ
  have hz1 : 1 - z ≠ 0 := by
    intro h
    have : z = 1 := (sub_eq_zero.1 h).symm
    rw [this, lam_one, one_mulVec] at hv
    exact v0 hv
  set l := (1 - z)⁻¹ with hl'
  have hbv : β *ᵥ v = l • v := by
    have h2 : (1 - z) • (β *ᵥ v) = v := by
      have h3 : lam β z *ᵥ v = v - (1 - z) • (β *ᵥ v) := by
        simp only [lam, add_mulVec, sub_mulVec, one_mulVec, smul_mulVec, sub_smul, one_smul]
        abel
      rw [h3] at hv
      exact (sub_eq_zero.1 hv).symm
    calc β *ᵥ v = l • ((1 - z) • (β *ᵥ v)) := by rw [smul_smul, inv_mul_cancel₀ hz1, one_smul]
      _ = _ := by rw [h2]
  have hre : l.re = 1 / 2 := by
    have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have h3 := Complex.normSq_eq_norm_sq z
      rw [hz, Complex.normSq_apply] at h3; nlinarith
    have h3 : (1 - z.re) ≠ 0 := by
      intro h
      apply hz1
      have h4 : z.im ^ 2 = 0 := by nlinarith
      apply Complex.ext
      · simpa using h
      · simpa using h4
    rw [hl', Complex.inv_re, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, zero_sub]
    have h5 : (1 - z.re) * (1 - z.re) + -z.im * -z.im = 2 * (1 - z.re) := by nlinarith
    rw [h5]; field_simp
  have nlt : ∀ μ : ℂ, (‖μ‖ < ‖1 - μ‖ ↔ μ.re < 1 / 2) ∧ (‖1 - μ‖ < ‖μ‖ ↔ 1 / 2 < μ.re) := by
    intro μ
    have e1 : ‖1 - μ‖ ^ 2 = ‖μ‖ ^ 2 + 1 - 2 * μ.re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        Complex.normSq_apply]
      simp; ring
    constructor
    · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), e1]
      constructor <;> intro h <;> linarith
    · rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), e1]
      constructor <;> intro h <;> linarith
  have t1c : ((1 - t : ℝ) : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]; linarith
  have hd : (0 : ℝ) < 1 - t := by linarith
  by_cases hPv : P *ᵥ v = 0
  · have h2 : b *ᵥ v = (((1 - t : ℝ) : ℂ)⁻¹ * l) • v := by
      have h3 := hbv
      rw [hβ, add_mulVec, smul_mulVec, smul_mulVec, hPv, smul_zero, add_zero] at h3
      rw [← smul_smul, ← h3, smul_smul, inv_mul_cancel₀ t1c, one_smul]
    have h4 := (eig_lim b P q hq hl _ v h2).2 ((nlt _).2.2 (by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, hre]
      rw [inv_mul_eq_div, lt_div_iff₀ hd]; linarith))
    rw [hPv] at h4
    exact v0 h4.symm
  · have hu : P *ᵥ (P *ᵥ v) = P *ᵥ v := by rw [mulVec_mulVec, hP]
    have h3 : β *ᵥ (P *ᵥ v) = l • (P *ᵥ v) := by
      have e : β * P = P * β := by
        rw [hβ, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, hPb, Matrix.smul_mul,
          Matrix.mul_smul]
      rw [mulVec_mulVec, e, ← mulVec_mulVec, hbv, mulVec_smul]
    have h2 : b *ᵥ (P *ᵥ v) = (((1 - t : ℝ) : ℂ)⁻¹ * (l - t)) • (P *ᵥ v) := by
      rw [hβ, add_mulVec, smul_mulVec, smul_mulVec, hu, ← eq_sub_iff_add_eq, ← sub_smul] at h3
      rw [← smul_smul, ← h3, smul_smul, inv_mul_cancel₀ t1c, one_smul]
    have h4 := (eig_lim b P q hq hl _ _ h2).1 ((nlt _).1.2 (by
      rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.sub_re, hre, Complex.ofReal_re]
      rw [inv_mul_eq_div, div_lt_iff₀ hd]; linarith))
    rw [hu] at h4
    exact hPv h4
end eig

section spec
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  {σ : Type} [Fintype σ] [DecidableEq σ]

lemma spec_aux {M : Type} [NormedRing M] [NormedAlgebra ℂ M] [CompleteSpace M] (b : C(X, M))
    (hb : ∀ x, ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b x) + z • b x)) :
    ∃ P : C(X, M), ∀ x, P x * P x = P x ∧ ∃ q : ℕ → M,
      (∀ k, q k * ((1 - b x) ^ 2 ^ k + b x ^ 2 ^ k) = b x ^ 2 ^ k) ∧ (∀ k, q k * b x = b x * q k) ∧
      Tendsto q atTop (𝓝 (P x)) := by
  have h : ∀ z : ℂ, ‖z‖ = 1 → IsUnit ((1 - b) + z • b) := fun z hz =>
    ContinuousMap.isUnit_iff_forall_isUnit _ |>.2 fun x => hb x z hz
  obtain ⟨P, hP, hl⟩ := spectral b h
  refine ⟨P, fun x => ⟨congrArg (fun f : C(X, M) => f x) hP, fun k => Q b k 1 x, fun k => ?_,
    fun k => ?_, ?_⟩⟩
  · have e : Q b k 1 * ((1 - b) ^ 2 ^ k + b ^ 2 ^ k) = b ^ 2 ^ k := by
      have u := unit_pow b h k 1 (by simp)
      unfold Q
      rw [one_smul] at u ⊢
      rw [mul_assoc, Ring.inverse_mul_cancel _ u, mul_one]
    exact congrArg (fun f : C(X, M) => f x) e
  · have e : Q b k 1 * b = b * Q b k 1 := by
      have u := unit_pow b h k 1 (by simp)
      have c1 : Commute b ((1 - b) ^ 2 ^ k + (1 : ℂ) • b ^ 2 ^ k) :=
        (((Commute.one_right b).sub_right (Commute.refl b)).pow_right _).add_right
          (((Commute.refl b).pow_right _).smul_right _)
      refine u.mul_right_cancel ?_
      unfold Q
      rw [mul_assoc, c1.eq, ← mul_assoc, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ u,
        mul_one, mul_assoc b, mul_assoc _ (Ring.inverse _), Ring.inverse_mul_cancel _ u, mul_one,
        smul_mul_assoc, mul_smul_comm, (Commute.pow_self b _).eq]
    exact congrArg (fun f : C(X, M) => f x) e
  · have hc : Continuous fun f : C(X, M) => f x := continuous_eval_const x
    exact (hc.tendsto P).comp hl

open scoped Matrix.Norms.Operator in
/-- spectral idempotent of a family -/
lemma spec_family (b : C(X, Matrix σ σ ℂ)) (hb : ∀ x, ∀ z : ℂ, ‖z‖ = 1 → IsUnit (lam (b x) z).det) :
    ∃ P : C(X, Matrix σ σ ℂ), (∀ x, P x * P x = P x) ∧ ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
      ‖z‖ = 1 → IsUnit (lam (((1 - t : ℝ) : ℂ) • b x + (t : ℂ) • P x) z).det := by
  have : CompleteSpace (Matrix σ σ ℂ) := FiniteDimensional.complete ℂ _
  obtain ⟨P, hP⟩ := spec_aux (X := X) (M := Matrix σ σ ℂ) (@ContinuousMap.mk X (Matrix σ σ ℂ) _ _
    (fun x => b x) (by exact b.continuous)) (fun x z hz => (isUnit_iff_isUnit_det _).2 (hb x z hz))
  refine ⟨⟨fun x => P x, by exact P.continuous⟩, fun x => (hP x).1, fun x t ht z hz => ?_⟩
  obtain ⟨q, h1, h2, h3⟩ := (hP x).2
  exact line_unit (b x) (P x) q h1 h2 (by exact h3) (hP x).1 (hb x) t ht z hz

end spec
end Bott

namespace Bott
open Filter Topology Matrix

section A
variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]

/-- invertible loops of functions that are 1 on `E` -/
def InvE {D : Type} [TopologicalSpace D] (E : Set D) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Set C(Circle × D, Matrix ι ι ℂ) := {f | (∀ y, IsUnit (f y).det) ∧ ∀ z, ∀ x ∈ E, f (z, x) = 1}

lemma cinv {Y : Type} [TopologicalSpace Y] {A : Y → Matrix ι ι ℂ} (hA : Continuous A)
    (h : ∀ y, IsUnit (A y).det) : Continuous fun y => (A y)⁻¹ := by
  have e : (fun y => (A y)⁻¹) = fun y => ((A y).det)⁻¹ • (A y).adjugate := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [e]
  exact (hA.matrix_det.inv₀ fun x => (h x).ne_zero).smul hA.matrix_adjugate

lemma jcont {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] {f g : C(Y, Matrix ι ι ℂ)}
    (p : Path f g) : Continuous fun q : unitInterval × Y => p q.1 q.2 := by
  have : Continuous fun q : C(Y, Matrix ι ι ℂ) × Y => q.1 q.2 := by fun_prop
  exact this.comp ((p.continuous.comp continuous_fst).prodMk continuous_snd)

/-- normalisation along a retraction -/
lemma normpath {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] {f g : C(Y, Matrix ι ι ℂ)}
    (h : JoinedIn (Inv Y ι) f g) (ρ : C(Y, Y)) (f' g' : C(Y, Matrix ι ι ℂ))
    (hf : ∀ y, f' y = (f (ρ y))⁻¹ * f y) (hg : ∀ y, g' y = (g (ρ y))⁻¹ * g y) :
    JoinedIn {k | k ∈ Inv Y ι ∧ ∀ y, ρ y = y → k y = 1} f' g' := by
  obtain ⟨p, hp⟩ := h
  have hc := jcont p
  let F : C(unitInterval × Y, Matrix ι ι ℂ) := ⟨fun q => (p q.1 (ρ q.2))⁻¹ * p q.1 q.2,
    (cinv (hc.comp (f := fun q : unitInterval × Y => (q.1, ρ q.2)) (by fun_prop))
      fun q => hp q.1 _).matrix_mul hc⟩
  refine ⟨⟨F.curry, ?_, ?_⟩, fun t => ⟨fun y => ?_, fun y hy => ?_⟩⟩
  · ext y : 1
    change (p 0 (ρ y))⁻¹ * p 0 y = f' y
    rw [p.source, hf]
  · ext y : 1
    change (p 1 (ρ y))⁻¹ * p 1 y = g' y
    rw [p.target, hg]
  · change IsUnit ((p t (ρ y))⁻¹ * p t y).det
    rw [det_mul]
    exact (isUnit_nonsing_inv_det _ (hp t _)).mul (hp t y)
  · change (p t (ρ y))⁻¹ * p t y = 1
    rw [hy]
    exact nonsing_inv_mul _ (hp t y)

open scoped Matrix.Norms.Elementwise in
lemma small_aux {Y : Type} [TopologicalSpace Y] [CompactSpace Y] {M : Type}
    [NormedAddCommGroup M] [NormedSpace ℝ M] (U : Set M) (hU : IsOpen U) (f : C(Y, M))
    (hf : ∀ y, f y ∈ U) : ∃ ε > 0, ∀ g : C(Y, M), (∀ y, ‖f y - g y‖ < ε) →
      JoinedIn {k : C(Y, M) | ∀ y, k y ∈ U} f g := by
  have ho : IsOpen {k : C(Y, M) | ∀ y, k y ∈ U} := by
    have := ContinuousMap.isOpen_setOfPred_mapsTo (X := Y) (Y := M) isCompact_univ hU
    simpa [Set.MapsTo] using this
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 ho f hf
  refine ⟨ε, hε, fun g hg => ?_⟩
  have hg' : g ∈ Metric.ball f ε := by
    rw [Metric.mem_ball, dist_comm, ContinuousMap.dist_lt_iff hε]
    intro y; rw [dist_eq_norm]; exact hg y
  exact (((convex_ball f ε).isPathConnected ⟨f, Metric.mem_ball_self hε⟩).joinedIn f
    (Metric.mem_ball_self hε) g hg').mono hb

open scoped Matrix.Norms.Elementwise in
lemma small {Y : Type} [TopologicalSpace Y] [CompactSpace Y] (f : C(Y, Matrix ι ι ℂ))
    (hf : f ∈ Inv Y ι) : ∃ ε > 0, ∀ g : C(Y, Matrix ι ι ℂ),
      (∀ y i j, ‖f y i j - g y i j‖ < ε) → JoinedIn (Inv Y ι) f g := by
  have hU : IsOpen {A : Matrix ι ι ℂ | IsUnit A.det} := by
    have hd : Continuous fun A : Matrix ι ι ℂ => A.det := continuous_id.matrix_det
    simp only [isUnit_iff_ne_zero]
    exact isOpen_ne.preimage hd
  obtain ⟨ε, hε, h⟩ := small_aux (Y := Y) (M := Matrix ι ι ℂ) {A | IsUnit A.det} (by exact hU)
    (by exact f) (by exact hf)
  refine ⟨ε, hε, fun g hg => ?_⟩
  exact h (by exact g) fun y => (Matrix.norm_lt_iff hε).2 fun i j => hg y i j

/-- multiplication by an invertible function -/
lemma mulpath {Y : Type} [TopologicalSpace Y] [LocallyCompactSpace Y] {f g : C(Y, Matrix ι ι ℂ)}
    (h : JoinedIn (Inv Y ι) f g) (c : C(Y, ℂ)) (hc : ∀ y, c y ≠ 0) (f' g' : C(Y, Matrix ι ι ℂ))
    (hf : ∀ y, f' y = c y • f y) (hg : ∀ y, g' y = c y • g y) :
    JoinedIn (Inv Y ι) f' g' := by
  let Φ : C(Y, Matrix ι ι ℂ) → C(Y, Matrix ι ι ℂ) := fun f => ⟨fun y => c y • f y, by fun_prop⟩
  have k := mappath h Φ (cont_op _ (by
    have : Continuous fun p : C(Y, Matrix ι ι ℂ) × Y => p.1 p.2 := by fun_prop
    exact (c.continuous.comp continuous_snd).smul this)) (fun f hf y => by
      change IsUnit (c y • f y).det
      rw [det_smul]
      exact ((isUnit_iff_ne_zero.2 (hc y)).pow _).mul (hf y))
  have e1 : Φ f = f' := by ext y : 1; exact (hf y).symm
  have e2 : Φ g = g' := by ext y : 1; exact (hg y).symm
  rwa [e1, e2] at k

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

lemma pol_sum (J : ℕ) : ∀ (a : ℕ → C(X, Matrix ι ι ℂ)) (f : C(Circle × X, Matrix ι ι ℂ)),
    (∀ (z : Circle) x, f (z, x) = ∑ m ∈ Finset.range (J + 1), (z : ℂ) ^ m • a m x) → Pol J f := by
  induction J with
  | zero => exact fun a f h => ⟨a 0, fun z x => by simp [h]⟩
  | succ J ih =>
    intro a f h
    refine ⟨a 0, ⟨fun y => ∑ m ∈ Finset.range (J + 1), (y.1 : ℂ) ^ m • a (m + 1) y.2, by fun_prop⟩,
      ih (fun m => a (m + 1)) _ fun z x => rfl, fun z x => ?_⟩
    change _ = a 0 x + (z : ℂ) • ∑ m ∈ Finset.range (J + 1), (z : ℂ) ^ m • a (m + 1) x
    rw [h, Finset.sum_range_succ', Finset.smul_sum, add_comm]
    simp [pow_succ', smul_smul]

noncomputable def nl (P₀ P : Matrix σ σ ℂ) (z : Circle) : Matrix σ σ ℂ :=
  lam P₀ ((z⁻¹ : Circle) : ℂ) * lam P (z : ℂ)

lemma lam_cont {Y : Type} [TopologicalSpace Y] {P : Y → Matrix σ σ ℂ} {z : Y → ℂ}
    (hP : Continuous P) (hz : Continuous z) : Continuous fun y => lam (P y) (z y) :=
  (continuous_const.sub hP).add (hz.smul hP)

lemma nl_cont {Y : Type} [TopologicalSpace Y] {P R : Y → Matrix σ σ ℂ} {z : Y → Circle}
    (hP : Continuous P) (hR : Continuous R) (hz : Continuous z) :
    Continuous fun y => nl (P y) (R y) (z y) :=
  (lam_cont hP (by fun_prop)).matrix_mul
    (lam_cont hR (by fun_prop))

lemma lam_inv (P : Matrix σ σ ℂ) (hP : P * P = P) (z : Circle) :
    (lam P (z : ℂ))⁻¹ = lam P ((z⁻¹ : Circle) : ℂ) := by
  refine inv_eq_left_inv ?_
  rw [lam_mul P hP, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, lam_one]

end A
end Bott

namespace Bott
open Filter Topology Matrix

section A
variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
noncomputable def lamC (B : C(X, Matrix σ σ ℂ)) : C(Circle × X, Matrix σ σ ℂ) :=
  ⟨fun y => lam (B y.2) (y.1 : ℂ), lam_cont (by fun_prop) (by fun_prop)⟩

lemma linepath (B P : C(X, Matrix σ σ ℂ)) (hline : ∀ x, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℂ,
      ‖z‖ = 1 → IsUnit (lam (((1 - t : ℝ) : ℂ) • B x + (t : ℂ) • P x) z).det) :
    JoinedIn (Inv (Circle × X) σ) (lamC B) (lamC P) := by
  let H : ℝ × (Circle × X) → Matrix σ σ ℂ := fun q =>
    lam (((1 - q.1 : ℝ) : ℂ) • B q.2.2 + (q.1 : ℂ) • P q.2.2) (q.2.1 : ℂ)
  have hH : Continuous H := lam_cont (by fun_prop) (by fun_prop)
  refine mkpath H hH (fun t ht y => ?_) _ _ (fun y => ?_) fun y => ?_
  · exact hline y.2 t ht y.1 (Circle.norm_coe _)
  · change lam _ _ = lam _ _
    congr 1
    simp
  · change lam _ _ = lam _ _
    congr 1
    simp

set_option maxHeartbeats 1000000 in
/-- Every normalised loop of functions on `X` is stably the loop of a family of idempotents. -/
theorem thmA (x₀ : X) (f : C(Circle × X, Matrix ι ι ℂ)) (hf : f ∈ Inv _ ι)
    (h1 : ∀ x, f (1, x) = 1) (h0 : ∀ z, f (z, x₀) = 1) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (P : C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ))
      (g : C(Circle × X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)), (∀ x, P x * P x = P x) ∧
      (∀ z x, g (z, x) = nl (P x₀) (P x) z) ∧ JoinedIn (InvE {x₀} (ι ⊕ κ)) (st κ f) g := by
  obtain ⟨ε, hε, hs⟩ := small f hf
  obtain ⟨K, J, a, ha⟩ := laurent f ε hε
  let S : C(Circle × X, Matrix ι ι ℂ) :=
    ⟨fun y => ∑ m ∈ Finset.range (J + 2), (y.1 : ℂ) ^ m • a m y.2, by fun_prop⟩
  let zK : C(Circle × X, ℂ) := ⟨fun y => (y.1 : ℂ) ^ K, by fun_prop⟩
  let zK' : C(Circle × X, ℂ) := ⟨fun y => ((y.1⁻¹ : Circle) : ℂ) ^ K, by fun_prop⟩
  have zz : ∀ y, zK y * zK' y = 1 := fun y => by
    change (y.1 : ℂ) ^ K * ((y.1⁻¹ : Circle) : ℂ) ^ K = 1
    rw [← mul_pow, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_pow]
  have z0 : ∀ y, zK y ≠ 0 := fun y h => by have := zz y; rw [h, zero_mul] at this; simp at this
  let G : C(Circle × X, Matrix ι ι ℂ) := ⟨fun y => zK' y • S y, by fun_prop⟩
  have j1 : JoinedIn (Inv _ ι) f G := by
    refine hs G fun y i j => ?_
    have h2 := ha y.1 y.2 i j
    have nz : ‖zK' y‖ = 1 := by
      change ‖((y.1⁻¹ : Circle) : ℂ) ^ K‖ = 1
      rw [norm_pow, Circle.norm_coe, one_pow]
    have e : f y i j - G y i j = zK' y * (zK y * f y i j - S y i j) := by
      rw [mul_sub, ← mul_assoc, mul_comm (zK' y), zz, one_mul]; rfl
    rw [e, norm_mul, nz, one_mul]
    exact h2
  let F : C(Circle × X, Matrix ι ι ℂ) := ⟨fun y => zK y • f y, by fun_prop⟩
  have j2 : JoinedIn (Inv _ ι) F S := mulpath j1 zK z0 F S (fun y => rfl) fun y => by
    change S y = zK y • (zK' y • S y)
    rw [smul_smul, zz, one_smul]
  obtain ⟨κ, i1, i2, g, hg, a0, b0, hab⟩ := linearize J ι S j2.mem.2
    (pol_sum (J + 1) a S fun z x => rfl)
  have j3 := (st_path (κ := κ) j2).trans hg
  have hg1 := hg.mem.2
  have hu : ∀ x, IsUnit (a0 x + b0 x).det := fun x => by
    have := hg1 (1, x)
    rwa [hab, Circle.coe_one, one_smul] at this
  let B : C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) := ⟨fun x => (a0 x + b0 x)⁻¹ * b0 x,
    (cinv (by fun_prop) hu).matrix_mul b0.continuous⟩
  have eB : ∀ z x, (a0 x + b0 x)⁻¹ * g (z, x) = lam (B x) (z : ℂ) := by
    intro z x
    have e : g (z, x) = (a0 x + b0 x) + ((z : ℂ) - 1) • b0 x := by rw [hab]; module
    rw [e, mul_add, nonsing_inv_mul _ (hu x), Matrix.mul_smul]
    change _ = (1 - B x) + (z : ℂ) • B x
    change 1 + ((z : ℂ) - 1) • B x = _
    module
  let g1 := lamC B
  have j4 := normpath j3 ⟨fun y => (1, y.2), by fun_prop⟩ (st κ F) g1 (fun y => by
      change _ = (fromBlocks (((1 : Circle) : ℂ) ^ K • f (1, y.2)) 0 0 1)⁻¹ * st κ F y
      rw [h1, Circle.coe_one, one_pow, one_smul, fromBlocks_one, inv_one, one_mul]) (fun y => by
      change lam (B y.2) (y.1 : ℂ) = (g (1, y.2))⁻¹ * g (y.1, y.2)
      rw [← eB, hab 1, Circle.coe_one, one_smul])
  have j4' : JoinedIn (Inv _ (ι ⊕ κ)) (st κ F) g1 := j4.mono fun k hk => hk.1
  obtain ⟨P, hP, hline⟩ := spec_family B fun x z hz => by
    have h3 := j4'.mem.2 (⟨z, by simpa [Submonoid.unitSphere] using hz⟩, x)
    exact h3
  let g2 := lamC P
  have j5 : JoinedIn (Inv _ (ι ⊕ κ)) g1 g2 := linepath B P hline
  let g3 : C(Circle × X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :=
    ⟨fun y => nl (P x₀) (P y.2) y.1, nl_cont continuous_const (by fun_prop) (by fun_prop)⟩
  have j6 := normpath (j4'.trans j5) ⟨fun y => (y.1, x₀), by fun_prop⟩ (st κ f) g3 (fun y => by
      change fromBlocks (f y) 0 0 1 = (fromBlocks ((y.1 : ℂ) ^ K • f (y.1, x₀)) 0 0 1)⁻¹ *
        fromBlocks (zK y • f y) 0 0 1
      have e : (fromBlocks ((y.1 : ℂ) ^ K • f (y.1, x₀)) 0 0 1 :
          Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)⁻¹ = fromBlocks (zK' y • 1) 0 0 1 := by
        refine inv_eq_left_inv ?_
        rw [h0, fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, smul_smul]
        rw [mul_comm, show (y.1 : ℂ) ^ K * zK' y = 1 from zz y, one_smul, fromBlocks_one]
      rw [e, fromBlocks_multiply]
      simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one,
          Matrix.smul_mul, Matrix.one_mul, smul_smul]
      rw [mul_comm, zz, one_smul]) (fun y => by
      change nl (P x₀) (P y.2) y.1 = (lam (P x₀) (y.1 : ℂ))⁻¹ * lam (P y.2) (y.1 : ℂ)
      rw [lam_inv _ (hP x₀)]; rfl)
  refine ⟨κ, i1, i2, P, g3, hP, fun z x => rfl, j6.mono fun k hk => ⟨hk.1, fun z x hx => ?_⟩⟩
  obtain rfl : x = x₀ := hx
  exact hk.2 (z, x) rfl

end A
end Bott

namespace Bott
open Filter Topology Matrix

section rot
variable {σ π : Type} [Fintype σ] [DecidableEq σ] [Fintype π] [DecidableEq π]
  {D : Type} [TopologicalSpace D]

set_option maxHeartbeats 1000000 in
/-- The loop of a family of idempotents with a trivial image is trivial. -/
theorem rot (E : Set D) (x₀ : D) (P : C(D, Matrix σ σ ℂ)) (Y : C(D, Matrix σ π ℂ))
    (Z : C(D, Matrix π σ ℂ)) (hYZ : ∀ x, Y x * Z x = P x) (hZY : ∀ x, Z x * Y x = 1)
    (hY : ∀ x ∈ E, Y x = Y x₀) (hZ : ∀ x ∈ E, Z x = Z x₀)
    (g : C(Circle × D, Matrix σ σ ℂ)) (hg : ∀ z x, g (z, x) = nl (P x₀) (P x) z) :
    JoinedIn (InvE E (σ ⊕ π)) (st π g) 1 := by
  let c : ℝ → ℂ := fun t => (Real.cos (Real.pi / 2 * t) : ℂ)
  let s : ℝ → ℂ := fun t => (Real.sin (Real.pi / 2 * t) : ℂ)
  have hcs : ∀ t, c t * c t + s t * s t = 1 := fun t => by
    have := Real.sin_sq_add_cos_sq (Real.pi / 2 * t)
    simp only [c, s]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      show Real.cos (Real.pi / 2 * t) * Real.cos (Real.pi / 2 * t) +
        Real.sin (Real.pi / 2 * t) * Real.sin (Real.pi / 2 * t) = 1 by nlinarith]
    simp
  let R : ℝ → D → Matrix (σ ⊕ π) (σ ⊕ π) ℂ := fun t x =>
    fromBlocks ((c t * c t) • (Y x * Z x)) ((c t * s t) • Y x) ((c t * s t) • Z x)
      ((s t * s t) • 1)
  have hR : ∀ t x, R t x * R t x = R t x := by
    intro t x
    have a1 : Y x * Z x * (Y x * Z x) = Y x * Z x := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (Z x), hZY, Matrix.one_mul]
    have a2 : Y x * Z x * Y x = Y x := by rw [Matrix.mul_assoc, hZY, Matrix.mul_one]
    have a3 : Z x * (Y x * Z x) = Z x := by rw [← Matrix.mul_assoc, hZY, Matrix.one_mul]
    simp only [R, fromBlocks_multiply, Matrix.smul_mul, Matrix.mul_smul, smul_smul, a1, a2, a3, hZY,
      Matrix.mul_one, Matrix.one_mul, ← add_smul]
    have h := hcs t
    congr 2
    · linear_combination (c t * c t) * h
    · linear_combination (c t * s t) * h
    · linear_combination (c t * s t) * h
    · linear_combination (s t * s t) * h
  have cR : Continuous fun q : ℝ × D => R q.1 q.2 := by
    have hc : Continuous fun q : ℝ × D => c q.1 := by fun_prop
    have hs : Continuous fun q : ℝ × D => s q.1 := by fun_prop
    refine Continuous.matrix_fromBlocks ?_ ?_ ?_ ?_
    · exact (hc.mul hc).smul ((Y.continuous.comp continuous_snd).matrix_mul
        (Z.continuous.comp continuous_snd))
    · exact (hc.mul hs).smul (Y.continuous.comp continuous_snd)
    · exact (hc.mul hs).smul (Z.continuous.comp continuous_snd)
    · exact (hs.mul hs).smul continuous_const
  have ne : ∀ z : Circle, (z : ℂ) ≠ 0 := fun z => Circle.coe_ne_zero z
  let F : C(unitInterval × (Circle × D), Matrix (σ ⊕ π) (σ ⊕ π) ℂ) :=
    ⟨fun q => nl (R q.1 x₀) (R q.1 q.2.2) q.2.1, by
      have c1 : Continuous fun q : unitInterval × (Circle × D) => R q.1 x₀ :=
        cR.comp (f := fun q : unitInterval × (Circle × D) => ((q.1 : ℝ), x₀)) (by fun_prop)
      have c2 : Continuous fun q : unitInterval × (Circle × D) => R q.1 q.2.2 :=
        cR.comp (f := fun q : unitInterval × (Circle × D) => ((q.1 : ℝ), q.2.2)) (by fun_prop)
      exact nl_cont c1 c2 (by fun_prop)⟩
  refine ⟨⟨F.curry, ?_, ?_⟩, fun t => ⟨fun y => ?_, fun z x hx => ?_⟩⟩
  · ext y : 1
    obtain ⟨z, x⟩ := y
    change nl (R ((0 : unitInterval) : ℝ) x₀) (R ((0 : unitInterval) : ℝ) x) z =
      fromBlocks (g (z, x)) 0 0 1
    have e : ∀ x, R ((0 : unitInterval) : ℝ) x = fromBlocks (P x) 0 0 0 := fun x => by
      simp [R, c, s, hYZ]
    have e2 : ∀ (P : Matrix σ σ ℂ) (z : ℂ), lam (fromBlocks P 0 0 (0 : Matrix π π ℂ)) z =
        fromBlocks (lam P z) 0 0 1 := fun P z => by
      unfold lam
      rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
        fromBlocks_add]
      simp [sub_eq_add_neg]
    rw [hg, e, e]
    unfold nl
    rw [e2, e2, fromBlocks_multiply]
    simp
  · ext y : 1
    obtain ⟨z, x⟩ := y
    change nl (R ((1 : unitInterval) : ℝ) x₀) (R ((1 : unitInterval) : ℝ) x) z = 1
    have e : ∀ x, R ((1 : unitInterval) : ℝ) x = R ((1 : unitInterval) : ℝ) x₀ := fun x => by
      simp [R, c, s]
    rw [e x]
    unfold nl
    rw [lam_mul _ (hR _ _), ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, lam_one]
  · change IsUnit (nl (R t x₀) (R t y.2) y.1).det
    unfold nl
    rw [det_mul]
    exact (lam_det _ (hR _ _) _ (ne _)).mul (lam_det _ (hR _ _) _ (ne _))
  · change nl (R t x₀) (R t x) z = 1
    have e : R t x = R t x₀ := by simp only [R]; rw [hY x hx, hZ x hx]
    rw [e]
    unfold nl
    rw [lam_mul _ (hR _ _), ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, lam_one]

end rot
end Bott

namespace Bott
open Filter Topology Matrix

abbrev Sp (n : ℕ) := {a : Fin n → ℝ // a ⬝ᵥ a = 1}
abbrev Ba (n : ℕ) := {x : Fin n → ℝ // x ⬝ᵥ x ≤ 1}

lemma dp_cont (n : ℕ) : Continuous fun x : Fin n → ℝ => x ⬝ᵥ x := by
  simp only [dotProduct]
  exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul (continuous_apply i)

lemma dp_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma cpt_ball (n : ℕ) : IsCompact {x : Fin n → ℝ | x ⬝ᵥ x ≤ 1} := by
  refine (isCompact_univ_pi fun _ : Fin n =>
    isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
    (isClosed_le (dp_cont n) continuous_const) ?_
  intro a ha i _
  have h1 : a i * a i ≤ 1 := by
    refine le_trans ?_ ha
    exact Finset.single_le_sum (f := fun j => a j * a j) (fun j _ => mul_self_nonneg _)
      (Finset.mem_univ i)
  exact abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) zero_le_one)

instance (n : ℕ) : CompactSpace (Ba n) := isCompact_iff_compactSpace.1 (cpt_ball n)
instance (n : ℕ) : CompactSpace (Sp n) := by
  refine isCompact_iff_compactSpace.1 ((cpt_ball n).of_isClosed_subset
    (isClosed_eq (dp_cont n) continuous_const) fun x hx => ?_)
  exact le_of_eq hx

/-- height over a point of the ball -/
noncomputable def ht {n : ℕ} (x : Ba n) : ℝ := √(1 - x.val ⬝ᵥ x.val)

lemma ht_cont (n : ℕ) : Continuous (ht (n := n)) :=
  (continuous_const.sub ((dp_cont n).comp continuous_subtype_val)).sqrt

lemma ht_sq {n : ℕ} (x : Ba n) : ht x * ht x = 1 - x.val ⬝ᵥ x.val :=
  Real.mul_self_sqrt (by linarith [x.2])

lemma ht_zero {n : ℕ} (x : Ba n) (h : ht x = 0) : x.val ⬝ᵥ x.val = 1 := by
  have := ht_sq x; rw [h] at this; linarith

lemma ht_one {n : ℕ} (x : Ba n) (h : x.val ⬝ᵥ x.val = 1) : ht x = 0 := by simp [ht, h]

noncomputable def ph {e : ℕ} (y : Circle × Ba e) : Sp (e + 2) :=
  ⟨vecCons (ht y.2 * (y.1 : ℂ).re) (vecCons (ht y.2 * (y.1 : ℂ).im) y.2.val), by
    have h1 : (y.1 : ℂ).re * (y.1 : ℂ).re + (y.1 : ℂ).im * (y.1 : ℂ).im = 1 := by
      have := Complex.normSq_eq_norm_sq (y.1 : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this; linarith
    rw [cons_dotProduct_cons, cons_dotProduct_cons]
    linear_combination (ht y.2 * ht y.2) * h1 + ht_sq y.2⟩

lemma ph_cont (e : ℕ) : Continuous (ph (e := e)) := by
  refine Continuous.subtype_mk ?_ _
  have h := (ht_cont e).comp (continuous_snd (X := Circle) (Y := Ba e))
  have h1 : Continuous fun y : Circle × Ba e => (y.1 : ℂ) := by fun_prop
  refine Continuous.matrixVecCons (h.mul (Complex.continuous_re.comp h1))
    (Continuous.matrixVecCons (h.mul (Complex.continuous_im.comp h1))
      (continuous_subtype_val.comp continuous_snd))

def tl {e : ℕ} (a : Sp (e + 2)) : Ba e := ⟨fun i => a.val i.succ.succ, by
  have h := a.2
  simp only [dotProduct, Fin.sum_univ_succ] at h ⊢
  nlinarith [mul_self_nonneg (a.val 0), mul_self_nonneg (a.val (Fin.succ 0))]⟩

lemma tl_cont (e : ℕ) : Continuous (tl (e := e)) :=
  Continuous.subtype_mk (f := fun a : Sp (e + 2) => fun i : Fin e => a.val i.succ.succ)
    (continuous_pi fun i => (continuous_apply (A := fun _ => ℝ) i.succ.succ).comp
      continuous_subtype_val) _

lemma tl_ph {e : ℕ} (y : Circle × Ba e) : tl (ph y) = y.2 := by
  apply Subtype.ext; funext i; simp [tl, ph]

noncomputable def zc {e : ℕ} : (Fin (e + 2) → ℝ) →ₗ[ℝ] ℂ where
  toFun a := (a 0 : ℂ) + (a 1 : ℂ) * Complex.I
  map_add' a b := by simp; ring
  map_smul' t a := by simp; ring

lemma zc_ph {e : ℕ} (y : Circle × Ba e) : zc (ph y).val = (ht y.2 : ℂ) * (y.1 : ℂ) := by
  have h : zc (ph y).val = ((ht y.2 * (y.1 : ℂ).re : ℝ) : ℂ) +
    ((ht y.2 * (y.1 : ℂ).im : ℝ) : ℂ) * Complex.I := rfl
  rw [h]
  conv_rhs => rw [← Complex.re_add_im (y.1 : ℂ)]
  push_cast; ring

lemma zc_tl {e : ℕ} (a : Sp (e + 2)) : Complex.normSq (zc a.val) = 1 - (tl a).val ⬝ᵥ (tl a).val := by
  have h := a.2
  have h1 : (tl a).val ⬝ᵥ (tl a).val = ∑ i : Fin e, a.val i.succ.succ * a.val i.succ.succ := rfl
  have h2 : zc a.val = (a.val 0 : ℂ) + (a.val 1 : ℂ) * Complex.I := rfl
  rw [h1, h2, Complex.normSq_apply]
  simp only [dotProduct, Fin.sum_univ_succ] at h
  simp
  change _ = _
  have h3 : (Fin.succ 0 : Fin (e + 2)) = 1 := rfl
  rw [h3] at h
  linarith

lemma sp_ext {e : ℕ} (a b : Sp (e + 2)) (h1 : zc a.val = zc b.val) (h2 : tl a = tl b) : a = b := by
  have k1 : a.val 0 = b.val 0 := by
    have := congrArg Complex.re h1
    simpa [zc] using this
  have k2 : a.val 1 = b.val 1 := by
    have := congrArg Complex.im h1
    simpa [zc] using this
  apply Subtype.ext
  funext i
  refine Fin.cases k1 (fun i => ?_) i
  refine Fin.cases k2 (fun i => ?_) i
  exact congrFun (congrArg Subtype.val h2) i

lemma ph_surj (e : ℕ) : Function.Surjective (ph (e := e)) := by
  intro a
  have hn : ‖zc a.val‖ = ht (tl a) := by
    rw [ht, ← zc_tl, Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  by_cases h : zc a.val = 0
  · refine ⟨(1, tl a), sp_ext _ _ ?_ (tl_ph _)⟩
    rw [zc_ph, h, ← hn, h]; simp
  · have h0 : ‖zc a.val‖ ≠ 0 := norm_ne_zero_iff.2 h
    refine ⟨(⟨zc a.val / ‖zc a.val‖, by
      change _ ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, norm_norm, div_self h0]⟩, tl a), sp_ext _ _ ?_ (tl_ph _)⟩
    rw [zc_ph, ← hn]
    change (‖zc a.val‖ : ℂ) * (zc a.val / ‖zc a.val‖) = _
    rw [mul_div_cancel₀]
    exact_mod_cast h0

lemma ph_fib {e : ℕ} (z z' : Circle) (x x' : Ba e) (h : ph (z, x) = ph (z', x')) :
    x = x' ∧ (z = z' ∨ x.val ⬝ᵥ x.val = 1) := by
  have h1 : x = x' := by have := congrArg tl h; rwa [tl_ph, tl_ph] at this
  subst h1
  refine ⟨rfl, ?_⟩
  by_cases h0 : ht x = 0
  · exact Or.inr (ht_zero x h0)
  · left
    have h2 := congrArg (fun a : Sp (e + 2) => zc a.val) h
    simp only [zc_ph] at h2
    exact Circle.ext (mul_left_cancel₀ (by exact_mod_cast h0) h2)

lemma ph_edge {e : ℕ} (z : Circle) (x : Ba e) (h : x.val ⬝ᵥ x.val = 1) : ph (z, x) = ph (1, x) := by
  refine sp_ext _ _ ?_ (by rw [tl_ph, tl_ph])
  rw [zc_ph, zc_ph, ht_one x h]; simp

section desc
variable {σ : Type} [Fintype σ] [DecidableEq σ]

def Ed (e : ℕ) : Set (Ba e) := {x | x.val ⬝ᵥ x.val = 1}

lemma quot_of {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y'] [CompactSpace Y] [T2Space Y']
    (p : Y → Y') (hp : Continuous p) (hs : Function.Surjective p) : IsQuotientMap p :=
  hp.isClosedMap.isQuotientMap hp hs

/-- descend a homotopy to the sphere -/
lemma descend {e : ℕ} {f g : C(Circle × Ba e, Matrix σ σ ℂ)} (h : JoinedIn (InvE (Ed e) σ) f g)
    (f' g' : C(Sp (e + 2), Matrix σ σ ℂ)) (hf : ∀ y, f' (ph y) = f y) (hg : ∀ y, g' (ph y) = g y) :
    JoinedIn (Inv (Sp (e + 2)) σ) f' g' := by
  obtain ⟨p, hp⟩ := h
  let F : C(unitInterval × (Circle × Ba e), Matrix σ σ ℂ) := ⟨_, jcont p⟩
  let Ψ : C(unitInterval × (Circle × Ba e), unitInterval × Sp (e + 2)) :=
    ⟨fun q => (q.1, ph q.2), continuous_fst.prodMk ((ph_cont e).comp continuous_snd)⟩
  have hs : Function.Surjective Ψ := fun ⟨t, a⟩ => by
    obtain ⟨y, hy⟩ := ph_surj e a
    exact ⟨(t, y), by simp [Ψ, hy]⟩
  have hq : IsQuotientMap Ψ := quot_of Ψ Ψ.continuous hs
  have hF : Function.FactorsThrough F Ψ := by
    rintro ⟨t, z, x⟩ ⟨t', z', x'⟩ h
    have h1 : t = t' := congrArg Prod.fst h
    have h2 : ph (z, x) = ph (z', x') := congrArg Prod.snd h
    subst h1
    obtain ⟨h3, h4⟩ := ph_fib _ _ _ _ h2
    subst h3
    change p t (z, x) = p t (z', x)
    rcases h4 with rfl | h4
    · rfl
    · rw [(hp t).2 z x h4, (hp t).2 z' x h4]
  let G : C(unitInterval × Sp (e + 2), Matrix σ σ ℂ) := hq.lift F hF
  have hG : ∀ t y, G (t, ph y) = p t y := fun t y => by
    have := congrArg (fun k => k (t, y)) (hq.lift_comp F hF)
    exact this
  refine ⟨⟨G.curry, ?_, ?_⟩, fun t a => ?_⟩
  · ext a : 1
    obtain ⟨y, rfl⟩ := ph_surj e a
    change G (0, ph y) = _
    rw [hG, p.source, hf]
  · ext a : 1
    obtain ⟨y, rfl⟩ := ph_surj e a
    change G (1, ph y) = _
    rw [hG, p.target, hg]
  · obtain ⟨y, rfl⟩ := ph_surj e a
    change IsUnit (G (t, ph y)).det
    rw [hG]; exact (hp t).1 y

/-- a null homotopic function extends to the ball -/
lemma extend {n : ℕ} (a₀ : Sp n) (f : C(Sp n, Matrix σ σ ℂ)) (A : Matrix σ σ ℂ)
    (h : JoinedIn (Inv (Sp n) σ) f (ContinuousMap.const _ A)) :
    ∃ W : C(Ba n, Matrix σ σ ℂ), (∀ x, IsUnit (W x).det) ∧
      ∀ (a : Sp n) (x : Ba n), x.val = a.val → W x = f a := by
  obtain ⟨p, hp⟩ := h.symm
  let F : C(unitInterval × Sp n, Matrix σ σ ℂ) := ⟨_, jcont p⟩
  have dps : ∀ (t : ℝ) (a : Sp n), (t • a.val) ⬝ᵥ (t • a.val) = t * t := fun t a => by
    rw [smul_dotProduct, dotProduct_smul, a.2]; simp
  let Ψ : C(unitInterval × Sp n, Ba n) := ⟨fun q => ⟨(q.1 : ℝ) • q.2.val, by
    rw [dps]; have h1 := q.1.2.1; have h2 := q.1.2.2; nlinarith⟩, by
      refine Continuous.subtype_mk ?_ _
      fun_prop⟩
  have hs : Function.Surjective Ψ := by
    intro x
    by_cases h0 : x.val ⬝ᵥ x.val = 0
    · refine ⟨(0, a₀), Subtype.ext ?_⟩
      change ((0 : unitInterval) : ℝ) • a₀.val = x.val
      rw [dotProduct_self_eq_zero.1 h0]; simp
    · have h1 : 0 < x.val ⬝ᵥ x.val := lt_of_le_of_ne (dp_nonneg _) (Ne.symm h0)
      have h2 := Real.sqrt_pos.2 h1
      refine ⟨(⟨√(x.val ⬝ᵥ x.val), h2.le, Real.sqrt_le_one.2 x.2⟩,
        ⟨(√(x.val ⬝ᵥ x.val))⁻¹ • x.val, ?_⟩), Subtype.ext ?_⟩
      · rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← mul_inv,
          Real.mul_self_sqrt h1.le, inv_mul_cancel₀ h0]
      · change √(x.val ⬝ᵥ x.val) • ((√(x.val ⬝ᵥ x.val))⁻¹ • x.val) = x.val
        rw [smul_smul, mul_inv_cancel₀ h2.ne', one_smul]
  have hq : IsQuotientMap Ψ := quot_of Ψ Ψ.continuous hs
  have hF : Function.FactorsThrough F Ψ := by
    rintro ⟨t, a⟩ ⟨t', a'⟩ h
    have h1 : (t : ℝ) • a.val = (t' : ℝ) • a'.val := congrArg Subtype.val h
    have h2 : (t : ℝ) * t = t' * t' := by rw [← dps t a, h1, dps]
    have h3 : t = t' := Subtype.ext (by
      have h5 := t.2.1; have h6 := t'.2.1
      nlinarith [mul_self_eq_mul_self_iff.1 h2 |>.elim (fun h => h) (fun h => by linarith)])
    subst h3
    change p t a = p t a'
    by_cases h4 : (t : ℝ) = 0
    · obtain rfl : t = 0 := Subtype.ext h4
      rw [p.source]; rfl
    · have : a = a' := Subtype.ext (smul_right_injective _ h4 h1)
      rw [this]
  let G : C(Ba n, Matrix σ σ ℂ) := hq.lift F hF
  have hG : ∀ t a, G (Ψ (t, a)) = p t a := fun t y => by
    have := congrArg (fun k => k (t, y)) (hq.lift_comp F hF)
    exact this
  refine ⟨G, fun x => ?_, fun a x hx => ?_⟩
  · obtain ⟨⟨t, a⟩, rfl⟩ := hs x
    rw [hG]; exact hp t a
  · have : x = Ψ (1, a) := Subtype.ext (by
      change x.val = ((1 : unitInterval) : ℝ) • a.val
      rw [hx]; simp)
    rw [this, hG, p.target]

noncomputable def rh {e : ℕ} (a : Sp (e + 2)) : Sp (e + 2) := ph (1, tl a)

lemma rh_cont (e : ℕ) : Continuous (rh (e := e)) :=
  (ph_cont e).comp (continuous_const.prodMk (tl_cont e))

lemma rh_ph {e : ℕ} (y : Circle × Ba e) : rh (ph y) = ph (1, y.2) := by rw [rh, tl_ph]

def shr {e : ℕ} (t : unitInterval) (x : Ba e) : Ba e := ⟨(t : ℝ) • x.val, by
  rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul]
  have h1 := t.2.1; have h2 := t.2.2; have h3 := x.2; have h4 := dp_nonneg x.val
  have h5 : (t : ℝ) * t ≤ 1 := by nlinarith
  nlinarith [mul_nonneg h1 h1]⟩

lemma shr_cont (e : ℕ) : Continuous fun q : unitInterval × Ba e => shr q.1 q.2 :=
  Continuous.subtype_mk (by fun_prop) _

/-- a function that factors through the half sphere is null homotopic -/
lemma hemi {e : ℕ} (v v' : C(Sp (e + 2), Matrix σ σ ℂ)) (hv : v ∈ Inv _ σ)
    (h : ∀ a, v' a = v (rh a)) :
    ∃ A, JoinedIn (Inv (Sp (e + 2)) σ) v' (ContinuousMap.const _ A) := by
  let F : C(unitInterval × Sp (e + 2), Matrix σ σ ℂ) :=
    ⟨fun q => v (ph (1, shr q.1 (tl q.2))), v.continuous.comp ((ph_cont e).comp
      (continuous_const.prodMk ((shr_cont e).comp (f := fun q : unitInterval × Sp (e + 2) =>
        (q.1, tl q.2)) (continuous_fst.prodMk ((tl_cont e).comp continuous_snd)))))⟩
  refine ⟨v (ph (1, ⟨0, by simp⟩)), JoinedIn.symm ⟨⟨F.curry, ?_, ?_⟩, fun t a => hv _⟩⟩
  · ext a : 1
    change v (ph (1, shr 0 (tl a))) = v (ph (1, ⟨0, _⟩))
    congr 3
    exact Subtype.ext (by simp [shr])
  · ext a : 1
    change v (ph (1, shr 1 (tl a))) = v' a
    rw [h, rh]
    congr 3
    exact Subtype.ext (by simp [shr])

end desc
end Bott

namespace Bott
open Filter Topology Matrix

section onball
variable {ι κ σ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype σ] [DecidableEq σ]

/-- the ball with the boundary collapsed -/
abbrev Col (e : ℕ) := Set.range fun x : Ba e => ((ht x • x.val, ht x) : (Fin e → ℝ) × ℝ)

lemma col_cont (e : ℕ) : Continuous fun x : Ba e => ((ht x • x.val, ht x) : (Fin e → ℝ) × ℝ) :=
  ((ht_cont e).smul continuous_subtype_val).prodMk (ht_cont e)

instance (e : ℕ) : CompactSpace (Col e) := isCompact_iff_compactSpace.1 (isCompact_range (col_cont e))

lemma ballA {e : ℕ} (e₀ : Ba e) (he : e₀ ∈ Ed e) (f : C(Circle × Ba e, Matrix ι ι ℂ))
    (hf : f ∈ InvE (Ed e) ι) (h1 : ∀ x, f (1, x) = 1) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (P : C(Ba e, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ))
      (g : C(Circle × Ba e, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)), (∀ x, P x * P x = P x) ∧
      (∀ x ∈ Ed e, P x = P e₀) ∧
      (∀ z x, g (z, x) = nl (P e₀) (P x) z) ∧ JoinedIn (InvE (Ed e) (ι ⊕ κ)) (st κ f) g := by
  let q : C(Ba e, Col e) := ⟨fun x => ⟨_, x, rfl⟩, (col_cont e).subtype_mk _⟩
  have qs : Function.Surjective q := by rintro ⟨_, x, rfl⟩; exact ⟨x, rfl⟩
  have qE : ∀ x ∈ Ed e, q x = q e₀ := fun x hx => Subtype.ext (by
    change (ht x • x.val, ht x) = (ht e₀ • e₀.val, ht e₀)
    rw [ht_one x hx, ht_one e₀ he, zero_smul, zero_smul])
  have qi : ∀ x x', q x = q x' → x = x' ∨ (x ∈ Ed e ∧ x' ∈ Ed e) := by
    intro x x' h
    have h1 : (ht x • x.val, ht x) = (ht x' • x'.val, ht x') := congrArg Subtype.val h
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    by_cases h0 : ht x = 0
    · exact Or.inr ⟨ht_zero x h0, ht_zero x' (h3 ▸ h0)⟩
    · left
      rw [← h3] at h2
      exact Subtype.ext (smul_right_injective _ h0 h2)
  let Ψ : C(Circle × Ba e, Circle × Col e) := ⟨fun y => (y.1, q y.2), by fun_prop⟩
  have hs : Function.Surjective Ψ := fun ⟨z, x⟩ => by
    obtain ⟨y, hy⟩ := qs x
    exact ⟨(z, y), by simp [Ψ, hy]⟩
  have hq : IsQuotientMap Ψ := quot_of Ψ Ψ.continuous hs
  have hF : Function.FactorsThrough f Ψ := by
    rintro ⟨z, x⟩ ⟨z', x'⟩ h
    obtain rfl : z = z' := congrArg Prod.fst h
    rcases qi x x' (congrArg Prod.snd h) with rfl | ⟨a, b⟩
    · rfl
    · rw [hf.2 z x a, hf.2 z x' b]
  let F := hq.lift f hF
  have hFv : ∀ y, F (Ψ y) = f y := fun y => congrArg (fun k => k y) (hq.lift_comp f hF)
  obtain ⟨κ, i1, i2, P, g, hP, hg, hj⟩ := thmA (q e₀) F (fun y => by
      obtain ⟨y, rfl⟩ := hs y; rw [hFv]; exact hf.1 y) (fun x => by
      obtain ⟨x, rfl⟩ := qs x; exact (hFv (1, x)).trans (h1 x)) (fun z =>
      (hFv (z, e₀)).trans (hf.2 z e₀ he))
  refine ⟨κ, i1, i2, P.comp q, g.comp Ψ, fun x => hP _, fun x hx => ?_, fun z x => hg z (q x), ?_⟩
  · change P (q x) = P (q e₀); rw [qE x hx]
  · obtain ⟨p, hp⟩ := hj
    have e1 : (st κ F).comp Ψ = st κ f := by
      ext y : 1
      change fromBlocks (F (Ψ y)) 0 0 1 = fromBlocks (f y) 0 0 1
      rw [hFv]
    have hc : Continuous fun k : C(Circle × Col e, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) => k.comp Ψ :=
      ContinuousMap.continuous_precomp Ψ
    rw [← e1]
    exact ⟨p.map hc, fun t => ⟨fun y => (hp t).1 _, fun z x hx => (hp t).2 z _ (qE x hx)⟩⟩

/-- An idempotent family over the ball has a trivial image. -/
lemma balltriv {e : ℕ} (P : C(Ba e, Matrix σ σ ℂ)) (hP : ∀ x, P x * P x = P x) :
    ∃ (n : ℕ) (Y : C(Ba e, Matrix σ (Fin n) ℂ)) (Z : C(Ba e, Matrix (Fin n) σ ℂ)),
      (∀ x, Y x * Z x = P x) ∧ ∀ x, Z x * Y x = 1 := by
  let cl : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hcl : Continuous cl := continuous_projIcc
  obtain ⟨g, h, hg, hh, gh, hg', gi⟩ := transport (fun (x : Ba e) s => P (shr (cl s) x))
    (P.continuous.comp ((shr_cont e).comp (f := fun p : Ba e × ℝ => (cl p.2, p.1)) (by fun_prop)))
    (fun x s => hP _)
  let o : Ba e := ⟨0, by simp⟩
  have h0 : ∀ x : Ba e, shr (cl 0) x = o := fun x => Subtype.ext (by simp [shr, cl, o])
  have h1 : ∀ x : Ba e, shr (cl 1) x = x := fun x => Subtype.ext (by simp [shr, cl])
  obtain ⟨n, u, v, uv, vu⟩ := factor (P o) (hP o)
  refine ⟨n, ⟨fun x => g x * u, hg.matrix_mul continuous_const⟩,
    ⟨fun x => v * h x, continuous_const.matrix_mul hh⟩, fun x => ?_, fun x => ?_⟩
  · have h2 := gi x
    beta_reduce at h2
    rw [h0, h1, ← uv] at h2
    calc g x * u * (v * h x) = g x * (u * v) * h x := by simp only [Matrix.mul_assoc]
      _ = P x * (g x * h x) := by rw [h2, Matrix.mul_assoc]
      _ = _ := by rw [gh, Matrix.mul_one]
  · calc v * h x * (g x * u) = v * (h x * g x) * u := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hg', Matrix.mul_one, vu]

end onball

section lin
open scoped ComplexOrder
variable {δ : Type} [Fintype δ] [DecidableEq δ]

noncomputable def cl2 (z : ℂ) (C : Matrix δ δ ℂ) : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ :=
  fromBlocks (starRingEnd ℂ z • 1) C (-Cᴴ) (z • 1)

lemma cl2_unit (z : ℂ) (C : Matrix δ δ ℂ) (h : z ≠ 0 ∨ IsUnit C.det) : IsUnit (cl2 z C).det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, v0, hv⟩ := exists_mulVec_eq_zero_iff.2 h0
  obtain ⟨u, w, rfl⟩ : ∃ u w, v = Sum.elim u w :=
    ⟨v ∘ Sum.inl, v ∘ Sum.inr, (Sum.elim_comp_inl_inr v).symm⟩
  rw [cl2, fromBlocks_mulVec] at hv
  have e1 : starRingEnd ℂ z • u + C *ᵥ w = 0 := by
    have := congrArg (fun f => f ∘ Sum.inl) hv
    simpa [smul_mulVec] using this
  have e2 : -(Cᴴ *ᵥ u) + z • w = 0 := by
    have := congrArg (fun f => f ∘ Sum.inr) hv
    simpa [smul_mulVec, neg_mulVec] using this
  -- the sum of |z|^2 |w|^2 and |C w|^2 is zero
  have e3 : Cᴴ *ᵥ (C *ᵥ w) + (starRingEnd ℂ z * z) • w = 0 := by
    have h1 : C *ᵥ w = -(starRingEnd ℂ z • u) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact e1
    have h2 : z • w = Cᴴ *ᵥ u := by
      rw [← sub_eq_zero, sub_eq_neg_add]; exact e2
    rw [h1, mulVec_neg, mulVec_smul, ← smul_smul, h2]; simp
  have e4 : star (C *ᵥ w) ⬝ᵥ (C *ᵥ w) + (starRingEnd ℂ z * z) * (star w ⬝ᵥ w) = 0 := by
    have h1 := congrArg (fun f => star w ⬝ᵥ f) e3
    simp only [dotProduct_add, dotProduct_smul, dotProduct_zero, smul_eq_mul] at h1
    rw [star_mulVec, ← dotProduct_mulVec]
    exact h1
  have p1 : 0 ≤ star (C *ᵥ w) ⬝ᵥ (C *ᵥ w) := dotProduct_star_self_nonneg _
  have p2 : 0 ≤ (starRingEnd ℂ z * z) * (star w ⬝ᵥ w) :=
    mul_nonneg (star_mul_self_nonneg z) (dotProduct_star_self_nonneg _)
  obtain ⟨q1, q2⟩ := (add_eq_zero_iff_of_nonneg p1 p2).1 e4
  have q3 : C *ᵥ w = 0 := dotProduct_star_self_eq_zero.1 q1
  apply v0
  rcases h with hz | hC
  · have hz' : starRingEnd ℂ z ≠ 0 := (map_ne_zero _).2 hz
    have w0 : w = 0 := dotProduct_star_self_eq_zero.1
      ((mul_eq_zero.1 q2).resolve_left (mul_ne_zero hz' hz))
    rw [q3, add_zero] at e1
    have u0 := (smul_eq_zero.1 e1).resolve_left hz'
    rw [u0, w0]; ext i; cases i <;> rfl
  · have w0 : w = 0 := by
      by_contra hw
      exact hC.ne_zero (exists_mulVec_eq_zero_iff.1 ⟨w, hw, q3⟩)
    have u0 : u = 0 := by
      by_contra hu
      rw [w0, smul_zero, add_zero, neg_eq_zero] at e2
      have := exists_mulVec_eq_zero_iff.1 ⟨u, hu, e2⟩
      rw [det_conjTranspose] at this
      exact hC.ne_zero (star_eq_zero.1 this)
    rw [u0, w0]; ext i; cases i <;> rfl

/-- the linear matrix one step up -/
noncomputable def lift2 {e : ℕ} (c : (Fin e → ℝ) →ₗ[ℝ] Matrix δ δ ℂ) :
    (Fin (e + 2) → ℝ) →ₗ[ℝ] Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ where
  toFun a := cl2 (zc a) (c fun i => a i.succ.succ)
  map_add' a b := by
    have h : (fun i : Fin e => (a + b) i.succ.succ) = (fun i => a i.succ.succ) +
      fun i => b i.succ.succ := rfl
    rw [h, map_add, map_add]
    simp only [cl2, fromBlocks_add, map_add, add_smul, conjTranspose_add, neg_add]
  map_smul' t a := by
    have h : (fun i : Fin e => (t • a) i.succ.succ) = t • (fun i => a i.succ.succ) := rfl
    rw [h, map_smul, map_smul]
    simp only [cl2, RingHom.id_apply]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.smul_apply, mul_assoc]

lemma lift2_eq {e : ℕ} (c : (Fin e → ℝ) →ₗ[ℝ] Matrix δ δ ℂ) (a : Sp (e + 2)) :
    lift2 c a.val = cl2 (zc a.val) (c (tl a).val) := rfl

lemma lift2_ph {e : ℕ} (c : (Fin e → ℝ) →ₗ[ℝ] Matrix δ δ ℂ) (y : Circle × Ba e) :
    lift2 c (ph y).val = cl2 ((ht y.2 : ℂ) * (y.1 : ℂ)) (c y.2.val) := by
  rw [lift2_eq, zc_ph, tl_ph]

end lin
end Bott

namespace Bott
open Filter Topology Matrix

section blocks
variable {σ π δ τ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype π] [DecidableEq π]
  [Fintype δ] [DecidableEq δ] [Fintype τ] [DecidableEq τ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ]

lemma lam_blk (P : Matrix σ σ ℂ) (R : Matrix π π ℂ) (z : ℂ) :
    lam (fromBlocks P 0 0 R) z = fromBlocks (lam P z) 0 0 (lam R z) := by
  unfold lam
  rw [← fromBlocks_one, fromBlocks_smul, sub_eq_add_neg, fromBlocks_neg, fromBlocks_add,
    fromBlocks_add]
  simp [sub_eq_add_neg]

lemma nl_blk (P P' : Matrix σ σ ℂ) (R R' : Matrix π π ℂ) (z : Circle) :
    nl (fromBlocks P 0 0 R) (fromBlocks P' 0 0 R') z =
      fromBlocks (nl P P' z) 0 0 (nl R R' z) := by
  unfold nl
  rw [lam_blk, lam_blk, fromBlocks_multiply]
  simp

lemma nl_self (P : Matrix σ σ ℂ) (hP : P * P = P) (z : Circle) : nl P P z = 1 := by
  unfold nl
  rw [lam_mul P hP, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, lam_one]

lemma blkpath {D : Type} [TopologicalSpace D] [LocallyCompactSpace D] {E : Set D}
    {f g : C(Circle × D, Matrix ι ι ℂ)}
    (h : JoinedIn (InvE E ι) f g) (B : C(Circle × D, Matrix κ κ ℂ)) (hB : B ∈ InvE E κ) :
    JoinedIn (InvE E (ι ⊕ κ)) (blk f 0 0 B) (blk g 0 0 B) := by
  obtain ⟨p, hp⟩ := h
  let Φ : C(Circle × D, Matrix ι ι ℂ) → C(Circle × D, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) :=
    fun f => blk f 0 0 B
  have hΦ : Continuous Φ := cont_op Φ (by
    have : Continuous fun p : C(Circle × D, Matrix ι ι ℂ) × (Circle × D) => p.1 p.2 := by fun_prop
    exact this.matrix_fromBlocks continuous_const continuous_const
      (B.continuous.comp continuous_snd))
  refine ⟨p.map hΦ, fun t => ⟨fun y => ?_, fun z x hx => ?_⟩⟩
  · change IsUnit (fromBlocks (p t y) 0 0 (B y)).det
    rw [det_fromBlocks_zero₂₁]; exact ((hp t).1 y).mul (hB.1 y)
  · change fromBlocks (p t (z, x)) 0 0 (B (z, x)) = 1
    rw [(hp t).2 z x hx, hB.2 z x hx, fromBlocks_one]

lemma core {e : ℕ} (e₀ : Ba e) (he : e₀ ∈ Ed e) (P : C(Ba e, Matrix σ σ ℂ))
    (Y : C(Ba e, Matrix σ π ℂ)) (Z : C(Ba e, Matrix π σ ℂ)) (hYZ : ∀ x, Y x * Z x = P x)
    (hZY : ∀ x, Z x * Y x = 1) (hPE : ∀ x ∈ Ed e, P x = P e₀)
    (c : (Fin e → ℝ) →ₗ[ℝ] Matrix δ δ ℂ) (G : C(Ba e, Matrix (π ⊕ (δ ⊕ τ)) (π ⊕ (δ ⊕ τ)) ℂ))
    (hG : ∀ x, IsUnit (G x).det)
    (hGb : ∀ x ∈ Ed e, G x = fromBlocks (Z e₀ * Y x) 0 0 (fromBlocks (c x.val) 0 0 1))
    (hl : ∀ a : Sp (e + 2), IsUnit (lift2 c a.val).det)
    (g : C(Circle × Ba e, Matrix (σ ⊕ ((δ ⊕ δ) ⊕ τ)) (σ ⊕ ((δ ⊕ δ) ⊕ τ)) ℂ))
    (hg : ∀ z x, g (z, x) = fromBlocks (nl (P e₀) (P x) z) 0 0
      (fromBlocks (lift2 c (ph (z, x)).val * (lift2 c (ph (1, x)).val)⁻¹) 0 0 1)) :
    JoinedIn (InvE (Ed e) _) (st (π ⊕ (δ ⊕ τ)) g) 1 := by
  let U : Ba e → Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ := fun x => lift2 c (ph (1, x)).val
  have eU : ∀ x, U x = cl2 (ht x) (c x.val) := fun x => by
    change lift2 c (ph (1, x)).val = _
    rw [lift2_ph, Circle.coe_one, mul_one]
  have cU : Continuous U := (LinearMap.continuous_of_finiteDimensional (lift2 c)).comp
    (continuous_subtype_val.comp ((ph_cont e).comp (continuous_const.prodMk continuous_id)))
  have cUi : Continuous fun x => (U x)⁻¹ := cinv cU fun x => hl _
  have UUi : ∀ x, U x * (U x)⁻¹ = 1 := fun x => mul_nonsing_inv _ (hl _)
  have UiU : ∀ x, (U x)⁻¹ * U x = 1 := fun x => nonsing_inv_mul _ (hl _)
  have cGi : Continuous fun x => (G x)⁻¹ := cinv G.continuous hG
  let r2 : Matrix (δ ⊕ δ) δ ℂ := fromRows 0 1
  let c2 : Matrix δ (δ ⊕ δ) ℂ := fromCols 0 1
  let r1 : Matrix (δ ⊕ δ) δ ℂ := fromRows 1 0
  let c1 : Matrix δ (δ ⊕ δ) ℂ := fromCols 1 0
  have cr : c2 * r2 = 1 := by simp [c2, r2, fromCols_mul_fromRows]
  have rc : r2 * c2 = fromBlocks 0 0 0 1 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [c2, r2, fromRows_mul_fromCols]
  have rc1 : r1 * c1 = fromBlocks 1 0 0 0 := by
    ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [c1, r1, fromRows_mul_fromCols]
  have h0 : ∀ x ∈ Ed e, U x = fromBlocks 0 (c x.val) (-(c x.val)ᴴ) 0 := fun x hx => by
    rw [eU, ht_one x hx]; simp [cl2]
  have k1 : ∀ x ∈ Ed e, U x * r2 = r1 * c x.val := fun x hx => by
    rw [h0 x hx]
    simp [r1, r2, fromBlocks_mul_fromRows, fromRows_mul]
  have k2 : ∀ x ∈ Ed e, c x.val * (c2 * (U x)⁻¹) = c1 := fun x hx => by
    have : c x.val * c2 = c1 * U x := by
      rw [h0 x hx]
      simp [c1, c2, fromCols_mul_fromBlocks, mul_fromCols]
    rw [← Matrix.mul_assoc, this, Matrix.mul_assoc, UUi, Matrix.mul_one]
  let Y0 : Ba e → Matrix (σ ⊕ ((δ ⊕ δ) ⊕ τ)) (π ⊕ (δ ⊕ τ)) ℂ := fun x =>
    fromBlocks (Y x) 0 0 (fromBlocks (U x * r2) 0 0 1)
  let Z0 : Ba e → Matrix (π ⊕ (δ ⊕ τ)) (σ ⊕ ((δ ⊕ δ) ⊕ τ)) ℂ := fun x =>
    fromBlocks (Z x) 0 0 (fromBlocks (c2 * (U x)⁻¹) 0 0 1)
  have cY0 : Continuous Y0 := Y.continuous.matrix_fromBlocks continuous_const continuous_const
    ((cU.matrix_mul continuous_const).matrix_fromBlocks continuous_const continuous_const
      continuous_const)
  have cZ0 : Continuous Z0 := Z.continuous.matrix_fromBlocks continuous_const continuous_const
    ((continuous_const.matrix_mul cUi).matrix_fromBlocks continuous_const continuous_const
      continuous_const)
  let Q : Ba e → Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ := fun x => U x * fromBlocks 0 0 0 1 * (U x)⁻¹
  have eQ : ∀ x, U x * r2 * (c2 * (U x)⁻¹) = Q x := fun x => by
    change _ = U x * fromBlocks 0 0 0 1 * (U x)⁻¹
    rw [← rc]; simp only [Matrix.mul_assoc]
  have hYZ0 : ∀ x, Y0 x * Z0 x = fromBlocks (P x) 0 0 (fromBlocks (Q x) 0 0 1) := fun x => by
    simp only [Y0, Z0, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hYZ, eQ, Matrix.mul_one]
  have hZY0 : ∀ x, Z0 x * Y0 x = 1 := fun x => by
    have h1 : c2 * (U x)⁻¹ * (U x * r2) = 1 := by
      calc _ = c2 * ((U x)⁻¹ * U x) * r2 := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [UiU, Matrix.mul_one, cr]
    simp only [Y0, Z0, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      hZY, h1, Matrix.mul_one, fromBlocks_one]
  have cP : Continuous fun x => Y0 x * Z0 x := cY0.matrix_mul cZ0
  -- constancy over the edge
  have yE : ∀ x ∈ Ed e, Y x = Y e₀ * (Z e₀ * Y x) := fun x hx => by
    rw [← Matrix.mul_assoc, hYZ, ← hPE x hx, ← hYZ, Matrix.mul_assoc, hZY, Matrix.mul_one]
  have zE : ∀ x ∈ Ed e, Z e₀ * Y x * Z x = Z e₀ := fun x hx => by
    rw [Matrix.mul_assoc, hYZ, hPE x hx, ← hYZ, ← Matrix.mul_assoc, hZY, Matrix.one_mul]
  have YE : ∀ x ∈ Ed e, Y0 x * (G x)⁻¹ =
      fromBlocks (Y e₀) 0 0 (fromBlocks r1 0 0 (1 : Matrix τ τ ℂ)) := fun x hx => by
    have h1 : Y0 x = fromBlocks (Y e₀) 0 0 (fromBlocks r1 0 0 (1 : Matrix τ τ ℂ)) * G x := by
      rw [hGb x hx]
      simp only [Y0, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, k1 x hx, ← yE x hx]
    rw [h1, Matrix.mul_assoc, mul_nonsing_inv _ (hG x), Matrix.mul_one]
  have ZE : ∀ x ∈ Ed e, G x * Z0 x =
      fromBlocks (Z e₀) 0 0 (fromBlocks c1 0 0 (1 : Matrix τ τ ℂ)) := fun x hx => by
    rw [hGb x hx]
    simp only [Z0, fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
        Matrix.mul_one, k2 x hx, zE x hx]
  have hQ : ∀ (z : Circle) x, nl (Q e₀) (Q x) z =
      lift2 c (ph (z, x)).val * (lift2 c (ph (1, x)).val)⁻¹ := fun z x => by
    have q0 : Q e₀ = fromBlocks 1 0 0 0 := by
      rw [← eQ, k1 e₀ he, Matrix.mul_assoc, k2 e₀ he, rc1]
    have l0 : lam (Q e₀) ((z⁻¹ : Circle) : ℂ) = fromBlocks (starRingEnd ℂ (z : ℂ) • 1) 0 0 1 := by
      rw [q0, lam_blk, Circle.coe_inv_eq_conj]
      simp [lam]
    have l1 : lam (Q x) (z : ℂ) = U x * fromBlocks 1 0 0 ((z : ℂ) • 1) * (U x)⁻¹ := by
      have : (fromBlocks 1 0 0 ((z : ℂ) • 1) : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ) =
          (1 - fromBlocks 0 0 0 1) + (z : ℂ) • fromBlocks 0 0 0 1 := by
        rw [← lam, lam_blk]; simp [lam]
      rw [this, mul_add, add_mul, mul_sub, sub_mul, Matrix.mul_one, UUi, Matrix.mul_smul,
        Matrix.smul_mul]
      rfl
    unfold nl
    rw [l0, l1, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    change _ * (U x)⁻¹ = _ * (U x)⁻¹
    congr 1
    rw [eU, lift2_ph, cl2, cl2, fromBlocks_multiply, fromBlocks_multiply]
    have hz : starRingEnd ℂ (z : ℂ) * (z : ℂ) = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
    have hz' : (z : ℂ) * starRingEnd ℂ (z : ℂ) = 1 := by rw [mul_comm]; exact hz
    simp only [map_mul, Complex.conj_ofReal, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_zero, smul_smul, hz, hz',
      one_smul, mul_comm (z : ℂ) (ht x : ℂ), mul_comm (starRingEnd ℂ (z : ℂ)) (ht x : ℂ)]
  refine rot (Ed e) e₀ ⟨fun x => Y0 x * Z0 x, cP⟩ ⟨fun x => Y0 x * (G x)⁻¹, cY0.matrix_mul cGi⟩
    ⟨fun x => G x * Z0 x, G.continuous.matrix_mul cZ0⟩ (fun x => ?_) (fun x => ?_)
    (fun x hx => ?_) (fun x hx => ?_) g fun z x => ?_
  · change Y0 x * (G x)⁻¹ * (G x * Z0 x) = Y0 x * Z0 x
    calc _ = Y0 x * ((G x)⁻¹ * G x) * Z0 x := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [nonsing_inv_mul _ (hG x), Matrix.mul_one]
  · change G x * Z0 x * (Y0 x * (G x)⁻¹) = 1
    calc _ = G x * (Z0 x * Y0 x) * (G x)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hZY0, Matrix.mul_one, mul_nonsing_inv _ (hG x)]
  · change Y0 x * (G x)⁻¹ = Y0 e₀ * (G e₀)⁻¹
    rw [YE x hx, YE e₀ he]
  · change G x * Z0 x = G e₀ * Z0 e₀
    rw [ZE x hx, ZE e₀ he]
  · change _ = nl (Y0 e₀ * Z0 e₀) (Y0 x * Z0 x) z
    rw [hg, hYZ0, hYZ0, nl_blk, nl_blk, hQ, nl_self 1 (Matrix.mul_one 1)]

/-- the total block matrix -/
noncomputable def big (κ τ π : Type) [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]
    [Fintype π] [DecidableEq π] (A : Matrix ι ι ℂ) (L : Matrix δ δ ℂ) :
    Matrix (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) ℂ :=
  fromBlocks (fromBlocks (fromBlocks A 0 0 1) 0 0 (fromBlocks L 0 0 1)) 0 0 1

lemma big_mul (A A' : Matrix ι ι ℂ) (L L' : Matrix δ δ ℂ) :
    big κ τ π A L * big κ τ π A' L' = big κ τ π (A * A') (L * L') := by
  simp [big, fromBlocks_multiply]

lemma big_one : big κ τ π (1 : Matrix ι ι ℂ) (1 : Matrix δ δ ℂ) = 1 := by simp [big]

lemma big_unit (A : Matrix ι ι ℂ) (L : Matrix δ δ ℂ) (hA : IsUnit A.det) (hL : IsUnit L.det) :
    IsUnit (big κ τ π A L).det := by
  simp only [big, det_fromBlocks_zero₂₁, det_one, mul_one]
  exact hA.mul hL

lemma big_cont {Y : Type} [TopologicalSpace Y] {A : Y → Matrix ι ι ℂ} {L : Y → Matrix δ δ ℂ}
    (hA : Continuous A) (hL : Continuous L) : Continuous fun y => big κ τ π (A y) (L y) :=
  ((hA.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_fromBlocks
    continuous_const continuous_const (hL.matrix_fromBlocks continuous_const continuous_const
    continuous_const)).matrix_fromBlocks continuous_const continuous_const continuous_const

def eqv (ι κ δ τ π : Type) : ι ⊕ (δ ⊕ (κ ⊕ (τ ⊕ π))) ≃ ((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π where
  toFun := Sum.elim (fun i => .inl (.inl (.inl i))) (Sum.elim (fun i => .inl (.inr (.inl i)))
    (Sum.elim (fun i => .inl (.inl (.inr i))) (Sum.elim (fun i => .inl (.inr (.inr i))) .inr)))
  invFun := Sum.elim (Sum.elim (Sum.elim .inl fun i => .inr (.inr (.inl i)))
    (Sum.elim (fun i => .inr (.inl i)) fun i => .inr (.inr (.inr (.inl i)))))
    fun i => .inr (.inr (.inr (.inr i)))
  left_inv := by rintro (i | i | i | i | i) <;> rfl
  right_inv := by rintro (((i | i) | (i | i)) | i) <;> rfl

lemma big_eqv (A : Matrix ι ι ℂ) (L : Matrix δ δ ℂ) :
    (big κ τ π A L).submatrix (eqv ι κ δ τ π) (eqv ι κ δ τ π) =
      fromBlocks A 0 0 (fromBlocks L 0 0 1) := by
  ext i j
  rcases i with i | i | i | i | i <;> rcases j with j | j | j | j | j <;>
    simp [big, eqv, Matrix.one_apply]

lemma cl2_cl (z : ℂ) (C : Matrix δ δ ℂ) (r : ℂ) (h1 : C * Cᴴ = r • 1) (h2 : Cᴴ * C = r • 1) :
    cl2 z C * (cl2 z C)ᴴ = (z * starRingEnd ℂ z + r) • 1 ∧ (cl2 z C)ᴴ * cl2 z C = (z * starRingEnd ℂ z + r) • 1 := by
  have e : (fromBlocks ((z * starRingEnd ℂ z + r) • 1) 0 0 ((z * starRingEnd ℂ z + r) • 1) : Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ) =
      (z * starRingEnd ℂ z + r) • 1 := by
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero]
  have e2 : (cl2 z C)ᴴ = fromBlocks (z • 1) (-C) Cᴴ (starRingEnd ℂ z • 1) := by
    rw [cl2, fromBlocks_conjTranspose]
    simp [conjTranspose_smul]
  rw [e2, cl2, ← e, fromBlocks_multiply, fromBlocks_multiply]
  constructor
  · congr 1 <;> simp [h1, h2, smul_smul, add_smul, mul_comm, add_comm]
  · congr 1 <;> simp [h1, h2, smul_smul, add_smul, mul_comm, add_comm]

lemma lift2_cl {e : ℕ} (c : (Fin e → ℝ) →ₗ[ℝ] Matrix δ δ ℂ)
    (h : ∀ a, c a * (c a)ᴴ = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 ∧ (c a)ᴴ * c a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1) (a : Fin (e + 2) → ℝ) :
    lift2 c a * (lift2 c a)ᴴ = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 ∧ (lift2 c a)ᴴ * lift2 c a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  have h1 := cl2_cl (zc a) (c fun i => a i.succ.succ) _ (h _).1 (h _).2
  have h2 : zc a * starRingEnd ℂ (zc a) + (((fun i : Fin e => a i.succ.succ) ⬝ᵥ (fun i : Fin e => a i.succ.succ) : ℝ) : ℂ) =
      ((a ⬝ᵥ a : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    have h3 : zc a = (a 0 : ℂ) + (a 1 : ℂ) * Complex.I := rfl
    rw [h3, Complex.normSq_apply, ← Complex.ofReal_add]
    congr 1
    simp only [dotProduct, Fin.sum_univ_succ]
    have h4 : (Fin.succ 0 : Fin (e + 2)) = 1 := rfl
    rw [h4]
    simp
    ring
  rw [h2] at h1
  exact h1

/-- Extension statement for the sphere `S^(e-1)`. -/
def Bo (e : ℕ) : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (w : C(Sp e, Matrix ι ι ℂ)), (∀ a, IsUnit (w a).det) →
    ∃ (δ τ : Type) (_ : Fintype δ) (_ : DecidableEq δ) (_ : Fintype τ) (_ : DecidableEq τ)
      (c : (Fin e → ℝ) →ₗ[ℝ] Matrix δ δ ℂ) (W : C(Ba e, Matrix (ι ⊕ (δ ⊕ τ)) (ι ⊕ (δ ⊕ τ)) ℂ)),
      (∀ x, IsUnit (W x).det) ∧ (∀ (a : Sp e) (x : Ba e), x.val = a.val →
        W x = fromBlocks (w a) 0 0 (fromBlocks (c a.val) 0 0 1)) ∧ (Odd e → IsEmpty δ) ∧
      ∀ a, c a * (c a)ᴴ = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 ∧ (c a)ᴴ * c a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1

/-- conclusion from a null homotopy of the normalised function -/
lemma finish {e : ℕ} (a₀ : Sp (e + 2)) (w : C(Sp (e + 2), Matrix ι ι ℂ))
    (hw : ∀ a, IsUnit (w a).det) (c : (Fin (e + 2) → ℝ) →ₗ[ℝ] Matrix δ δ ℂ)
    (hc : ∀ a : Sp (e + 2), IsUnit (c a.val).det)
    (h : ∀ f : C(Sp (e + 2), Matrix (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) ℂ),
      (∀ a, f a = big κ τ π (w a * (w (rh a))⁻¹) (c a.val * (c (rh a).val)⁻¹)) →
      JoinedIn (Inv _ _) f 1) :
    ∃ (τ' : Type) (_ : Fintype τ') (_ : DecidableEq τ')
      (W : C(Ba (e + 2), Matrix (ι ⊕ (δ ⊕ τ')) (ι ⊕ (δ ⊕ τ')) ℂ)),
      (∀ x, IsUnit (W x).det) ∧ (∀ (a : Sp (e + 2)) (x : Ba (e + 2)), x.val = a.val →
        W x = fromBlocks (w a) 0 0 (fromBlocks (c a.val) 0 0 1)) := by
  have cc : Continuous fun a : Sp (e + 2) => c a.val :=
    (LinearMap.continuous_of_finiteDimensional c).comp continuous_subtype_val
  let v : C(Sp (e + 2), Matrix (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) ℂ) :=
    ⟨fun a => big κ τ π (w a) (c a.val), big_cont w.continuous cc⟩
  have hv : v ∈ Inv _ _ := fun a => big_unit _ _ (hw a) (hc a)
  let v' : C(Sp (e + 2), Matrix (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) ℂ) :=
    ⟨fun a => v (rh a), v.continuous.comp (rh_cont e)⟩
  let f : C(Sp (e + 2), Matrix (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) (((ι ⊕ κ) ⊕ (δ ⊕ τ)) ⊕ π) ℂ) :=
    ⟨fun a => big κ τ π (w a * (w (rh a))⁻¹) (c a.val * (c (rh a).val)⁻¹),
      big_cont (w.continuous.matrix_mul (cinv (w.continuous.comp (rh_cont e)) fun a => hw _))
        (cc.matrix_mul (cinv (cc.comp (rh_cont e)) fun a => hc _))⟩
  have j1 := mappath (h f fun a => rfl) (fun k => k * v') (continuous_mul_const v')
    (fun k hk a => by
      change IsUnit (k a * v (rh a)).det
      rw [det_mul]; exact (hk a).mul (hv _))
  have e1 : f * v' = v := by
    ext a : 1
    change big κ τ π (w a * (w (rh a))⁻¹) (c a.val * (c (rh a).val)⁻¹) *
      big κ τ π (w (rh a)) (c (rh a).val) = big κ τ π (w a) (c a.val)
    rw [big_mul, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ (hw _),
      nonsing_inv_mul _ (hc _), Matrix.mul_one, Matrix.mul_one]
  beta_reduce at j1
  rw [e1, one_mul] at j1
  obtain ⟨A, hA⟩ := hemi v v' hv fun a => rfl
  obtain ⟨W, hW, hWb⟩ := extend a₀ v A (j1.trans hA)
  refine ⟨κ ⊕ (τ ⊕ π), inferInstance, inferInstance,
    ⟨fun x => (W x).submatrix (eqv ι κ δ τ π) (eqv ι κ δ τ π),
      W.continuous.matrix_submatrix _ _⟩, fun x => ?_, fun a x hx => ?_⟩
  · change IsUnit ((W x).submatrix _ _).det
    rw [det_submatrix_equiv_self]; exact hW x
  · change (W x).submatrix _ _ = _
    rw [hWb a x hx, ← big_eqv]; rfl

theorem step {e : ℕ} (he : 1 ≤ e) (ih : Bo e) : Bo (e + 2) := by
  intro ι _ _ w hw
  let e₀ : Ba e := ⟨Pi.single ⟨0, he⟩ 1, by simp⟩
  have h₀ : e₀ ∈ Ed e := by change e₀.val ⬝ᵥ e₀.val = 1; simp [e₀]
  let f : C(Circle × Ba e, Matrix ι ι ℂ) := ⟨fun y => w (ph y) * (w (ph (1, y.2)))⁻¹,
    (w.continuous.comp (ph_cont e)).matrix_mul (cinv (w.continuous.comp ((ph_cont e).comp
      (continuous_const.prodMk continuous_snd))) fun y => hw _)⟩
  have hf : f ∈ InvE (Ed e) ι := by
    refine ⟨fun y => ?_, fun z x hx => ?_⟩
    · change IsUnit (w (ph y) * (w (ph (1, y.2)))⁻¹).det
      rw [det_mul]; exact (hw _).mul (isUnit_nonsing_inv_det _ (hw _))
    · change w (ph (z, x)) * (w (ph (1, x)))⁻¹ = 1
      rw [ph_edge z x hx, mul_nonsing_inv _ (hw _)]
  obtain ⟨κ, i1, i2, P, g, hP, hPE, hg, hj⟩ := ballA e₀ h₀ f hf fun x => mul_nonsing_inv _ (hw _)
  obtain ⟨n, Y, Z, hYZ, hZY⟩ := balltriv P hP
  let w1 : C(Sp e, Matrix (Fin n) (Fin n) ℂ) := ⟨fun a => Z e₀ * Y ⟨a.val, a.2.le⟩,
    continuous_const.matrix_mul (Y.continuous.comp (continuous_subtype_val.subtype_mk _))⟩
  have hw1 : ∀ a, IsUnit (w1 a).det := by
    intro a
    let x : Ba e := ⟨a.val, a.2.le⟩
    have hx : x ∈ Ed e := a.2
    have h1 : Z e₀ * Y x * (Z x * Y e₀) = 1 := by
      calc _ = Z e₀ * (Y x * Z x) * Y e₀ := by simp only [Matrix.mul_assoc]
        _ = (Z e₀ * Y e₀) * (Z e₀ * Y e₀) := by
          rw [hYZ, hPE x hx, ← hYZ]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hZY, Matrix.mul_one]
    have h2 := congrArg det h1
    rw [det_mul, det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  obtain ⟨δ, τ, i3, i4, i5, i6, c, G, hG, hGb, hodd, hcl⟩ := ih (Fin n) w1 hw1
  have hGb' : ∀ x ∈ Ed e, G x = fromBlocks (Z e₀ * Y x) 0 0 (fromBlocks (c x.val) 0 0 1) :=
    fun x hx => hGb ⟨x.val, hx⟩ x rfl
  have hc : ∀ x ∈ Ed e, IsUnit (c x.val).det := fun x hx => by
    have h1 := hG x
    rw [hGb' x hx, det_fromBlocks_zero₂₁, det_fromBlocks_zero₂₁, det_one, mul_one] at h1
    exact isUnit_of_mul_isUnit_right h1
  have hl : ∀ a : Sp (e + 2), IsUnit (lift2 c a.val).det := fun a => by
    rw [lift2_eq]
    refine cl2_unit _ _ ?_
    by_cases h : zc a.val = 0
    · right
      refine hc _ ?_
      have h1 := zc_tl a
      rw [h, map_zero] at h1
      change (tl a).val ⬝ᵥ (tl a).val = 1
      linarith
    · exact Or.inl h
  have cl : Continuous fun a : Sp (e + 2) => lift2 c a.val :=
    (LinearMap.continuous_of_finiteDimensional (lift2 c)).comp continuous_subtype_val
  let B : C(Circle × Ba e, Matrix ((δ ⊕ δ) ⊕ τ) ((δ ⊕ δ) ⊕ τ) ℂ) :=
    ⟨fun y => fromBlocks (lift2 c (ph y).val * (lift2 c (ph (1, y.2)).val)⁻¹) 0 0 1,
      ((cl.comp (ph_cont e)).matrix_mul (cinv (cl.comp ((ph_cont e).comp
      (continuous_const.prodMk continuous_snd))) fun y => hl _)).matrix_fromBlocks
        continuous_const continuous_const continuous_const⟩
  have hB : B ∈ InvE (Ed e) _ := by
    refine ⟨fun y => ?_, fun z x hx => ?_⟩
    · change IsUnit (fromBlocks (lift2 c (ph y).val * (lift2 c (ph (1, y.2)).val)⁻¹) 0 0 1).det
      rw [det_fromBlocks_zero₂₁, det_one, mul_one, det_mul]
      exact (hl _).mul (isUnit_nonsing_inv_det _ (hl _))
    · change fromBlocks (lift2 c (ph (z, x)).val * (lift2 c (ph (1, x)).val)⁻¹) 0 0 1 = 1
      rw [ph_edge z x hx, mul_nonsing_inv _ (hl _), fromBlocks_one]
  have j1 := blkpath hj B hB
  have j2 := blkpath (κ := Fin n ⊕ (δ ⊕ τ)) j1 1 ⟨fun y => by
    change IsUnit (1 : Matrix (Fin n ⊕ (δ ⊕ τ)) (Fin n ⊕ (δ ⊕ τ)) ℂ).det
    rw [det_one]; exact isUnit_one, fun _ _ _ => rfl⟩
  have j3 := core e₀ h₀ P Y Z hYZ hZY hPE c G hG hGb' hl (blk g 0 0 B) fun z x => by
    change fromBlocks (g (z, x)) 0 0 _ = _
    rw [hg]; rfl
  have j4 := j2.trans j3
  obtain ⟨τ', i7, i8, W, hW, hWb⟩ := finish (κ := κ) (τ := τ) (π := Fin n ⊕ (δ ⊕ τ))
    (ph (1, e₀)) w hw (lift2 c) hl fun k hk => descend j4 k 1 (fun y => by
      rw [hk, rh_ph]; rfl) fun y => rfl
  exact ⟨δ ⊕ δ, τ', inferInstance, inferInstance, i7, i8, lift2 c, W, hW, hWb, fun h => by
    have : Odd e := by
      rcases h with ⟨k, hk⟩; exact ⟨k - 1, by omega⟩
    have := hodd this
    infer_instance, lift2_cl c hcl⟩

end blocks
end Bott

namespace Bott
open Filter Topology Matrix

/-- The sphere `S^0`: the group of invertible matrices is connected. -/
theorem bo_one : Bo 1 := by
  intro ι _ _ w hw
  let a1 : Sp 1 := ⟨fun _ => 1, by simp [dotProduct]⟩
  let a2 : Sp 1 := ⟨fun _ => -1, by simp [dotProduct]⟩
  let A := w a1
  let B := w a2
  let M : Matrix ι ι (Polynomial ℂ) := A.map Polynomial.C + (Polynomial.X : Polynomial ℂ) •
    (B - A).map Polynomial.C
  have hM : ∀ ζ : ℂ, M.det.eval ζ = (A + ζ • (B - A)).det := by
    intro ζ
    have h1 := RingHom.map_det (Polynomial.evalRingHom ζ) M
    rw [Polynomial.coe_evalRingHom] at h1
    rw [h1]
    congr 1
    ext i j
    simp [M]
  have hM0 : M.det ≠ 0 := by
    intro h
    have h1 := hM 0
    rw [h, zero_smul, add_zero, Polynomial.eval_zero] at h1
    exact (hw a1).ne_zero h1.symm
  let S : Set ℂ := {ζ | M.det.eval ζ = 0}
  have hS : S.Countable := (Polynomial.finite_setOf_isRoot hM0).countable
  have hc := hS.isPathConnected_compl_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num)
  obtain ⟨γ, hγ⟩ := hc.joinedIn 0 (by
      change ¬ (M.det.eval 0 = 0); rw [hM, zero_smul, add_zero]; exact (hw a1).ne_zero) 1 (by
      change ¬ (M.det.eval 1 = 0); rw [hM, one_smul, add_sub_cancel]; exact (hw a2).ne_zero)
  let u : ℝ → unitInterval := Set.projIcc 0 1 zero_le_one
  have hu : Continuous u := continuous_projIcc
  have hx0 : Continuous fun x : Ba 1 => x.val 0 := (continuous_apply 0).comp continuous_subtype_val
  refine ⟨Fin 0, Fin 0, inferInstance, inferInstance, inferInstance, inferInstance, 0,
    ⟨fun x => fromBlocks (A + γ (u ((1 - x.val 0) / 2)) • (B - A)) 0 0 1, ?_⟩, fun x => ?_,
    fun a x hx => ?_, fun _ => inferInstance,
    fun a => ⟨Matrix.ext fun i => i.elim0, Matrix.ext fun i => i.elim0⟩⟩
  · refine Continuous.matrix_fromBlocks ?_ continuous_const continuous_const continuous_const
    exact continuous_const.add ((γ.continuous.comp (hu.comp ((continuous_const.sub hx0).div_const 2))).smul continuous_const)
  · change IsUnit (fromBlocks (A + γ (u ((1 - x.val 0) / 2)) • (B - A)) 0 0 1).det
    rw [det_fromBlocks_zero₂₁, det_one, mul_one, isUnit_iff_ne_zero, ← hM]
    exact hγ _
  · change fromBlocks (A + γ (u ((1 - x.val 0) / 2)) • (B - A)) 0 0 1 = _
    have h3 : a.val 0 * a.val 0 = 1 := by simpa [dotProduct] using a.property
    have e2 : (fromBlocks (0 : Matrix (Fin 0) (Fin 0) ℂ) 0 0 (1 : Matrix (Fin 0) (Fin 0) ℂ)) = 1 := by
      ext i j; rcases i with i | i <;> exact i.elim0
    have e3 : ∀ a b : Sp 1, a.val 0 = b.val 0 → a = b := fun a b h => Subtype.ext (by
      funext i; obtain rfl : i = 0 := Fin.ext (by omega); exact h)
    rw [hx]
    simp only [LinearMap.zero_apply]
    rw [e2]
    congr 1
    rcases mul_self_eq_one_iff.1 h3 with h | h
    · have e4 : u ((1 - a.val 0) / 2) = 0 := by rw [h]; simp [u]
      rw [e4, γ.source, zero_smul, add_zero, e3 a a1 h]
    · have e4 : u ((1 - a.val 0) / 2) = 1 := by rw [h]; norm_num [u]
      rw [e4, γ.target, one_smul, add_sub_cancel, e3 a a2 h]

noncomputable def dg (n m : ℕ) : (Fin 2 → ℝ) →ₗ[ℝ] Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ where
  toFun a := fromBlocks (zc (e := 0) a • 1) 0 0 (starRingEnd ℂ (zc (e := 0) a) • 1)
  map_add' a b := by
    simp only [map_add, add_smul, fromBlocks_add, add_zero]
  map_smul' t a := by
    rw [map_smul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.smul_apply, mul_assoc]

lemma dg_cl (n m : ℕ) (a : Fin 2 → ℝ) :
    dg n m a * (dg n m a)ᴴ = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 ∧ (dg n m a)ᴴ * dg n m a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  have h2 : zc (e := 0) a * starRingEnd ℂ (zc (e := 0) a) = ((a ⬝ᵥ a : ℝ) : ℂ) := by
    rw [Complex.mul_conj]
    have h3 : zc (e := 0) a = (a 0 : ℂ) + (a 1 : ℂ) * Complex.I := rfl
    rw [h3, Complex.normSq_apply]
    congr 1
    simp [dotProduct, Fin.sum_univ_succ]
  have h3 : starRingEnd ℂ (zc (e := 0) a) * zc (e := 0) a = ((a ⬝ᵥ a : ℝ) : ℂ) := by rw [mul_comm]; exact h2
  have e : dg n m a = fromBlocks (zc (e := 0) a • 1) 0 0 (starRingEnd ℂ (zc (e := 0) a) • 1) := rfl
  have e1 : (dg n m a)ᴴ = fromBlocks (starRingEnd ℂ (zc (e := 0) a) • 1) 0 0 (zc (e := 0) a • 1) := by
    rw [e, fromBlocks_conjTranspose]
    simp [conjTranspose_smul]
  have e2 : (fromBlocks (((a ⬝ᵥ a : ℝ) : ℂ) • 1) 0 0 (((a ⬝ᵥ a : ℝ) : ℂ) • 1) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) =
      ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
    rw [← fromBlocks_one, fromBlocks_smul, smul_zero, smul_zero]
  rw [e1, e, ← e2, fromBlocks_multiply, fromBlocks_multiply]
  constructor <;> simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, smul_mul_smul_comm,
    Matrix.one_mul, h2, h3]

/-- The circle. -/
theorem bo_two : Bo 2 := by
  intro ι _ _ w hw
  let o : Ba 0 := ⟨0, by simp⟩
  have ho : ∀ x : Ba 0, x = o := fun x => Subtype.ext (Subsingleton.elim _ _)
  have hto : ht o = 1 := by simp [ht, o]
  let k : Circle × Bool → Circle := fun y => if y.2 then y.1 else 1
  have hk : Continuous k := by
    refine continuous_prod_of_discrete_right.2 fun b => ?_
    cases b
    · exact continuous_const
    · exact continuous_id
  let f : C(Circle × Bool, Matrix ι ι ℂ) := ⟨fun y => w (ph (k y, o)) * (w (ph (1, o)))⁻¹,
    (w.continuous.comp ((ph_cont 0).comp (hk.prodMk continuous_const))).matrix_mul
      continuous_const⟩
  have hf : f ∈ Inv _ ι := fun y => by
    change IsUnit (w (ph (k y, o)) * (w (ph (1, o)))⁻¹).det
    rw [det_mul]; exact (hw _).mul (isUnit_nonsing_inv_det _ (hw _))
  have hf1 : ∀ y, k y = 1 → f y = 1 := fun y hy => by
    change w (ph (k y, o)) * (w (ph (1, o)))⁻¹ = 1
    rw [hy, mul_nonsing_inv _ (hw _)]
  obtain ⟨κ, i1, i2, P, g, hP, hg, hj⟩ := thmA false f hf (fun x => hf1 _ (by simp [k]))
    fun z => hf1 _ (by simp [k])
  obtain ⟨n, u0, v0, uv0, vu0⟩ := factor (P false) (hP _)
  obtain ⟨m, u1, v1, uv1, vu1⟩ := factor (P true) (hP _)
  let D0 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := fromBlocks 0 0 0 1
  let D1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ := fromBlocks 1 0 0 0
  let Q : C(Bool, Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) :=
    ⟨fun b => if b then D1 else D0, continuous_of_discreteTopology⟩
  have hQ : ∀ x, Q x * Q x = Q x := by
    intro x; cases x
    · change D0 * D0 = D0; simp [D0, fromBlocks_multiply]
    · change D1 * D1 = D1; simp [D1, fromBlocks_multiply]
  let R : C(Bool, Matrix ((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ℂ) :=
    ⟨fun b => fromBlocks (P b) 0 0 (Q b), continuous_of_discreteTopology⟩
  let Y : C(Bool, Matrix ((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) (Fin n ⊕ Fin m) ℂ) :=
    ⟨fun b => if b then fromRows (fromCols 0 u1) D1 else fromRows (fromCols u0 0) D0,
      continuous_of_discreteTopology⟩
  let Z : C(Bool, Matrix (Fin n ⊕ Fin m) ((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ℂ) :=
    ⟨fun b => if b then fromCols (fromRows 0 v1) D1 else fromCols (fromRows v0 0) D0,
      continuous_of_discreteTopology⟩
  let B : C(Circle × Bool, Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ) :=
    ⟨fun y => nl D0 (Q y.2) y.1, nl_cont continuous_const (Q.continuous.comp continuous_snd)
      continuous_fst⟩
  have hB : B ∈ InvE {false} _ := by
    refine ⟨fun y => ?_, fun z x hx => ?_⟩
    · change IsUnit (lam D0 _ * lam (Q y.2) _).det
      rw [det_mul]
      exact (lam_det _ (hQ false) _ (Circle.coe_ne_zero _)).mul
        (lam_det _ (hQ _) _ (Circle.coe_ne_zero _))
    · obtain rfl : x = false := hx
      exact nl_self _ (hQ false) z
  have j1 := blkpath hj B hB
  have j2 := blkpath (κ := Fin n ⊕ Fin m) j1 1 ⟨fun y => by
    change IsUnit (1 : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℂ).det
    rw [det_one]; exact isUnit_one, fun _ _ _ => rfl⟩
  have j3 := rot {false} false R Y Z (fun x => by
      cases x
      · change fromRows (fromCols u0 0) D0 * fromCols (fromRows v0 0) D0 =
          fromBlocks (P false) 0 0 D0
        rw [← uv0]
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [fromRows_mul_fromCols, fromCols_mul_fromRows, D0, fromBlocks_multiply,
            fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]
      · change fromRows (fromCols 0 u1) D1 * fromCols (fromRows 0 v1) D1 =
          fromBlocks (P true) 0 0 D1
        rw [← uv1]
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [fromRows_mul_fromCols, fromCols_mul_fromRows, D1, fromBlocks_multiply,
            fromCols_mul_fromBlocks, fromBlocks_mul_fromRows]) (fun x => by
      cases x
      · change fromCols (fromRows v0 0) D0 * fromRows (fromCols u0 0) D0 = 1
        rw [fromCols_mul_fromRows]
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [fromRows_mul_fromCols, D0, fromBlocks_multiply, vu0, Matrix.one_apply]
      · change fromCols (fromRows 0 v1) D1 * fromRows (fromCols 0 u1) D1 = 1
        rw [fromCols_mul_fromRows]
        ext i j
        rcases i with i | i <;> rcases j with j | j <;>
          simp [fromRows_mul_fromCols, D1, fromBlocks_multiply, vu1, Matrix.one_apply])
    (fun x hx => by obtain rfl : x = false := hx; rfl)
    (fun x hx => by obtain rfl : x = false := hx; rfl) (blk g 0 0 B) fun z x => by
      change fromBlocks (g (z, x)) 0 0 (nl D0 (Q x) z) =
        nl (fromBlocks (P false) 0 0 D0) (fromBlocks (P x) 0 0 (Q x)) z
      rw [nl_blk, hg]
  obtain ⟨p, hp⟩ := j2.trans j3
  let Ψ : C(Circle × Ba 0, Circle × Bool) := ⟨fun y => (y.1, true), by fun_prop⟩
  have j4 : JoinedIn (InvE (Ed 0) _) _ _ :=
    ⟨p.map (ContinuousMap.continuous_precomp Ψ), fun t => ⟨fun y => (hp t).1 _, fun z x hx => by
      exact absurd hx (by change ¬ (x.val ⬝ᵥ x.val = 1); rw [ho x]; simp [o])⟩⟩
  have hc : ∀ y : Circle × Ba 0, dg n m (ph y).val = nl D0 D1 y.1 := by
    intro y
    change fromBlocks (zc (ph y).val • 1) 0 0 (starRingEnd ℂ (zc (ph y).val) • 1) = _
    rw [zc_ph, ho y.2, hto, Complex.ofReal_one, one_mul, nl, lam_blk, lam_blk, fromBlocks_multiply,
      Circle.coe_inv_eq_conj]
    simp [lam]
  have hc1 : ∀ x, dg n m (ph (1, x)).val = 1 := by
    intro x
    change fromBlocks (zc (ph (1, x)).val • 1) 0 0 (starRingEnd ℂ (zc (ph (1, x)).val) • 1) = _
    rw [zc_ph, ho x, hto]; simp
  have hcu : ∀ a : Sp (0 + 2), IsUnit (dg n m a.val).det := by
    intro a
    obtain ⟨y, rfl⟩ := ph_surj 0 a
    rw [hc]; exact hB.1 (y.1, true)
  obtain ⟨τ', i7, i8, W, hW, hWb⟩ := finish (e := 0) (κ := κ) (τ := Fin 0) (π := Fin n ⊕ Fin m)
    (ph (1, o)) w hw (dg n m) hcu fun k' hk' => by
      let ψ : ((ι ⊕ κ) ⊕ ((Fin n ⊕ Fin m) ⊕ Fin 0)) ⊕ (Fin n ⊕ Fin m) ≃
          ((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n ⊕ Fin m) :=
        ((Equiv.refl _).sumCongr (Equiv.sumEmpty _ _)).sumCongr (Equiv.refl _)
      let F : C(Sp (0 + 2), Matrix (((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n ⊕ Fin m))
          (((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n ⊕ Fin m)) ℂ) :=
        ⟨fun a => (k' a).submatrix ψ.symm ψ.symm, k'.continuous.matrix_submatrix _ _⟩
      have j5 := descend j4 F 1 (fun y => by
        change (k' (ph y)).submatrix ψ.symm ψ.symm =
          fromBlocks (fromBlocks (fromBlocks (w (ph (y.1, o)) * (w (ph (1, o)))⁻¹) 0 0 1) 0 0
            (nl D0 D1 y.1)) 0 0 1
        rw [hk', rh_ph, hc1, inv_one, Matrix.mul_one, hc, ← ho y.2]
        ext i j
        rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
          simp [big, ψ, Matrix.one_apply]) fun y => rfl
      have j6 := mappath j5 (fun h => (⟨fun a => (h a).submatrix ψ ψ,
        h.continuous.matrix_submatrix _ _⟩ : C(Sp (0 + 2), _))) (cont_op _ (by
          have : Continuous fun p : C(Sp (0 + 2), Matrix (((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ⊕
            (Fin n ⊕ Fin m)) (((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n ⊕ Fin m)) ℂ) ×
            Sp (0 + 2) => p.1 p.2 := by fun_prop
          exact this.matrix_submatrix _ _)) (fun h hh a => by
          change IsUnit ((h a).submatrix ψ ψ).det
          rw [det_submatrix_equiv_self]; exact hh a)
      have e1 : (⟨fun a => (F a).submatrix ψ ψ, F.continuous.matrix_submatrix _ _⟩ :
          C(Sp (0 + 2), _)) = k' := by
        ext a i j
        simp [F]
      have e2 : (⟨fun a => ((1 : C(Sp (0 + 2), Matrix (((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ⊕
            (Fin n ⊕ Fin m)) (((ι ⊕ κ) ⊕ (Fin n ⊕ Fin m)) ⊕ (Fin n ⊕ Fin m)) ℂ)) a).submatrix ψ ψ,
            (ContinuousMap.continuous _).matrix_submatrix _ _⟩ : C(Sp (0 + 2), _)) = 1 := by
        ext a : 1
        exact submatrix_one_equiv ψ
      rw [e1, e2] at j6
      exact j6
  exact ⟨Fin n ⊕ Fin m, τ', inferInstance, inferInstance, i7, i8, dg n m, W, hW, hWb,
    fun h => absurd h (by decide), dg_cl n m⟩

theorem bo_all : ∀ e, 1 ≤ e → Bo e := by
  intro e
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro he
    rcases e with _ | _ | _ | e
    · omega
    · exact bo_one
    · exact bo_two
    · exact step (by omega) (ih (e + 1) (by omega) (by omega))

end Bott

namespace Bott
open Filter Topology Matrix

/-- the ball point below a point of the sphere -/
def dn {d : ℕ} (a : Sp (d + 1)) : Ba d := ⟨fun i => a.val i.succ, by
  have h := a.2
  simp only [dotProduct, Fin.sum_univ_succ] at h ⊢
  nlinarith [mul_self_nonneg (a.val 0)]⟩

lemma dn_cont (d : ℕ) : Continuous (dn (d := d)) :=
  Continuous.subtype_mk (f := fun a : Sp (d + 1) => fun i : Fin d => a.val i.succ)
    (continuous_pi fun i => (continuous_apply (A := fun _ => ℝ) i.succ).comp continuous_subtype_val) _

lemma dn_sq {d : ℕ} (a : Sp (d + 1)) : a.val 0 * a.val 0 + (dn a).val ⬝ᵥ (dn a).val = 1 := by
  have h := a.2
  simp only [dotProduct, Fin.sum_univ_succ] at h
  exact h

lemma ht_dn {d : ℕ} (a : Sp (d + 1)) : ht (dn a) = |a.val 0| := by
  rw [ht, ← Real.sqrt_mul_self_eq_abs]
  congr 1
  linarith [dn_sq a]

/-- the point of the sphere over a point of the ball, on the side s = 1 or s = -1 -/
noncomputable def lf {d : ℕ} (s : ℝ) (hs : s * s = 1) (x : Ba d) : Sp (d + 1) :=
  ⟨vecCons (s * ht x) x.val, by
    rw [cons_dotProduct_cons]
    linear_combination (ht x * ht x) * hs + ht_sq x⟩

lemma lf_cont {d : ℕ} (s : ℝ) (hs : s * s = 1) : Continuous (lf (d := d) s hs) :=
  Continuous.subtype_mk (Continuous.matrixVecCons (continuous_const.mul (ht_cont d)) continuous_subtype_val) _

lemma lf_dn {d : ℕ} (s : ℝ) (hs : s * s = 1) (a : Sp (d + 1)) (h : s * |a.val 0| = a.val 0) :
    lf s hs (dn a) = a := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun i => rfl) i
  change s * ht (dn a) = a.val 0
  rw [ht_dn, h]

section glue
variable {σ π δ : Type} [Fintype σ] [DecidableEq σ] [Fintype π] [DecidableEq π] [Fintype δ] [DecidableEq δ]

/-- Two frames on the two half spheres with an extendable transition function give a global frame. -/
lemma frame {d : ℕ} (E : Sp (d + 1) → Matrix σ σ ℂ)
    (Y1 Y2 : C(Ba d, Matrix σ π ℂ)) (Z1 Z2 : C(Ba d, Matrix π σ ℂ))
    (h1 : ∀ x, Y1 x * Z1 x = E (lf 1 (by norm_num) x)) (h1' : ∀ x, Z1 x * Y1 x = 1)
    (h2 : ∀ x, Y2 x * Z2 x = E (lf (-1) (by norm_num) x)) (h2' : ∀ x, Z2 x * Y2 x = 1)
    (W : C(Ba d, Matrix π π ℂ)) (hW : ∀ x, IsUnit (W x).det)
    (hb : ∀ x ∈ Ed d, W x = Z1 x * Y2 x) :
    ∃ (u : Sp (d + 1) → Matrix σ π ℂ) (v : Sp (d + 1) → Matrix π σ ℂ), Continuous u ∧ Continuous v ∧
      (∀ a, u a * v a = E a) ∧ ∀ a, v a * u a = 1 := by
  have c0 : Continuous fun a : Sp (d + 1) => a.val 0 := (continuous_apply 0).comp continuous_subtype_val
  have cW : Continuous fun x => (W x)⁻¹ := cinv W.continuous hW
  have ed : ∀ a : Sp (d + 1), 0 = a.val 0 → dn a ∈ Ed d ∧
      lf 1 (by norm_num) (dn a) = a ∧ lf (-1) (by norm_num) (dn a) = a := by
    intro a h
    refine ⟨?_, lf_dn _ _ _ (by rw [← h]; simp), lf_dn _ _ _ (by rw [← h]; simp)⟩
    have := dn_sq a
    rw [← h] at this
    change (dn a).val ⬝ᵥ (dn a).val = 1
    linarith
  have ey : ∀ a : Sp (d + 1), 0 = a.val 0 → Y2 (dn a) = Y1 (dn a) * W (dn a) := by
    intro a h
    obtain ⟨e1, e2, e3⟩ := ed a h
    have k1 := h1 (dn a)
    have k2 := h2 (dn a)
    rw [e2] at k1
    rw [e3] at k2
    rw [hb _ e1, ← Matrix.mul_assoc, k1, ← k2, Matrix.mul_assoc, h2', Matrix.mul_one]
  have ez : ∀ a : Sp (d + 1), 0 = a.val 0 → W (dn a) * Z2 (dn a) = Z1 (dn a) := by
    intro a h
    obtain ⟨e1, e2, e3⟩ := ed a h
    have k1 := h1 (dn a)
    have k2 := h2 (dn a)
    rw [e2] at k1
    rw [e3] at k2
    rw [hb _ e1, Matrix.mul_assoc, k2, ← k1, ← Matrix.mul_assoc, h1', Matrix.one_mul]
  refine ⟨fun a => if 0 ≤ a.val 0 then Y1 (dn a) else Y2 (dn a) * (W (dn a))⁻¹,
    fun a => if 0 ≤ a.val 0 then Z1 (dn a) else W (dn a) * Z2 (dn a), ?_, ?_, fun a => ?_, fun a => ?_⟩
  · refine Continuous.if_le (Y1.continuous.comp (dn_cont d))
      ((Y2.continuous.comp (dn_cont d)).matrix_mul (cW.comp (dn_cont d))) continuous_const c0 fun a h => ?_
    change Y1 (dn a) = Y2 (dn a) * (W (dn a))⁻¹
    rw [ey a h, Matrix.mul_assoc, mul_nonsing_inv _ (hW _), Matrix.mul_one]
  · refine Continuous.if_le (Z1.continuous.comp (dn_cont d))
      ((W.continuous.comp (dn_cont d)).matrix_mul (Z2.continuous.comp (dn_cont d))) continuous_const c0 fun a h => ?_
    exact (ez a h).symm
  · by_cases h : 0 ≤ a.val 0
    · simp only [if_pos h]
      rw [h1, lf_dn _ _ _ (by rw [abs_of_nonneg h, one_mul])]
    · simp only [if_neg h]
      calc _ = Y2 (dn a) * ((W (dn a))⁻¹ * W (dn a)) * Z2 (dn a) := by simp only [Matrix.mul_assoc]
        _ = _ := by
          rw [nonsing_inv_mul _ (hW _), Matrix.mul_one, h2, lf_dn _ _ _ (by rw [abs_of_neg (not_le.1 h)]; ring)]
  · by_cases h : 0 ≤ a.val 0
    · simp only [if_pos h]
      exact h1' _
    · simp only [if_neg h]
      calc _ = W (dn a) * (Z2 (dn a) * Y2 (dn a)) * (W (dn a))⁻¹ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2', Matrix.mul_one, mul_nonsing_inv _ (hW _)]

/-- the Clifford map on one more variable -/
noncomputable def cg {d : ℕ} (c : (Fin d → ℝ) →ₗ[ℝ] Matrix δ δ ℂ) :
    (Fin (d + 1) → ℝ) →ₗ[ℝ] Matrix (δ ⊕ δ) (δ ⊕ δ) ℂ where
  toFun a := fromBlocks ((a 0 : ℂ) • 1) (c fun i => a i.succ) (c fun i => a i.succ)ᴴ (-((a 0 : ℂ) • 1))
  map_add' a b := by
    have h : (fun i : Fin d => (a + b) i.succ) = (fun i => a i.succ) + fun i => b i.succ := rfl
    rw [h, map_add, fromBlocks_add, conjTranspose_add]
    congr 1
    · simp [add_smul]
    · simp [add_smul, add_comm]
  map_smul' t a := by
    have h : (fun i : Fin d => (t • a) i.succ) = t • (fun i => a i.succ) := rfl
    rw [h, map_smul]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.smul_apply, mul_assoc]

lemma cg_sq {d : ℕ} (c : (Fin d → ℝ) →ₗ[ℝ] Matrix δ δ ℂ)
    (h : ∀ a, c a * (c a)ᴴ = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 ∧ (c a)ᴴ * c a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1) (a : Fin (d + 1) → ℝ) :
    cg c a * cg c a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 := by
  have e : cg c a = fromBlocks ((a 0 : ℂ) • 1) (c fun i => a i.succ) (c fun i => a i.succ)ᴴ (-((a 0 : ℂ) • 1)) := rfl
  have h2 : ((a ⬝ᵥ a : ℝ) : ℂ) = (a 0 : ℂ) * a 0 + (((fun i : Fin d => a i.succ) ⬝ᵥ fun i : Fin d => a i.succ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    simp only [dotProduct, Fin.sum_univ_succ]
  rw [e, fromBlocks_multiply, (h _).1, (h _).2, h2, ← fromBlocks_one, fromBlocks_smul]
  congr 1
  · rw [smul_mul_smul_comm, Matrix.one_mul, add_smul]
  · simp
  · simp
  · rw [neg_mul_neg, smul_mul_smul_comm, Matrix.one_mul, add_smul, add_comm]

lemma crow {Y : Type} [TopologicalSpace Y] {α β γ : Type} {A : Y → Matrix α γ ℂ} {B : Y → Matrix β γ ℂ}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun y => fromRows (A y) (B y) :=
  continuous_matrix fun i j => by
    rcases i with i | i
    · exact hA.matrix_elem i j
    · exact hB.matrix_elem i j

lemma ccol {Y : Type} [TopologicalSpace Y] {α β γ : Type} {A : Y → Matrix γ α ℂ} {B : Y → Matrix γ β ℂ}
    (hA : Continuous A) (hB : Continuous B) : Continuous fun y => fromCols (A y) (B y) :=
  continuous_matrix fun i j => by
    rcases j with j | j
    · exact hA.matrix_elem i j
    · exact hB.matrix_elem i j

/-- frames of the positive eigenbundle of a Clifford map on the two half spheres -/
lemma cframe {d : ℕ} (c : (Fin d → ℝ) →ₗ[ℝ] Matrix δ δ ℂ)
    (h : ∀ a, c a * (c a)ᴴ = ((a ⬝ᵥ a : ℝ) : ℂ) • 1 ∧ (c a)ᴴ * c a = ((a ⬝ᵥ a : ℝ) : ℂ) • 1) :
    ∃ (Y1 Y2 : C(Ba d, Matrix (δ ⊕ δ) δ ℂ)) (Z1 Z2 : C(Ba d, Matrix δ (δ ⊕ δ) ℂ)),
      (∀ x, Y1 x * Z1 x = (1 / 2 : ℂ) • (1 + cg c (lf 1 (by norm_num) x).val)) ∧ (∀ x, Z1 x * Y1 x = 1) ∧
      (∀ x, Y2 x * Z2 x = (1 / 2 : ℂ) • (1 + cg c (lf (-1) (by norm_num) x).val)) ∧ (∀ x, Z2 x * Y2 x = 1) ∧
      ∀ x ∈ Ed d, Z1 x * Y2 x = c x.val := by
  have cc : Continuous fun x : Ba d => c x.val :=
    (LinearMap.continuous_of_finiteDimensional c).comp continuous_subtype_val
  have ch : Continuous fun x : Ba d => (c x.val)ᴴ := cc.matrix_conjTranspose
  have t0 : ∀ x : Ba d, (1 + ht x : ℂ) ≠ 0 := fun x => by
    have : (0 : ℝ) < 1 + ht x := by have := Real.sqrt_nonneg (1 - x.val ⬝ᵥ x.val); unfold ht; linarith
    exact_mod_cast this.ne'
  have ct : Continuous fun x : Ba d => (1 + ht x : ℂ) :=
    continuous_const.add (Complex.continuous_ofReal.comp (ht_cont d))
  have ci : Continuous fun x : Ba d => (1 + ht x : ℂ)⁻¹ := ct.inv₀ t0
  have o : Continuous fun _ : Ba d => (1 : Matrix δ δ ℂ) := continuous_const
  have rr : ∀ x : Ba d, ((x.val ⬝ᵥ x.val : ℝ) : ℂ) = (1 + ht x) * (1 - ht x) := fun x => by
    have := ht_sq x
    have h2 : (x.val ⬝ᵥ x.val : ℝ) = (1 + ht x) * (1 - ht x) := by linarith
    rw [h2]; push_cast; ring
  have e1 : ∀ (s : ℝ) hs (x : Ba d), cg c (lf s hs x).val = fromBlocks (((s * ht x : ℝ) : ℂ) • 1) (c x.val) (c x.val)ᴴ (-(((s * ht x : ℝ) : ℂ) • 1)) :=
    fun _ _ _ => rfl
  refine ⟨⟨fun x => fromRows ((1 + ht x : ℂ) • 1) (c x.val)ᴴ, crow (ct.smul o) ch⟩,
    ⟨fun x => fromRows (c x.val) ((1 + ht x : ℂ) • 1), crow cc (ct.smul o)⟩,
    ⟨fun x => fromCols ((1 / 2 : ℂ) • 1) (((1 / 2 : ℂ) * (1 + ht x : ℂ)⁻¹) • c x.val),
      ccol continuous_const ((continuous_const.mul ci).smul cc)⟩,
    ⟨fun x => fromCols (((1 / 2 : ℂ) * (1 + ht x : ℂ)⁻¹) • (c x.val)ᴴ) ((1 / 2 : ℂ) • 1),
      ccol ((continuous_const.mul ci).smul ch) continuous_const⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change fromRows _ _ * fromCols _ _ = _
    rw [e1, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
    have := t0 x
    congr 1
    · rw [smul_mul_smul_comm, Matrix.one_mul]; push_cast; module
    · rw [smul_mul_smul_comm, Matrix.one_mul, zero_add]; congr 1; field_simp
    · rw [Matrix.mul_smul, Matrix.mul_one, zero_add]
    · rw [Matrix.mul_smul, (h _).2, rr, smul_smul]
      rw [show (1 / 2 : ℂ) * (1 + ht x : ℂ)⁻¹ * ((1 + ht x) * (1 - ht x)) = 1 / 2 * (1 - ht x) by field_simp]
      push_cast; module
  · intro x
    change fromCols _ _ * fromRows _ _ = _
    rw [fromCols_mul_fromRows, smul_mul_smul_comm, Matrix.smul_mul, (h _).1, rr, smul_smul, Matrix.one_mul]
    have := t0 x
    rw [show (1 / 2 : ℂ) * (1 + ht x : ℂ)⁻¹ * ((1 + ht x) * (1 - ht x)) = 1 / 2 * (1 - ht x) by field_simp]
    module
  · intro x
    change fromRows _ _ * fromCols _ _ = _
    rw [e1, fromRows_mul_fromCols, ← fromBlocks_one, fromBlocks_add, fromBlocks_smul]
    have := t0 x
    congr 1
    · rw [Matrix.mul_smul, (h _).1, rr, smul_smul]
      rw [show (1 / 2 : ℂ) * (1 + ht x : ℂ)⁻¹ * ((1 + ht x) * (1 - ht x)) = 1 / 2 * (1 - ht x) by field_simp]
      push_cast; module
    · rw [Matrix.mul_smul, Matrix.mul_one, zero_add]
    · rw [smul_mul_smul_comm, Matrix.one_mul, zero_add]; congr 1; field_simp
    · rw [smul_mul_smul_comm, Matrix.one_mul]; push_cast; module
  · intro x
    change fromCols _ _ * fromRows _ _ = _
    rw [fromCols_mul_fromRows, smul_mul_smul_comm, Matrix.smul_mul, (h _).2, rr, smul_smul, Matrix.one_mul]
    have := t0 x
    rw [show (1 / 2 : ℂ) * (1 + ht x : ℂ)⁻¹ * ((1 + ht x) * (1 - ht x)) = 1 / 2 * (1 - ht x) by field_simp]
    module
  · intro x hx
    change fromCols _ _ * fromRows _ _ = _
    rw [fromCols_mul_fromRows, ht_one x hx]
    simp
    module
end glue
end Bott

namespace Bott
open Filter Topology Matrix

theorem gen (d : ℕ) (hd : 1 ≤ d) (κ : Type) [Fintype κ] [DecidableEq κ]
    (e : Sp (d + 1) → Matrix κ κ ℂ) (ec : Continuous e) (ei : ∀ a, e a * e a = e a) :
    ∃ (n t p : ℕ) (c : (Fin (d + 1) → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ),
      (∀ a, c a * c a = ((dotProduct a a : ℝ) : ℂ) • 1) ∧
      ∃ (u : Sp (d + 1) → Matrix (κ ⊕ (Fin n ⊕ Fin t)) (Fin p) ℂ) (v : Sp (d + 1) → Matrix (Fin p) (κ ⊕ (Fin n ⊕ Fin t)) ℂ),
        Continuous u ∧ Continuous v ∧
        (∀ a, u a * v a = fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℂ) • (1 + c a.val)) 0 0 1)) ∧
        ∀ a, v a * u a = 1 := by
  obtain ⟨n, Y1, Z1, a1, b1⟩ := balltriv (e := d) ⟨fun x => e (lf 1 (by norm_num) x), ec.comp (lf_cont 1 (by norm_num))⟩ fun x => ei _
  obtain ⟨n', Y2, Z2, a2, b2⟩ := balltriv (e := d) ⟨fun x => e (lf (-1) (by norm_num) x), ec.comp (lf_cont (-1) (by norm_num))⟩ fun x => ei _
  replace a1 : ∀ x, Y1 x * Z1 x = e (lf 1 (by norm_num) x) := a1
  replace a2 : ∀ x, Y2 x * Z2 x = e (lf (-1) (by norm_num) x) := a2
  have hE : ∀ x ∈ Ed d, lf 1 (by norm_num) x = lf (-1) (by norm_num) x := by
    intro x hx
    apply Subtype.ext
    change vecCons (1 * ht x) x.val = vecCons (-1 * ht x) x.val
    rw [ht_one x hx]; simp
  let e₀ : Ba d := ⟨Pi.single ⟨0, hd⟩ 1, by simp⟩
  have h₀ : e₀ ∈ Ed d := by change e₀.val ⬝ᵥ e₀.val = 1; simp [e₀]
  obtain rfl : n = n' := by
    have k1 := trace_mul_comm (Y1 e₀) (Z1 e₀)
    have k2 := trace_mul_comm (Y2 e₀) (Z2 e₀)
    rw [a1, b1, trace_one, Fintype.card_fin, hE _ h₀] at k1
    rw [a2, b2, trace_one, Fintype.card_fin] at k2
    exact_mod_cast k1.symm.trans k2
  let j : Sp d → Ba d := fun a => ⟨a.val, a.2.le⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  let w : C(Sp d, Matrix (Fin n) (Fin n) ℂ) := ⟨fun a => Z1 (j a) * Y2 (j a),
    (Z1.continuous.comp hj).matrix_mul (Y2.continuous.comp hj)⟩
  have hw : ∀ a, IsUnit (w a).det := by
    intro a
    have hx : j a ∈ Ed d := a.2
    have h1 : Z1 (j a) * Y2 (j a) * (Z2 (j a) * Y1 (j a)) = 1 := by
      calc _ = Z1 (j a) * (Y2 (j a) * Z2 (j a)) * Y1 (j a) := by simp only [Matrix.mul_assoc]
        _ = (Z1 (j a) * Y1 (j a)) * (Z1 (j a) * Y1 (j a)) := by
          rw [a2, ← hE _ hx, ← a1]; simp only [Matrix.mul_assoc]
        _ = 1 := by rw [b1, Matrix.mul_one]
    have h2 := congrArg det h1
    rw [det_mul, det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  obtain ⟨δ, τ, i3, i4, i5, i6, c, W, hW, hWb, -, hcl⟩ := bo_all d hd (Fin n) w hw
  obtain ⟨C1, C2, D1, D2, f1, f1', f2, f2', f3⟩ := cframe c hcl
  let E : Sp (d + 1) → Matrix (κ ⊕ ((δ ⊕ δ) ⊕ τ)) (κ ⊕ ((δ ⊕ δ) ⊕ τ)) ℂ := fun a =>
    fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℂ) • (1 + cg c a.val)) 0 0 1)
  let tY : C(Ba d, Matrix κ (Fin n) ℂ) → C(Ba d, Matrix (δ ⊕ δ) δ ℂ) →
      C(Ba d, Matrix (κ ⊕ ((δ ⊕ δ) ⊕ τ)) (Fin n ⊕ (δ ⊕ τ)) ℂ) := fun Y C =>
    ⟨fun x => fromBlocks (Y x) 0 0 (fromBlocks (C x) 0 0 1),
      Y.continuous.matrix_fromBlocks continuous_const continuous_const
        (C.continuous.matrix_fromBlocks continuous_const continuous_const continuous_const)⟩
  let tZ : C(Ba d, Matrix (Fin n) κ ℂ) → C(Ba d, Matrix δ (δ ⊕ δ) ℂ) →
      C(Ba d, Matrix (Fin n ⊕ (δ ⊕ τ)) (κ ⊕ ((δ ⊕ δ) ⊕ τ)) ℂ) := fun Y C =>
    ⟨fun x => fromBlocks (Y x) 0 0 (fromBlocks (C x) 0 0 1),
      Y.continuous.matrix_fromBlocks continuous_const continuous_const
        (C.continuous.matrix_fromBlocks continuous_const continuous_const continuous_const)⟩
  have m1 : ∀ Y C Z D x, tY Y C x * tZ Z D x = fromBlocks (Y x * Z x) 0 0 (fromBlocks (C x * D x) 0 0 1) := by
    intro Y C Z D x
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = _
    simp [fromBlocks_multiply]
  have m2 : ∀ Y C Z D x, tZ Z D x * tY Y C x = fromBlocks (Z x * Y x) 0 0 (fromBlocks (D x * C x) 0 0 1) := by
    intro Y C Z D x
    change fromBlocks _ _ _ _ * fromBlocks _ _ _ _ = _
    simp [fromBlocks_multiply]
  obtain ⟨u, v, hu, hv, uv, vu⟩ := frame E (tY Y1 C1) (tY Y2 C2) (tZ Z1 D1) (tZ Z2 D2)
    (fun x => by rw [m1, a1, f1]) (fun x => by rw [m2, b1, f1', fromBlocks_one, fromBlocks_one])
    (fun x => by rw [m1, a2, f2]) (fun x => by rw [m2, b2, f2', fromBlocks_one, fromBlocks_one])
    W hW (fun x hx => by rw [m2, f3 x hx]; exact hWb ⟨x.val, hx⟩ x rfl)
  let α := (Fintype.equivFin (δ ⊕ δ)).symm
  let φ : κ ⊕ (Fin (Fintype.card (δ ⊕ δ)) ⊕ Fin (Fintype.card τ)) ≃ κ ⊕ ((δ ⊕ δ) ⊕ τ) :=
    (Equiv.refl κ).sumCongr (α.sumCongr (Fintype.equivFin τ).symm)
  let ψ := (Fintype.equivFin (Fin n ⊕ (δ ⊕ τ))).symm
  refine ⟨Fintype.card (δ ⊕ δ), Fintype.card τ, Fintype.card (Fin n ⊕ (δ ⊕ τ)),
    { toFun := fun a => (cg c a).submatrix α α
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun t a => by rw [map_smul]; rfl }, fun a => ?_,
    fun a => (u a).submatrix φ ψ, fun a => (v a).submatrix ψ φ, hu.matrix_submatrix _ _,
    hv.matrix_submatrix _ _, fun a => ?_, fun a => ?_⟩
  · change (cg c a).submatrix α α * (cg c a).submatrix α α = _
    rw [submatrix_mul_equiv, cg_sq c hcl]
    ext i j
    simp [Matrix.one_apply]
  · beta_reduce
    rw [submatrix_mul_equiv, uv]
    change (fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℂ) • (1 + cg c a.val)) 0 0 1)).submatrix φ φ =
      fromBlocks (e a) 0 0 (fromBlocks ((1 / 2 : ℂ) • (1 + (cg c a.val).submatrix α α)) 0 0 1)
    ext i j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [φ, Matrix.one_apply]
  · beta_reduce
    rw [submatrix_mul_equiv, vu, submatrix_one_equiv]
end Bott

end OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 :=
  fun N hN κ _ _ e ec ei => OMA.P_wp_osserman_conjecture_R2_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1.Bott.gen (2 * N) (by omega) κ e ec ei
