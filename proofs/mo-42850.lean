import OMAStatements.S_mo_42850
import Mathlib

/-!
# Disproof for MathOverflow 42850

Shows that existence of a `critical` path does not imply uniqueness of the `minimax` solution in
`OMA.S_mo_42850.main`, using `n = 2` with three parallel horizontal unit segments
`E_i = [(0, i), (1, i)]` (`i = 0, 1, 2`): every path between these segments has all edge lengths
at least `1`, so both `p₀(i) = (0, i)` and `p₁(i) = (1, i)` with `t = 1` achieve `minimax`,
while `(p₀, 1)` is `critical`.
-/

namespace OMA.P_mo_42850

end OMA.P_mo_42850

open OMA.S_mo_42850

/-- Disproves `OMA.S_mo_42850.main` using three parallel non-degenerate horizontal segments. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_42850.main) := by
  intro hmain
  let pt : ℝ → ℝ → Plane := fun x y => WithLp.toLp 2 ![x, y]
  let left : Fin 3 → Plane := fun i => pt 0 (i.1 : ℝ)
  let right : Fin 3 → Plane := fun i => pt 1 (i.1 : ℝ)
  have hnondeg : ∀ i : Fin 3, i ≠ 0 → i ≠ Fin.last 2 → left i ≠ right i := by
    intro i _ _ heq
    have h0 := congr_arg (fun v : Plane => v 0) heq
    simp [left, right, pt] at h0
  have hiff := hmain 2 (by omega) left right hnondeg
  have hcoord1_eq : ∀ {s : ℝ} {i : Fin 3} {v : Plane},
      v = (1 - s) • left i + s • right i → v 1 = (i.1 : ℝ) := by
    intro s i v hv
    have h1 := congr_arg (fun w : Plane => w 1) hv
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, left, right, pt,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have hge1 : ∀ other, fits left right other → ∀ i : Fin 2, 1 ≤ edgeLength other i := by
    intro other hfits i
    obtain ⟨s0, _, h0⟩ := hfits i.castSucc
    obtain ⟨s1, _, h1⟩ := hfits i.succ
    have hc0 : other i.castSucc 1 = (i.castSucc.1 : ℝ) := hcoord1_eq h0
    have hc1 : other i.succ 1 = (i.succ.1 : ℝ) := hcoord1_eq h1
    have hle := PiLp.norm_apply_le (other i.castSucc - other i.succ) 1
    rw [← dist_eq_norm] at hle
    change ‖other i.castSucc 1 - other i.succ 1‖ ≤ edgeLength other i at hle
    rw [hc0, hc1, Fin.val_castSucc, Fin.val_succ, Real.norm_eq_abs] at hle
    have habs : |(i.1 : ℝ) - ((i.1 : ℝ) + 1)| = 1 := by
      have : (i.1 : ℝ) - ((i.1 : ℝ) + 1) = -1 := by ring
      rw [this, abs_neg, abs_one]
    push_cast at hle
    linarith
  have hp0_fits : fits left right left := fun i => ⟨0, by norm_num, by simp⟩
  have hp1_fits : fits left right right := fun i => ⟨1, by norm_num, by simp⟩
  have hp0_len : ∀ i : Fin 2, edgeLength left i = 1 := by
    intro i
    fin_cases i <;>
    · rw [edgeLength, EuclideanSpace.dist_eq]
      simp [left, pt, Real.dist_eq]
      try norm_num
  have hp1_len : ∀ i : Fin 2, edgeLength right i = 1 := by
    intro i
    fin_cases i <;>
    · rw [edgeLength, EuclideanSpace.dist_eq]
      simp [right, pt, Real.dist_eq]
      try norm_num
  have hcrit : critical left right left 1 := by
    refine ⟨hp0_fits, hp0_len, fun other hbd i => ?_⟩
    exact le_antisymm (hbd.2 i) (hge1 other hbd.1 i)
  have hmin0 : minimax left right (left, 1) := by
    refine ⟨⟨hp0_fits, fun i => (hp0_len i).le⟩, fun p t hbd => ?_⟩
    exact le_trans (hge1 p hbd.1 0) (hbd.2 0)
  have hmin1 : minimax left right (right, 1) := by
    refine ⟨⟨hp1_fits, fun i => (hp1_len i).le⟩, fun p t hbd => ?_⟩
    exact le_trans (hge1 p hbd.1 0) (hbd.2 0)
  obtain ⟨q, _, huniq⟩ := hiff.mpr ⟨left, 1, hcrit⟩
  have heq : (left, (1 : ℝ)) = (right, (1 : ℝ)) :=
    (huniq (left, 1) hmin0).trans (huniq (right, 1) hmin1).symm
  have h0 : left 0 0 = right 0 0 := congr_arg (fun x => x.1 0 0) heq
  simp [left, right, pt] at h0
