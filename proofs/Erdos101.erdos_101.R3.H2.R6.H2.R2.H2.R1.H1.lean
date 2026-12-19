import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1
import Mathlib

-- Credit: @longvvy
/-!
# Proof of `Erdos101.erdos_101.R3.H2.R6.H2.R2.H2.R1.H1`

Given `p ≠ q` in `ℝ²`, let `v = q - p` and define for `x : ℝ²`:
* `α x = (x.ofLp 0 - p.ofLp 0) * v.ofLp 0 + (x.ofLp 1 - p.ofLp 1) * v.ofLp 1`
* `β x = (x.ofLp 0 - q.ofLp 0) * v.ofLp 0 + (x.ofLp 1 - q.ofLp 1) * v.ofLp 1 = α x - (v 0 ^ 2 + v 1 ^ 2)`
* `γ x = (x.ofLp 0 - p.ofLp 0) * v.ofLp 1 - (x.ofLp 1 - p.ofLp 1) * v.ofLp 0`
Then `γ x = 0 ↔ x ∈ line[ℝ, p, q]`, and `f x = (α x / γ x, β x / γ x)` satisfies:
1. `D.InjOn f` (since `(f x).0 - (f x).1 = (v 0 ^ 2 + v 1 ^ 2) / γ x` recovers `γ x`, hence `α x`, hence `x`).
2. `f x ∈ line[ℝ, f a, f b] ↔ x ∈ line[ℝ, a, b]` for `a, b, x ∈ D` (determinant identity).
3. `(f y).ofLp i = (f x).ofLp i ↔ y ∈ line[ℝ, (if i = 0 then p else q), x]` for `x, y ∈ D`.
-/

namespace Erdos101R3H2R6H1Proof

open EuclideanGeometry
open scoped Classical

private def mk2 (a b : ℝ) : ℝ² :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => if i = 0 then a else b)

@[simp]
private lemma mk2_zero (a b : ℝ) : (mk2 a b).ofLp 0 = a := rfl

@[simp]
private lemma mk2_one (a b : ℝ) : (mk2 a b).ofLp 1 = b := rfl

private lemma det_eq_zero_iff_exists_smul {u v : ℝ²} (hv : v ≠ 0) :
    u.ofLp 0 * v.ofLp 1 - u.ofLp 1 * v.ofLp 0 = 0 ↔ ∃ t : ℝ, t • v = u := by
  constructor
  · intro hdet
    by_cases hv0 : v.ofLp 0 = 0
    · have hv1 : v.ofLp 1 ≠ 0 := by
        intro hv1
        apply hv
        ext i
        fin_cases i <;> simp [hv0, hv1]
      rw [hv0, mul_zero, sub_zero] at hdet
      have hu0 : u.ofLp 0 = 0 := (mul_eq_zero.mp hdet).resolve_right hv1
      refine ⟨u.ofLp 1 / v.ofLp 1, ?_⟩
      ext i
      fin_cases i
      · simp [hv0, hu0]
      · simp [div_mul_cancel₀ _ hv1]
    · refine ⟨u.ofLp 0 / v.ofLp 0, ?_⟩
      ext i
      fin_cases i
      · simp [div_mul_cancel₀ _ hv0]
      · have h1 : u.ofLp 0 / v.ofLp 0 * v.ofLp 1 = u.ofLp 1 := by
          rw [div_mul_eq_mul_div, div_eq_iff hv0]
          linarith
        simpa [PiLp.smul_apply, smul_eq_mul] using h1
  · rintro ⟨t, rfl⟩
    simp only [PiLp.smul_apply, smul_eq_mul]
    ring

private lemma mem_line_iff_exists_smul (a b x : ℝ²) :
    x ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, t • (b - a) = x - a := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [← ht, AffineMap.lineMap_apply_module']
    abel
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    rw [AffineMap.lineMap_apply_module']
    change t • (b - a) + a = x
    rw [ht]
    abel

private lemma mem_line_self_iff (a x : ℝ²) :
    x ∈ line[ℝ, a, a] ↔ x = a := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp [AffineMap.lineMap_same, eq_comm]

private lemma mem_line_iff_det {a b x : ℝ²} (hab : a ≠ b) :
    x ∈ line[ℝ, a, b] ↔
      (x.ofLp 0 - a.ofLp 0) * (b.ofLp 1 - a.ofLp 1) -
      (x.ofLp 1 - a.ofLp 1) * (b.ofLp 0 - a.ofLp 0) = 0 := by
  rw [mem_line_iff_exists_smul]
  have hv : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  simpa [PiLp.sub_apply] using (det_eq_zero_iff_exists_smul (u := x - a) hv).symm

theorem erdos_101_r3_h2_r6_h2_r2_h2_r1_h1 :
    OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H1 := by
  intro p q hpq
  let D : Set ℝ² := {x : ℝ² | x ∉ line[ℝ, p, q]}
  let v0 : ℝ := q.ofLp 0 - p.ofLp 0
  let v1 : ℝ := q.ofLp 1 - p.ofLp 1
  let r2 : ℝ := v0 ^ 2 + v1 ^ 2
  have hr2_pos : 0 < r2 := by
    have hv_ne : v0 ≠ 0 ∨ v1 ≠ 0 := by
      by_contra h
      push Not at h
      apply hpq
      ext i
      fin_cases i
      · exact (sub_eq_zero.mp h.1).symm
      · exact (sub_eq_zero.mp h.2).symm
    rcases hv_ne with h | h
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)
  have hr2_ne : r2 ≠ 0 := hr2_pos.ne'
  let α : ℝ² → ℝ := fun x => (x.ofLp 0 - p.ofLp 0) * v0 + (x.ofLp 1 - p.ofLp 1) * v1
  let β : ℝ² → ℝ := fun x => (x.ofLp 0 - q.ofLp 0) * v0 + (x.ofLp 1 - q.ofLp 1) * v1
  let γ : ℝ² → ℝ := fun x => (x.ofLp 0 - p.ofLp 0) * v1 - (x.ofLp 1 - p.ofLp 1) * v0
  have hβ_eq : ∀ x : ℝ², β x = α x - r2 := fun x => by
    dsimp [α, β, r2, v0, v1]
    ring
  have hγ_ne : ∀ x ∈ D, γ x ≠ 0 := by
    intro x hx
    change x ∉ line[ℝ, p, q] at hx
    rw [mem_line_iff_det hpq] at hx
    exact hx
  let f : ℝ² → ℝ² := fun x => mk2 (α x / γ x) (β x / γ x)
  have hf_diff : ∀ x ∈ D, (f x).ofLp 0 - (f x).ofLp 1 = r2 / γ x := fun x hx => by
    simp only [f, mk2_zero, mk2_one, hβ_eq]
    field_simp [hγ_ne x hx]
    ring
  have hf_inj : D.InjOn f := by
    intro x hx y hy hxy
    have hdiff : (f x).ofLp 0 - (f x).ofLp 1 = (f y).ofLp 0 - (f y).ofLp 1 := by rw [hxy]
    rw [hf_diff x hx, hf_diff y hy] at hdiff
    have hγxy : γ x = γ y := by
      have hne1 : γ x ≠ 0 := hγ_ne x hx
      have hne2 : γ y ≠ 0 := hγ_ne y hy
      field_simp at hdiff
      exact hdiff.symm
    have h0eq : (f x).ofLp 0 = (f y).ofLp 0 := by rw [hxy]
    simp only [f, mk2_zero] at h0eq
    rw [hγxy] at h0eq
    have hαxy : α x = α y := by
      have hne2 : γ y ≠ 0 := hγ_ne y hy
      field_simp at h0eq
      exact h0eq
    ext i
    fin_cases i
    · dsimp [α, γ, v0, v1] at hαxy hγxy
      have hmul : (x.ofLp 0 - y.ofLp 0) * r2 = 0 := by
        dsimp [r2, v0, v1]
        linear_combination v0 * hαxy + v1 * hγxy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr2_ne)
    · dsimp [α, γ, v0, v1] at hαxy hγxy
      have hmul : (x.ofLp 1 - y.ofLp 1) * r2 = 0 := by
        dsimp [r2, v0, v1]
        linear_combination v1 * hαxy - v0 * hγxy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hr2_ne)
  refine ⟨f, hf_inj, ?_, ?_⟩
  · intro a ha b hb x hx
    by_cases hab : a = b
    · subst hab
      rw [mem_line_self_iff, mem_line_self_iff]
      exact ⟨fun h => hf_inj hx ha h, fun h => by rw [h]⟩
    · have hfab : f a ≠ f b := fun h => hab (hf_inj ha hb h)
      rw [mem_line_iff_det hfab, mem_line_iff_det hab]
      have hga := hγ_ne a ha
      have hgb := hγ_ne b hb
      have hgx := hγ_ne x hx
      have hdet_id :
          ((f x).ofLp 0 - (f a).ofLp 0) * ((f b).ofLp 1 - (f a).ofLp 1) -
          ((f x).ofLp 1 - (f a).ofLp 1) * ((f b).ofLp 0 - (f a).ofLp 0) =
          -(r2 ^ 2 * ((x.ofLp 0 - a.ofLp 0) * (b.ofLp 1 - a.ofLp 1) -
            (x.ofLp 1 - a.ofLp 1) * (b.ofLp 0 - a.ofLp 0))) / (γ x * γ a * γ b) := by
        simp only [f, mk2_zero, mk2_one, hβ_eq]
        field_simp [hgx, hga, hgb]
        dsimp [α, γ, r2, v0, v1]
        ring
      rw [hdet_id, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]
      have hden : γ x * γ a * γ b ≠ 0 := mul_ne_zero (mul_ne_zero hgx hga) hgb
      have hr2_sq : r2 ^ 2 ≠ 0 := pow_ne_zero 2 hr2_ne
      simp only [hden, hr2_sq, or_false, false_or]
  · intro i x hx y hy
    have hgx := hγ_ne x hx
    have hgy := hγ_ne y hy
    have hxp : p ≠ x := fun h => hx (by rw [← h]; exact left_mem_affineSpan_pair ℝ p q)
    have hxq : q ≠ x := fun h => hx (by rw [← h]; exact right_mem_affineSpan_pair ℝ p q)
    fin_cases i
    · dsimp
      rw [mem_line_iff_det hxp]
      simp only [f, mk2_zero]
      have hid : α y / γ y - α x / γ x =
          -(r2 * ((y.ofLp 0 - p.ofLp 0) * (x.ofLp 1 - p.ofLp 1) -
            (y.ofLp 1 - p.ofLp 1) * (x.ofLp 0 - p.ofLp 0))) / (γ y * γ x) := by
        field_simp [hgy, hgx]
        dsimp [α, γ, r2, v0, v1]
        ring
      rw [← sub_eq_zero, hid, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]
      have hden : γ y * γ x ≠ 0 := mul_ne_zero hgy hgx
      simp only [hden, hr2_ne, or_false, false_or]
    · dsimp
      rw [mem_line_iff_det hxq]
      simp only [f, mk2_one]
      have hid : β y / γ y - β x / γ x =
          -(r2 * ((y.ofLp 0 - q.ofLp 0) * (x.ofLp 1 - q.ofLp 1) -
            (y.ofLp 1 - q.ofLp 1) * (x.ofLp 0 - q.ofLp 0))) / (γ y * γ x) := by
        field_simp [hgy, hgx]
        dsimp [β, γ, r2, v0, v1]
        ring
      rw [← sub_eq_zero, hid, div_eq_zero_iff, neg_eq_zero, mul_eq_zero]
      have hden : γ y * γ x ≠ 0 := mul_ne_zero hgy hgx
      simp only [hden, hr2_ne, or_false, false_or]

end Erdos101R3H2R6H1Proof

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H1 :=
  Erdos101R3H2R6H1Proof.erdos_101_r3_h2_r6_h2_r2_h2_r1_h1
