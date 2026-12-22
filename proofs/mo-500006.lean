import OMAStatements.S_mo_500006
import Mathlib

namespace W208D

noncomputable def D (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  if p 0 ^ 2 + p 1 ^ 2 = 0 then WithLp.toLp 2 ![1, 0, 0]
  else WithLp.toLp 2 ![-p 1 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2), p 0 / Real.sqrt (p 0 ^ 2 + p 1 ^ 2), 0]

theorem z2 (a b : ℝ) (h : a ^ 2 + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

theorem ext3 {p q : EuclideanSpace ℝ (Fin 3)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) :
    p = q := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem nsq (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [sq_abs]

theorem Dprops (p : EuclideanSpace ℝ (Fin 3)) :
    D p 2 = 0 ∧ p 0 * D p 0 + p 1 * D p 1 = 0 ∧ D p 0 ^ 2 + D p 1 ^ 2 = 1 := by
  unfold D
  split_ifs with h
  · have h0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    have h1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
    simp [h0, h1]
  · have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
    have hs := Real.sq_sqrt hpos.le
    have hs0 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
    refine ⟨by simp, ?_, ?_⟩
    · field_simp; ring
    · rw [div_pow, div_pow, hs]; field_simp; ring

theorem Dnp (p : EuclideanSpace ℝ (Fin 3)) (h : p 0 ^ 2 + p 1 ^ 2 ≠ 0) :
    D p 0 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = - p 1 ∧ D p 1 * Real.sqrt (p 0 ^ 2 + p 1 ^ 2) = p 0 := by
  have hpos : 0 < p 0 ^ 2 + p 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
  have hs0 : Real.sqrt (p 0 ^ 2 + p 1 ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  unfold D; rw [if_neg h]
  simp only [Fin.isValue, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> field_simp

theorem Dp (p : EuclideanSpace ℝ (Fin 3)) (h : p 0 ^ 2 + p 1 ^ 2 = 0) : D p 0 = 1 := by
  unfold D; rw [if_pos h]; simp

theorem seg {p y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ segment ℝ p (p + D p)) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ ∀ i, y i = p i + θ * D p i := by
  rw [segment_eq_image'] at hy
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := hy
  exact ⟨θ, h0, h1, fun i => by simp⟩

theorem ny {p y : EuclideanSpace ℝ (Fin 3)} (hp : ‖p‖ = 1) (θ : ℝ) (hy : ∀ i, y i = p i + θ * D p i) :
    ‖y‖ ^ 2 = 1 + θ ^ 2 := by
  obtain ⟨h2, hi, hn⟩ := Dprops p
  have := nsq p
  rw [nsq, hy 0, hy 1, hy 2, h2]
  rw [hp] at this
  linear_combination -this + (2 * θ) * hi + θ ^ 2 * hn

end W208D

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500006.main) := by
  intro H
  obtain ⟨p, hp, hdp⟩ := H W208D.D
    (fun p _ => by
      obtain ⟨h2, _, hn⟩ := W208D.Dprops p
      have := W208D.nsq (W208D.D p)
      rw [h2, hn] at this
      nlinarith [norm_nonneg (W208D.D p)])
    (fun p hp y hy hy1 => by
      rw [mem_sphere_zero_iff_norm] at hp
      obtain ⟨θ, h0, h1, hyc⟩ := W208D.seg hy
      have e := W208D.ny hp θ hyc
      rw [hy1] at e
      have : θ = 0 := by
        have : θ * θ = 0 := by linear_combination -e
        exact mul_self_eq_zero.mp this
      ext i; rw [hyc i, this]; ring)
    (fun p hp q hq hpq => by
      rw [mem_sphere_zero_iff_norm] at hp hq
      rw [Set.disjoint_left]
      intro y hy1 hy2
      obtain ⟨θ, h0, h1, hyc⟩ := W208D.seg hy1
      obtain ⟨σ, g0, g1, hyd⟩ := W208D.seg hy2
      have e1 := W208D.ny hp θ hyc
      have e2 := W208D.ny hq σ hyd
      have hts : θ = σ := by
        have hm : (θ - σ) * (θ + σ) = 0 := by linear_combination e2 - e1
        rcases mul_eq_zero.mp hm with h | h
        · linarith
        · linarith
      subst hts
      obtain ⟨p2, _, _⟩ := W208D.Dprops p
      obtain ⟨q2, _, _⟩ := W208D.Dprops q
      have z : p 2 = q 2 := by have := (hyc 2).symm.trans (hyd 2); rw [p2, q2] at this; linarith
      have np := W208D.nsq p
      have nq := W208D.nsq q
      rw [hp] at np; rw [hq] at nq
      have hr : p 0 ^ 2 + p 1 ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by rw [z] at np; linarith
      apply hpq
      by_cases hpole : p 0 ^ 2 + p 1 ^ 2 = 0
      · obtain ⟨a0, a1⟩ := W208D.z2 _ _ hpole
        obtain ⟨b0, b1⟩ := W208D.z2 _ _ (hr ▸ hpole)
        exact W208D.ext3 (by rw [a0, b0]) (by rw [a1, b1]) z
      · have hq' : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by rw [← hr]; exact hpole
        obtain ⟨u0, u1⟩ := W208D.Dnp p hpole
        obtain ⟨v0, v1⟩ := W208D.Dnp q hq'
        rw [← hr] at v0 v1
        set r := Real.sqrt (p 0 ^ 2 + p 1 ^ 2) with hrdef
        have hrpos : 0 < r := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hpole))
        have c0 := (hyc 0).symm.trans (hyd 0)
        have c1 := (hyc 1).symm.trans (hyd 1)
        -- multiply by r
        have d0 : r * (p 0 - q 0) = θ * (p 1 - q 1) := by
          have := congrArg (· * r) c0; simp only at this; linear_combination this - θ * u0 + θ * v0
        have d1 : r * (p 1 - q 1) = - θ * (p 0 - q 0) := by
          have := congrArg (· * r) c1; simp only at this; linear_combination this - θ * u1 + θ * v1
        have k0 : p 0 - q 0 = 0 := by
          have : (r ^ 2 + θ ^ 2) * (p 0 - q 0) = 0 := by linear_combination r * d0 + θ * d1
          rcases mul_eq_zero.mp this with h | h
          · exact absurd h (add_pos_of_pos_of_nonneg (pow_pos hrpos 2) (sq_nonneg θ)).ne'
          · exact h
        have k1 : p 1 - q 1 = 0 := by
          have : r * (p 1 - q 1) = 0 := by rw [d1, k0]; ring
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact h
        exact W208D.ext3 (by linarith) (by linarith) z)
  have := (W208D.Dprops p).1
  have h2 : p 2 = 0 := by rw [← this, hdp]
  by_cases hpole : p 0 ^ 2 + p 1 ^ 2 = 0
  · have a0 := (W208D.z2 _ _ hpole).1
    have := W208D.Dp p hpole
    rw [hdp, a0] at this; norm_num at this
  · obtain ⟨_, hi, _⟩ := W208D.Dprops p
    rw [hdp] at hi
    exact hpole (by linarith)
