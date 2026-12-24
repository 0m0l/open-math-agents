import OMAStatements.S_mo_260389
import Mathlib
-- Credit: @pankajarm

open scoped ComplexConjugate

namespace OMA.X279w1B
open OMA.S_mo_260389

theorem partA (q : Space) : q ∈ Set.range cover ↔ q.1 * q.2.1 = q.2.2 ^ 2 := by
  obtain ⟨a, b, c⟩ := q
  constructor
  · rintro ⟨⟨u, v⟩, h⟩
    simp only [cover, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    ring
  · intro h
    simp only at h
    by_cases ha : a = 0
    · subst ha
      have hc : c = 0 := by
        have : c ^ 2 = 0 := by rw [← h]; ring
        exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      subst hc
      obtain ⟨w, hw⟩ := IsAlgClosed.exists_eq_mul_self b
      refine ⟨(0, w), ?_⟩
      simp [cover, hw, sq]
    · obtain ⟨u, hu⟩ := IsAlgClosed.exists_eq_mul_self a
      have u0 : u ≠ 0 := by rintro rfl; simp at hu; exact ha hu
      refine ⟨(u, c / u), ?_⟩
      simp only [cover, Prod.mk.injEq]
      refine ⟨by rw [hu]; ring, ?_, by field_simp⟩
      field_simp
      rw [← h, hu]; ring

theorem partB (p q : Plane) : cover p = cover q ↔ p = q ∨ p = -q := by
  obtain ⟨u1, v1⟩ := p
  obtain ⟨u2, v2⟩ := q
  constructor
  · intro h
    simp only [cover, Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h1 with e1 | e1 <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h2 with e2 | e2
    · left; simp [e1, e2]
    · have : u2 * v2 = 0 := by
        rw [e1, e2] at h3; linear_combination (-1/2 : ℂ) * h3
      rcases mul_eq_zero.mp this with h | h
      · right; simp [e1, e2, h]
      · left; simp [e1, e2, h]
    · have : u2 * v2 = 0 := by
        rw [e1, e2] at h3; linear_combination (-1/2 : ℂ) * h3
      rcases mul_eq_zero.mp this with h | h
      · left; simp [e1, e2, h]
      · right; simp [e1, e2, h]
    · right; simp [e1, e2]
  · rintro (h | h)
    · rw [h]
    · rw [h]; simp [cover]

theorem partC (p : Plane) (hp : p ≠ 0) (ξ : Space) (h : conormal p ξ) : disc ξ = 0 := by
  obtain ⟨u, v⟩ := p
  obtain ⟨a, b, c⟩ := ξ
  simp only [conormal] at h
  obtain ⟨h1, h2⟩ := h
  simp only [disc]
  have e1 : (4 * a * b - c ^ 2) * u = 0 := by
    linear_combination (2 * b) * h1 - c * h2
  have e2 : (4 * a * b - c ^ 2) * v = 0 := by
    linear_combination (2 * a) * h2 - c * h1
  by_contra hd
  apply hp
  have hu : u = 0 := (mul_eq_zero.mp e1).resolve_left hd
  have hv : v = 0 := (mul_eq_zero.mp e2).resolve_left hd
  simp [hu, hv]

theorem partD : disc dc ≠ 0 := by
  simp [disc, dc]

noncomputable def rr (p : Plane) : ℂ := p.1 - conj p.2
noncomputable def ss (z : ℂ) : Plane :=
  (((1/2 : ℝ) : ℂ) * z, -(((1/2 : ℝ) : ℂ) * conj z))
noncomputable def HH (x : ℝ × Plane) : Plane :=
  (((1 - x.1 : ℝ) : ℂ) * x.2.1 + ((x.1 / 2 : ℝ) : ℂ) * (x.2.1 - conj x.2.2),
   ((1 - x.1 : ℝ) : ℂ) * x.2.2 + ((x.1 / 2 : ℝ) : ℂ) * (x.2.2 - conj x.2.1))
noncomputable def JJ (x : ℝ × ℂ) : ℂ := Complex.exp (Complex.I * Real.pi * x.1) * x.2

theorem rr_cont : Continuous rr := by
  unfold rr; fun_prop

theorem ss_cont : Continuous ss := by
  unfold ss; fun_prop

theorem HH_cont : Continuous HH := by
  unfold HH; fun_prop

theorem JJ_cont : Continuous JJ := by
  unfold JJ; fun_prop

theorem normSq_rr (p : Plane) :
    Complex.normSq (rr p) = size p - 2 * (p.1 * p.2).re := by
  obtain ⟨u, v⟩ := p
  simp only [rr, size, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im, Complex.mul_re]
  ring

theorem normSq_rr_le (p : Plane) : Complex.normSq (rr p) ≤ 2 * size p := by
  obtain ⟨u, v⟩ := p
  simp only [rr, size, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (u.re + v.re), sq_nonneg (u.im - v.im)]

theorem rr_HH (t : ℝ) (p : Plane) : rr (HH (t, p)) = rr p := by
  obtain ⟨u, v⟩ := p
  apply Complex.ext <;>
  simp only [rr, HH, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] <;> ring

theorem inside_HH (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (p : Plane) (hp : inside p) :
    inside (HH (t, p)) := by
  obtain ⟨u, v⟩ := p
  obtain ⟨h0, h1⟩ := ht
  simp only [inside] at hp ⊢
  have key : ((HH (t, (u, v))).1 * (HH (t, (u, v))).2).re =
      ((1 - t/2) ^ 2 + (t/2) ^ 2) * (u * v).re - (1 - t/2) * (t/2) * size (u, v) := by
    simp only [HH, size, Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
    ring
  rw [key]
  have hs : 0 ≤ size (u, v) :=
    add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
  have e1 : 0 ≤ (1 - t/2) * (t/2) := by nlinarith
  nlinarith [mul_nonneg e1 hs, sq_nonneg (1 - t/2), sq_nonneg (t/2),
    mul_nonpos_of_nonneg_of_nonpos (add_nonneg (sq_nonneg (1 - t/2)) (sq_nonneg (t/2))) hp]

theorem bigE : ∃ (r : Plane → ℂ) (s : ℂ → Plane) (H : ℝ × Plane → Plane) (J : ℝ × ℂ → ℂ),
      Continuous r ∧ Continuous s ∧ Continuous H ∧ Continuous J ∧
      (∀ z, inside (s z) ∧ r (s z) = z ∧ s (-z) = -s z) ∧
      (∀ p, r (-p) = -r p ∧ H (0,p) = p ∧ H (1,p) = s (r p)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p, inside p →
        inside (H (t,p)) ∧ H (t,-p) = -H (t,p) ∧ r (H (t,p)) = r p ∧
        size p ≤ Complex.normSq (r p) ∧ Complex.normSq (r p) ≤ 2 * size (H (t,p))) ∧
      (∀ z, J (0,z) = z ∧ J (1,z) = -z ∧ ∀ t, ‖J (t,z)‖ = ‖z‖) := by
  refine ⟨rr, ss, HH, JJ, rr_cont, ss_cont, HH_cont, JJ_cont, ?_, ?_, ?_, ?_⟩
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · simp only [inside, ss, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
      nlinarith [sq_nonneg z.re, sq_nonneg z.im]
    · apply Complex.ext <;> simp only [rr, ss, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] <;> ring
    · simp only [ss, Prod.ext_iff, Prod.fst_neg, Prod.snd_neg, map_neg]
      constructor <;> ring
  · intro p
    obtain ⟨u, v⟩ := p
    refine ⟨?_, ?_, ?_⟩
    · simp [rr]; ring
    · simp [HH]
    · refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
        simp only [HH, ss, rr, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] <;> ring
  · intro t ht p hp
    refine ⟨inside_HH t ht p hp, ?_, rr_HH t p, ?_, ?_⟩
    · obtain ⟨u, v⟩ := p
      refine Prod.ext ?_ ?_ <;> apply Complex.ext <;>
        simp only [HH, Prod.fst_neg, Prod.snd_neg, map_neg, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] <;> ring
    · rw [normSq_rr]
      simp only [inside] at hp
      linarith
    · rw [← rr_HH t p]
      exact normSq_rr_le _
  · intro z
    refine ⟨?_, ?_, ?_⟩
    · simp [JJ]
    · simp [JJ, mul_comm Complex.I, Complex.exp_pi_mul_I]
    · intro t
      simp only [JJ, norm_mul]
      have : ‖Complex.exp (Complex.I * Real.pi * t)‖ = 1 := by
        rw [Complex.norm_exp]
        simp
      rw [this, one_mul]

end OMA.X279w1B

theorem OMA.solution : type_of% @OMA.S_mo_260389.main :=
  ⟨OMA.X279w1B.partA, OMA.X279w1B.partB, OMA.X279w1B.partC, OMA.X279w1B.partD,
    OMA.X279w1B.bigE⟩
