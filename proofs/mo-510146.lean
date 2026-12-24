import OMAStatements.S_mo_510146
import Mathlib
namespace Work
open OMA.S_mo_510146 Real
lemma phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, Complex.ofReal_add, add_mul, Complex.exp_add]
lemma phase_ne (a : ℝ) : phase a ≠ 0 := Complex.exp_ne_zero _
lemma phase_one (a : ℝ) : phase a = 1 ↔ ∃ k : ℤ, a = k*(2*π) := by
  rw [phase, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k, ?_⟩
    have hi := congrArg Complex.im hk
    simpa using hi
  · rintro ⟨k,rfl⟩
    refine ⟨k, ?_⟩
    push_cast
    ring
lemma euler_shift (θ φ ψ t : ℝ) :
    euler θ φ (ψ+t) = ((euler θ φ ψ).1 * phase (t/2), (euler θ φ ψ).2 * phase (t/2)) := by
  simp only [euler]
  rw [show (ψ+t+φ)/2 = (ψ+φ)/2+t/2 by ring,
    show (ψ+t-φ)/2 = (ψ-φ)/2+t/2 by ring, phase_add, phase_add]
  simp only [mul_assoc]
lemma euler_nonzero (θ φ ψ : ℝ) : (euler θ φ ψ).1 ≠ 0 ∨ (euler θ φ ψ).2 ≠ 0 := by
  by_cases h : cos (θ/2) = 0
  · right
    have hs : sin (θ/2) ≠ 0 := by
      have := sin_sq_add_cos_sq (θ/2)
      intro hh
      simp [h, hh] at this
    exact mul_ne_zero (by exact_mod_cast hs) (phase_ne _)
  · left
    exact mul_ne_zero (by exact_mod_cast h) (phase_ne _)
lemma euler_period (θ φ ψ t : ℝ) : euler θ φ (ψ+t) = euler θ φ ψ ↔ phase (t/2) = 1 := by
  rw [euler_shift]
  constructor
  · intro h
    rcases euler_nonzero θ φ ψ with hn | hn
    · have hh := congrArg Prod.fst h
      exact (mul_left_cancel₀ hn) (hh.trans (mul_one _).symm)
    · have hh := congrArg Prod.snd h
      exact (mul_left_cancel₀ hn) (hh.trans (mul_one _).symm)
  · intro h
    simp [h]
end Work
open OMA.S_mo_510146 Real Work
theorem OMA.solution : type_of% @OMA.S_mo_510146.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro θ φ ψ t
    constructor
    · rw [euler_period, phase_one]
      constructor <;> rintro ⟨k,hk⟩ <;> refine ⟨k, ?_⟩ <;> linarith
    · rw [euler_shift]
      have hp : phase ((2*π)/2) = -1 := by
        simp [phase, Complex.exp_pi_mul_I]
      rw [hp]
      apply Prod.ext <;> simp
  · intro u ψ t hu
    rw [phase_add, ← mul_assoc]
    have hn : ((u/2 : ℝ) : ℂ) * phase ψ ≠ 0 := mul_ne_zero (by
      have : (u/2 : ℝ) ≠ 0 := ne_of_gt (by positivity)
      exact_mod_cast this) (phase_ne _)
    rw [← phase_one]
    exact ⟨fun h => mul_left_cancel₀ hn (h.trans (mul_one _).symm), fun h => by rw [h, mul_one]⟩
  · intro u ψ du dψ
    have h := sin_sq_add_cos_sq ψ
    calc
      _ = (du^2 + u^2*dψ^2) * (sin ψ ^ 2 + cos ψ ^ 2) / 4 := by ring
      _ = _ := by rw [h]; ring
  · rintro ⟨a,b⟩ ⟨c,d⟩
    simp only [invMap, Prod.mk.injEq, Prod.fst, Prod.snd, Prod.neg_mk]
    constructor
    · rintro ⟨ha, hab, hb⟩
      rcases (sq_eq_sq_iff_eq_or_eq_neg).mp ha with ha | ha <;>
        rcases (sq_eq_sq_iff_eq_or_eq_neg).mp hb with hb | hb
      · exact Or.inl ⟨ha,hb⟩
      · subst a; subst b
        have hz : c*d = 0 := by linear_combination -hab / 2
        rcases mul_eq_zero.mp hz with hc | hd
        · exact Or.inr ⟨by simp [hc], rfl⟩
        · exact Or.inl ⟨rfl, by simp [hd]⟩
      · subst a; subst b
        have hz : c*d = 0 := by linear_combination -hab / 2
        rcases mul_eq_zero.mp hz with hc | hd
        · exact Or.inl ⟨by simp [hc], rfl⟩
        · exact Or.inr ⟨rfl, by simp [hd]⟩
      · exact Or.inr ⟨ha,hb⟩
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩) <;> simp
