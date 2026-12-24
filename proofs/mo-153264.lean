import OMAStatements.S_mo_153264
import Mathlib

-- Problem: mo-153264
-- Upstream: https://mathoverflow.net/questions/153264
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA
open OMA.S_mo_153264 Module

variable {G : Type} [Group G] [Fintype G] [DecidableEq G]

theorem w_ne (o : Twist G) (a b c : G) : o.w a b c ≠ 0 := by
  intro h; have := o.unit a b c; rw [h, norm_zero] at this; exact zero_ne_one this

theorem w1 (o : Twist G) (a b : G) : o.w 1 a b = 1 := (o.norm a b).1
theorem w2 (o : Twist G) (a b : G) : o.w a 1 b = 1 := (o.norm a b).2.1
theorem w3 (o : Twist G) (a b : G) : o.w a b 1 = 1 := (o.norm a b).2.2

theorem theta_ne (o : Twist G) (g x y : G) : theta o g x y ≠ 0 := by
  unfold theta; exact div_ne_zero (mul_ne_zero (w_ne o _ _ _) (w_ne o _ _ _)) (w_ne o _ _ _)

theorem theta_one_l (o : Twist G) (g y : G) : theta o g 1 y = 1 := by
  unfold theta; simp [w1, w2, w3, conjBy]

theorem theta_one_r (o : Twist G) (g x : G) : theta o g x 1 = 1 := by
  unfold theta; simp [w1, w2, w3, conjBy]

theorem gamma_one (o : Twist G) (a b : G) : gamma o 1 a b = 1 := by
  unfold gamma; simp [w1, w2, w3, conjBy]

theorem conj_inj (a b x : G) : conjBy a x = conjBy b x ↔ a = b := by
  unfold conjBy; simp

variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem d1 {o : Twist G} {D : Act G V} (hD : DPR o D) (g h y : G) :
    D g 1 * D h y = if h = g then D g y else 0 := by
  rw [hD.2]; simp [conjBy, theta_one_l]

theorem d1' {o : Twist G} {D : Act G V} (hD : DPR o D) (g h y : G) (w : V) :
    D g 1 (D h y w) = if h = g then D g y w else 0 := by
  have := congrArg (fun f => f w) (d1 hD g h y)
  rw [show D g 1 (D h y w) = (D g 1 * D h y) w from rfl, this]
  split_ifs <;> rfl

theorem d3 {o : Twist G} {D : Act G V} (hD : DPR o D) (g x : G) :
    D g 1 * move D x = D g x := by
  unfold move; rw [Finset.mul_sum]; simp [d1 hD]

theorem sec_move {o : Twist G} {D : Act G V} (hD : DPR o D) (g x : G) (w : V) :
    sector D g (move D x w) = D g x w := by
  have := congrArg (fun f => f w) (d3 hD g x)
  exact this

theorem mv_apply (D : Act G V) (x : G) (w : V) : move D x w = ∑ g, D g x w := by
  unfold move; exact LinearMap.sum_apply _ _ _

theorem d6 {o : Twist G} {D : Act G V} (hD : DPR o D) (g x y : G) :
    D g x * move D y = theta o g x y • D g (x*y) := by
  unfold move; rw [Finset.mul_sum]; simp [hD.2]

theorem d7 {o : Twist G} {D : Act G V} (hD : DPR o D) (g x y : G) :
    move D x * D (conjBy g x) y = theta o g x y • D g (x*y) := by
  unfold move; rw [Finset.sum_mul]; simp [hD.2, conj_inj]

theorem mv_inv {o : Twist G} {D : Act G V} (hD : DPR o D) (x : G) :
    move D x * (∑ g, (theta o g x x⁻¹)⁻¹ • D (conjBy g x) x⁻¹) = 1 := by
  rw [Finset.mul_sum]
  simp only [mul_smul_comm, d7 hD, smul_smul, inv_mul_cancel₀ (theta_ne o _ _ _), one_smul,
    mul_inv_cancel]
  exact hD.1

end OMA

open OMA.S_mo_153264 OMA in
theorem OMA.solution : type_of% @OMA.S_mo_153264.main := by
  intro K _ _ _ w A B C _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · intro D hD
    refine ⟨⟨hD.1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro g h; simp only [sector]; rw [d1 hD]
    · simp only [move]; exact hD.1
    · intro x
      have hs : Function.Surjective (move D x) := by
        intro v
        refine ⟨(∑ g, (theta w g x x⁻¹)⁻¹ • D (conjBy g x) x⁻¹) v, ?_⟩
        have := congrArg (fun f => f v) (mv_inv hD x)
        exact this
      exact ⟨LinearMap.injective_iff_surjective.mpr hs, hs⟩
    · intro g x; simp only [sector]; rw [d3 hD, d7 hD]; simp [theta_one_r]
    · intro g x y; simp only [sector]; rw [d3 hD, d6 hD, d3 hD]
    · funext g x; simp only [assemble, sector]; exact d3 hD g x
  · intro P T hB
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
    have key : ∀ x h, T x * P h = P (x*h*x⁻¹) * T x := by
      intro x h
      have := h5 (x*h*x⁻¹) x
      rw [show conjBy (x*h*x⁻¹) x = h by simp [conjBy, mul_assoc]] at this
      exact this.symm
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [assemble, h3, mul_one]; exact h1
    · intro g x h y; simp only [assemble]
      have e : P g * T x * (P h * T y) = P g * P (x*h*x⁻¹) * T x * T y := by
        calc P g * T x * (P h * T y) = P g * (T x * P h) * T y := by simp only [mul_assoc]
          _ = _ := by rw [key]; simp only [mul_assoc]
      rw [e, h2]
      by_cases hc : h = conjBy g x
      · have : x*h*x⁻¹ = g := by subst hc; simp [conjBy, mul_assoc]
        rw [if_pos this, if_pos hc, h6]
      · have : x*h*x⁻¹ ≠ g := by
          intro e2; apply hc; rw [← e2]; simp [conjBy, mul_assoc]
        rw [if_neg this, if_neg hc]; simp
    · funext g; simp [sector, assemble, h3]
    · funext x; simp only [move, assemble]; rw [← Finset.sum_mul, h1, one_mul]
  · intro D E H hD hE hH L
    constructor
    · intro hF
      refine ⟨fun g u v => ?_, fun x u v => ?_⟩
      · simpa [sector, gamma_one] using hF g 1 u v
      · rw [mv_apply]; simp only [sec_move hD, sec_move hE]
        exact Finset.sum_congr rfl (fun g _ => hF g x u v)
    · rintro ⟨hO1, hO2⟩ g x u v
      have e1 : H g x (L u v) = H g 1 (move H x (L u v)) := (sec_move hH g x _).symm
      rw [e1, hO2]
      simp only [sec_move hD, sec_move hE, map_sum, map_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_eq_single g]
      · congr 1
        rw [show H g 1 _ = sector H g _ from rfl, hO1, Finset.sum_eq_single a]
        · simp [sector, d1' hD, d1' hE]
        · intro b _ hb; simp [sector, d1' hD, Ne.symm hb]
        · simp
      · intro g' _ hg
        rw [show H g 1 _ = sector H g _ from rfl, hO1]
        rw [Finset.sum_eq_zero (fun b _ => ?_), smul_zero]
        simp only [sector, d1' hD, d1' hE]
        split_ifs <;> simp_all
      · simp
