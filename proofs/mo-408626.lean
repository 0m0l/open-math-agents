import OMAStatements.S_mo_408626
import Mathlib

-- Problem: mo-408626
-- Upstream: https://mathoverflow.net/questions/408626
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_408626

namespace OMA.Aux_mo_408626

lemma shells (b s : ℕ → ℝ) (r a : ℝ) (h0 : s 0 = b 0)
    (hs : ∀ n, s (n+1) = b (n+1) - b n)
    (h : HasSum (fun n => b n * r ^ n) a) :
    HasSum (fun n => s n * r ^ n) ((1-r)*a) := by
  apply (hasSum_nat_add_iff' 1).mp
  have ht := ((hasSum_nat_add_iff' 1).mpr h).sub (h.mul_right r)
  simp only [Finset.sum_range_one, pow_zero, mul_one, h0] at ht ⊢
  rw [show (1-r)*a - b 0 = a - b 0 - a*r by ring]
  exact ht.congr_fun fun n => by rw [hs, pow_succ]; ring

lemma splitSum (q X : ℝ) (hq : 0 < q) (hx : |X| < 1) :
    HasSum (fun m => splitShellVol q m * (X / q) ^ m) ((1 - X / q) / (1 - X)) := by
  rw [div_eq_mul_inv (1 - X / q)]
  apply shells (fun n => q ^ n) _ _ _ (by simp [splitShellVol]) (by intro n; rfl)
  exact (hasSum_geometric_of_abs_lt_one hx).congr_fun fun n => by
    rw [← mul_pow, mul_div_cancel₀ _ hq.ne']

lemma unitarySum (q X : ℝ) (hq : 0 < q) (hx : |X| < 1) :
    HasSum (fun m => su3ShellVol q m * (X / q ^ 2) ^ m)
      (((1 - X / q ^ 2) / (1 - X)) * ((1 + X / q) / (1 + X))) := by
  have hg := hasSum_geometric_of_abs_lt_one (r := X^2) (by
    rw [abs_pow]
    nlinarith [abs_nonneg X])
  have ha : 1-X ≠ 0 := by linarith [(abs_lt.mp hx).2]
  have hb : 1+X ≠ 0 := by linarith [(abs_lt.mp hx).1]
  rw [show ((1-X/q^2)/(1-X))*((1+X/q)/(1+X)) =
      (1-X/q^2)*((1-X^2)⁻¹ + (1-X^2)⁻¹*(X/q)) by
        rw [show 1-X^2 = (1-X)*(1+X) by ring]
        field_simp]
  apply shells (su3BallVol q) _ _ _ (by simp [su3ShellVol, su3BallVol]) (by intro n; rfl)
  apply HasSum.even_add_odd
  · apply hg.congr_fun
    intro n
    unfold su3BallVol
    rw [show 2*(2*n) - (2*n)%2 = 2*(2*n) by omega, pow_mul q, ← mul_pow,
      mul_div_cancel₀ _ (pow_ne_zero 2 hq.ne'), pow_mul]
  · apply (hg.mul_right (X/q)).congr_fun
    intro n
    unfold su3BallVol
    rw [show 2*(2*n+1) - (2*n+1)%2 = 2*(2*n)+1 by omega, pow_succ q,
      pow_mul q, pow_succ (X/q^2), div_pow, pow_mul X 2 n]
    field_simp

end OMA.Aux_mo_408626

open OMA.Aux_mo_408626

theorem OMA.solution : type_of% @OMA.S_mo_408626.main := by
  refine ⟨splitSum, unitarySum, ?_, ?_⟩
  · intro K k _ _ _ _ _ Tr Nm h
    choose s hs using h
    rw [← Fintype.card_prod, ← Fintype.card_prod]
    apply Fintype.card_congr
    let t := fun p : K × K => Nm p.1 + Tr p.2
    refine {
      toFun := fun p => (p.1.val.1, p.1.val.2 + s p.2)
      invFun := fun p => (⟨(p.1, p.2 - s (t p)), by
        simp only [map_sub, hs, t]
        abel⟩, t p)
      left_inv := ?_
      right_inv := ?_ }
    · rintro ⟨⟨⟨u,v⟩, hv⟩, y⟩
      change Nm u + Tr v = 0 at hv
      simp [t, map_add, ← add_assoc, hs, hv]
    · intro p
      simp
  · intro ι _ spec h
    apply Finset.prod_congr rfl
    intro i _
    obtain ⟨hq,hx⟩ := h i
    unfold rootShellTerm gkFactor
    cases (spec i).kind
    · exact (splitSum _ _ hq hx).tsum_eq
    · exact (unitarySum _ _ hq hx).tsum_eq
