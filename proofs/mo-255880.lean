import OMAStatements.S_mo_255880
import Mathlib

open Finset Function Real Fin Fintype
theorem OMA.solution : type_of% @OMA.S_mo_255880.main := by
  intro α _ _ p hp hsum k hk m M hM
  set s : ℝ := (2 : ℝ) ^ (-k / 2) with hs
  have hspos : 0 < s := rpow_pos_of_pos (by norm_num) _
  have hs2 : s ^ 2 = ∑ i, p i ^ 2 := by
    rw [hk, hs, sq, ← rpow_add (by norm_num)]
    congr 1
    ring
  have hMs : 1 ≤ (M : ℝ) * s := by
    have h1 : (2 : ℝ) ^ (k / 2) * s = 1 := by
      rw [hs, ← rpow_add (by norm_num)]
      have : k / 2 + -k / 2 = 0 := by ring
      rw [this, rpow_zero]
    calc (1 : ℝ) = (2 : ℝ) ^ (k / 2) * s := h1.symm
      _ ≤ (M : ℝ) * s := mul_le_mul_of_nonneg_right hM hspos.le
  have hps : ∀ i, p i ≤ s := by
    intro i
    have h1 : p i ^ 2 ≤ ∑ j, p j ^ 2 :=
      single_le_sum (f := fun j => p j ^ 2) (fun j _ => sq_nonneg (p j)) (mem_univ i)
    rw [← hs2] at h1
    by_contra hc
    have hc' : s < p i := lt_of_not_ge hc
    nlinarith [hp i]
  have hexp : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → exp (-x) ≤ 1 - x / 2 := by
    intro x hx0 hx1
    have h1 : exp (-x) * (1 + x) ≤ 1 := by
      have h0 := add_one_le_exp x
      calc exp (-x) * (1 + x) ≤ exp (-x) * exp x :=
            mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
        _ = 1 := by rw [← exp_add]; simp
    have h2 : 1 ≤ (1 - x / 2) * (1 + x) := by nlinarith
    have h3 : 0 < 1 + x := by linarith
    exact le_of_mul_le_mul_right (h1.trans h2) h3
  have hA : ∀ i, p i * exp (-(M : ℝ) * p i) ≤ p i - p i ^ 2 / (2 * s) := by
    intro i
    have hdiv : p i / s ≤ (M : ℝ) * p i := by
      rw [div_le_iff₀ hspos]
      nlinarith [hp i]
    have hx : exp (-(M : ℝ) * p i) ≤ exp (-(p i / s)) :=
      exp_le_exp.mpr (by linarith)
    have hy := hexp (p i / s) (div_nonneg (hp i) hspos.le) ((div_le_one hspos).mpr (hps i))
    calc p i * exp (-(M : ℝ) * p i) ≤ p i * (1 - p i / s / 2) :=
          mul_le_mul_of_nonneg_left (hx.trans hy) (hp i)
      _ = p i - p i ^ 2 / (2 * s) := by ring
  have hS : ∑ i, p i * exp (-(M : ℝ) * p i) ≤ 1 - s / 2 := by
    calc ∑ i, p i * exp (-(M : ℝ) * p i) ≤ ∑ i, (p i - p i ^ 2 / (2 * s)) :=
          sum_le_sum (fun i _ => hA i)
      _ = 1 - (∑ i, p i ^ 2) / (2 * s) := by
          rw [sum_sub_distrib, hsum, ← sum_div]
      _ = 1 - s / 2 := by
          rw [← hs2]
          field_simp
  have h0 : 0 ≤ ∑ i, p i * exp (-(M : ℝ) * p i) :=
    sum_nonneg (fun i _ => mul_nonneg (hp i) (exp_pos _).le)
  have hfin : (∑ i, p i * exp (-(M : ℝ) * p i)) ^ m ≤ exp (-((m : ℝ) * s) / 2) := by
    have h1 : ∑ i, p i * exp (-(M : ℝ) * p i) ≤ exp (-s / 2) := by
      have := add_one_le_exp (-s / 2)
      linarith
    calc (∑ i, p i * exp (-(M : ℝ) * p i)) ^ m ≤ exp (-s / 2) ^ m :=
          pow_le_pow_left₀ h0 h1 m
      _ = exp (-((m : ℝ) * s) / 2) := by
          rw [← exp_nat_mul]
          congr 1
          ring
  refine le_trans ?_ hfin
  rw [Fintype.sum_pow, ← (appendEquiv m M).sum_comp, sum_prod_type]
  apply sum_le_sum
  intro g _
  have hRnn : 0 ≤ ∏ i, (p (g i) * exp (-(M : ℝ) * p (g i))) :=
    prod_nonneg (fun i _ => mul_nonneg (hp _) (exp_pos _).le)
  have hPnn : 0 ≤ ∏ j, p (g j) := prod_nonneg (fun j _ => hp _)
  by_cases hg : Injective g
  · have hterm : ∀ h : Fin M → α,
        (if Injective (appendEquiv m M (g, h)) then
          ∏ j, p (appendEquiv m M (g, h) j) else 0) ≤
        (∏ j, p (g j)) * ∏ j, (if h j ∈ univ.image g then 0 else p (h j)) := by
      intro h
      have hnn : 0 ≤ (∏ j, p (g j)) *
          ∏ j, (if h j ∈ univ.image g then 0 else p (h j)) := by
        refine mul_nonneg hPnn (prod_nonneg (fun j _ => ?_))
        split_ifs
        · exact le_rfl
        · exact hp _
      split_ifs with hinj
      · have hinj' : Injective (append g h) := hinj
        obtain ⟨_, _, hdis⟩ := append_injective_iff.mp hinj'
        have e1 : ∏ j, p (appendEquiv m M (g, h) j) = (∏ j, p (g j)) * ∏ j, p (h j) := by
          show ∏ j, p (append g h j) = _
          rw [prod_univ_add]
          simp only [append_left, append_right]
        have e2 : ∀ j, (if h j ∈ univ.image g then 0 else p (h j)) = p (h j) := by
          intro j
          have hnm : h j ∉ univ.image g := by
            intro hmem
            obtain ⟨i, _, hi⟩ := mem_image.mp hmem
            exact hdis i j hi
          rw [if_neg hnm]
        rw [e1, prod_congr rfl (fun j _ => e2 j)]
      · exact hnn
    have hq : ∑ i, (if i ∈ univ.image g then 0 else p i) = 1 - ∑ j, p (g j) := by
      have h1 : ∀ i, (if i ∈ univ.image g then 0 else p i) =
          p i - (if i ∈ univ.image g then p i else 0) := by
        intro i
        split_ifs <;> ring
      rw [sum_congr rfl (fun i _ => h1 i), sum_sub_distrib, hsum,
        Fintype.sum_ite_mem, sum_image (fun a _ b _ hab => hg hab)]
    have hq0 : 0 ≤ ∑ i, (if i ∈ univ.image g then 0 else p i) := by
      refine sum_nonneg (fun i _ => ?_)
      split_ifs
      · exact le_rfl
      · exact hp _
    have hpow : (∑ i, (if i ∈ univ.image g then 0 else p i)) ^ M ≤
        ∏ j, exp (-(M : ℝ) * p (g j)) := by
      have h1 : ∑ i, (if i ∈ univ.image g then 0 else p i) ≤
          exp (-(∑ j, p (g j))) := by
        rw [hq]
        have := add_one_le_exp (-(∑ j, p (g j)))
        linarith
      calc (∑ i, (if i ∈ univ.image g then 0 else p i)) ^ M
          ≤ exp (-(∑ j, p (g j))) ^ M := pow_le_pow_left₀ hq0 h1 M
        _ = exp (∑ j, -(M : ℝ) * p (g j)) := by
            rw [← exp_nat_mul, ← mul_sum]
            congr 1
            ring
        _ = ∏ j, exp (-(M : ℝ) * p (g j)) := exp_sum _ _
    calc (∑ h : Fin M → α, if Injective (appendEquiv m M (g, h)) then
            ∏ j, p (appendEquiv m M (g, h) j) else 0)
        ≤ ∑ h : Fin M → α,
            (∏ j, p (g j)) * ∏ j, (if h j ∈ univ.image g then 0 else p (h j)) :=
          sum_le_sum (fun h _ => hterm h)
      _ = (∏ j, p (g j)) * (∑ i, (if i ∈ univ.image g then 0 else p i)) ^ M := by
          rw [← mul_sum, Fintype.sum_pow]
      _ ≤ (∏ j, p (g j)) * ∏ j, exp (-(M : ℝ) * p (g j)) :=
          mul_le_mul_of_nonneg_left hpow hPnn
      _ = ∏ i, (p (g i) * exp (-(M : ℝ) * p (g i))) := by
          rw [prod_mul_distrib]
  · have hz : ∀ h : Fin M → α,
        (if Injective (appendEquiv m M (g, h)) then
          ∏ j, p (appendEquiv m M (g, h) j) else 0) = 0 := by
      intro h
      rw [if_neg]
      intro hinj
      have hinj' : Injective (append g h) := hinj
      exact hg (append_injective_iff.mp hinj').1
    rw [sum_congr rfl (fun h _ => hz h), sum_const_zero]
    exact hRnn
