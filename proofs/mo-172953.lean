import OMAStatements.S_mo_172953
import Mathlib

open OMA.S_mo_172953 Finset

namespace OMA_H_S

lemma sym_rec (a b : ℕ) (α β X : ℂ) :
    rsEuler (a+1) (b+1) α β X = symEuler (a+b+2) α β X * rsEuler a b α β (α*β*X) := by
  unfold rsEuler symEuler
  rw [prod_range_succ' _ (a+1), show a+b+2+1 = (b+2)+(a+1) by ring, prod_range_add _ (b+2) (a+1)]
  have h1 : ∀ i ∈ range (a+1),
      (∏ j ∈ range (b+1+1), (1 - (α ^ (i+1) * β ^ (a+1 - (i+1))) * (α ^ j * β ^ (b+1 - j)) * X))
      = (∏ j ∈ range (b+1), (1 - (α ^ i * β ^ (a - i)) * (α ^ j * β ^ (b - j)) * (α*β*X)))
        * (1 - α ^ (b+2+i) * β ^ (a+b+2 - (b+2+i)) * X) := by
    intro i hi
    have hi' : i ≤ a := by simp at hi; omega
    rw [prod_range_succ]
    congr 1
    · refine prod_congr rfl fun j hj => ?_
      have hj' : j ≤ b := by simp at hj; omega
      rw [show a+1-(i+1) = a-i by omega, show b+1-j = (b-j)+1 by omega]
      ring
    · rw [show a+1-(i+1) = a-i by omega, show b+1-(b+1) = 0 by omega,
        show a+b+2-(b+2+i) = a-i by omega, show b+2+i = (i+1)+(b+1) by omega, pow_add α (i+1) (b+1)]
      ring
  have h2 : (∏ j ∈ range (b+1+1), (1 - (α ^ 0 * β ^ (a+1 - 0)) * (α ^ j * β ^ (b+1 - j)) * X))
      = ∏ j ∈ range (b+2), (1 - α ^ j * β ^ (a+b+2 - j) * X) := by
    refine prod_congr rfl fun j hj => ?_
    have hj' : j ≤ b+1 := by simp at hj; omega
    rw [show a+b+2-j = (a+1)+(b+1-j) by omega, Nat.sub_zero, pow_add β (a+1)]
    ring
  rw [prod_congr rfl h1, prod_mul_distrib, h2]
  ring

lemma tr_rec (a b : ℕ) (α β : ℂ) :
    symPowTrace (a+1) α β * symPowTrace (b+1) α β =
      symPowTrace (a+b+2) α β + α*β*(symPowTrace a α β * symPowTrace b α β) := by
  unfold symPowTrace
  rw [sum_mul_sum, sum_mul_sum, sum_range_succ' _ (a+1), show a+b+2+1 = (b+2)+(a+1) by ring,
    sum_range_add _ (b+2) (a+1)]
  have h1 : ∀ i ∈ range (a+1),
      (∑ j ∈ range (b+1+1), (α ^ (i+1) * β ^ (a+1 - (i+1))) * (α ^ j * β ^ (b+1 - j)))
      = (∑ j ∈ range (b+1), α*β*((α ^ i * β ^ (a - i)) * (α ^ j * β ^ (b - j))))
        + α ^ (b+2+i) * β ^ (a+b+2 - (b+2+i)) := by
    intro i hi
    have hi' : i ≤ a := by simp at hi; omega
    rw [sum_range_succ]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hj' : j ≤ b := by simp at hj; omega
      rw [show a+1-(i+1) = a-i by omega, show b+1-j = (b-j)+1 by omega]
      ring
    · rw [show a+1-(i+1) = a-i by omega, show b+1-(b+1) = 0 by omega,
        show a+b+2-(b+2+i) = a-i by omega, show b+2+i = (i+1)+(b+1) by omega, pow_add α (i+1) (b+1)]
      ring
  have h2 : (∑ j ∈ range (b+1+1), (α ^ 0 * β ^ (a+1 - 0)) * (α ^ j * β ^ (b+1 - j)))
      = ∑ j ∈ range (b+2), α ^ j * β ^ (a+b+2 - j) := by
    refine sum_congr rfl fun j hj => ?_
    have hj' : j ≤ b+1 := by simp at hj; omega
    rw [show a+b+2-j = (a+1)+(b+1-j) by omega, Nat.sub_zero, pow_add β (a+1)]
    ring
  rw [sum_congr rfl h1, sum_add_distrib, h2]
  simp only [mul_sum]
  ring

lemma tr_full (α β : ℂ) (a : ℕ) : ∀ b,
    symPowTrace a α β * symPowTrace b α β =
      ∑ r ∈ range (min a b + 1), (α * β) ^ r * symPowTrace (a + b - 2 * r) α β := by
  induction a with
  | zero => intro b; simp [symPowTrace]
  | succ a ih =>
    intro b
    cases b with
    | zero => simp [symPowTrace]
    | succ b =>
      rw [tr_rec, ih, show min (a+1) (b+1) + 1 = min a b + 1 + 1 by omega, sum_range_succ' _ (min a b + 1),
        mul_sum]
      rw [add_comm]
      congr 1
      · refine sum_congr rfl fun r hr => ?_
        have : r ≤ min a b := by simp at hr; omega
        rw [show a+1+(b+1) - 2*(r+1) = a+b-2*r by omega, pow_succ]
        ring
      · simp [show a+1+(b+1) = a+b+2 by omega]

lemma rs_full (α β : ℂ) (a : ℕ) : ∀ b X,
    rsEuler a b α β X =
      ∏ r ∈ range (min a b + 1), symEuler (a + b - 2 * r) α β ((α * β) ^ r * X) := by
  induction a with
  | zero => intro b X; simp [rsEuler, symEuler]
  | succ a ih =>
    intro b X
    cases b with
    | zero => simp [rsEuler, symEuler]
    | succ b =>
      rw [sym_rec, ih, show min (a+1) (b+1) + 1 = min a b + 1 + 1 by omega, prod_range_succ' _ (min a b + 1),
        mul_comm]
      congr 1
      · refine prod_congr rfl fun r hr => ?_
        have : r ≤ min a b := by simp at hr; omega
        rw [show a+1+(b+1) - 2*(r+1) = a+b-2*r by omega, pow_succ, mul_assoc ((α*β)^r)]
      · simp [show a+1+(b+1) = a+b+2 by omega]

end OMA_H_S

open OMA_H_S in
theorem OMA.solution : type_of% @OMA.S_mo_172953.main := by
  refine ⟨fun a b α β => tr_full α β a b, fun a b α β X => ⟨sym_rec a b α β X, rs_full α β a b X⟩,
    ?_, ?_, ?_, ?_⟩
  · intro α β X h
    constructor
    · rw [tr_full]
      simp [sum_range_succ, h]
    · rw [rs_full]
      simp [prod_range_succ, h]
  · intro m α β X ha hb
    constructor
    · unfold symPowTrace
      refine (norm_sum_le _ _).trans ?_
      simp [ha, hb]
    · intro hX
      unfold symEuler
      rw [prod_ne_zero_iff]
      intro j _ h
      rw [sub_eq_zero] at h
      have := congrArg norm h
      simp [ha, hb] at this
      linarith
  · intro U LRS L5 L3 L1 hU h h3 h1 n3 n1 he s hs
    have : AnalyticAt ℂ (fun z => LRS z / (L3 z * L1 z)) s :=
      (h s hs).div ((h3 s hs).mul (h1 s hs)) (mul_ne_zero (n3 s hs) (n1 s hs))
    refine this.congr ?_
    filter_upwards [hU.mem_nhds hs] with z hz
    rw [he z hz, mul_assoc, mul_div_cancel_right₀ _ (mul_ne_zero (n3 z hz) (n1 z hz))]
  · intro s₀ h
    have hc := h.continuousAt
    have t1 : Filter.Tendsto (fun s : ℂ => (s - s₀) * (s - s₀)⁻¹) (nhdsWithin s₀ {s₀}ᶜ)
        (nhds ((s₀ - s₀) * (s₀ - s₀)⁻¹)) :=
      (((continuous_id.sub continuous_const).continuousAt).mul hc).tendsto.mono_left nhdsWithin_le_nhds
    have t2 : Filter.Tendsto (fun s : ℂ => (s - s₀) * (s - s₀)⁻¹) (nhdsWithin s₀ {s₀}ᶜ) (nhds 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [mul_inv_cancel₀ (sub_ne_zero.2 hz)]
    have := tendsto_nhds_unique t1 t2
    simp at this
