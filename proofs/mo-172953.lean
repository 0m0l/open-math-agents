import OMAStatements.S_mo_172953
import Mathlib

open Finset BigOperators
open OMA.S_mo_172953

private lemma mul_sub_symPowTrace (m : ℕ) (α β : ℂ) :
    (α - β) * symPowTrace m α β = α ^ (m + 1) - β ^ (m + 1) := by
  unfold symPowTrace
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
    have hsplit : ∑ j ∈ range (m + 1), α ^ j * β ^ (m + 1 - j) =
        β * ∑ j ∈ range (m + 1), α ^ j * β ^ (m - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show m + 1 - j = (m - j) + 1 by have := mem_range.mp hj; omega, pow_succ]; ring
    rw [hsplit, mul_add, show (α - β) * (β * ∑ j ∈ range (m + 1), α ^ j * β ^ (m - j)) =
      β * ((α - β) * ∑ j ∈ range (m + 1), α ^ j * β ^ (m - j)) by ring, ih]
    ring

private lemma clebsch_gordan (a b : ℕ) (α β : ℂ) :
    symPowTrace a α β * symPowTrace b α β =
      ∑ r ∈ range (min a b + 1), (α * β) ^ r * symPowTrace (a + b - 2 * r) α β := by
  by_cases hab : α = β
  · subst hab
    have hval : ∀ m : ℕ, symPowTrace m α α = ((m : ℂ) + 1) * α ^ m := fun m ↦ by
      unfold symPowTrace
      have : ∀ j ∈ range (m + 1), α ^ j * α ^ (m - j) = α ^ m := fun j hj ↦ by
        rw [← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hj))]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    have hterm : ∀ r ∈ range (min a b + 1),
        (α * α) ^ r * symPowTrace (a + b - 2 * r) α α =
          (((a + b - 2 * r : ℕ) : ℂ) + 1) * α ^ (a + b) := fun r hr ↦ by
      have hrle : 2 * r ≤ a + b := by have := mem_range.mp hr; omega
      rw [hval, mul_pow, ← pow_add,
        mul_left_comm, ← pow_add, show r + r + (a + b - 2 * r) = a + b by omega]
    rw [hval a, hval b, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
    have hnat : ∀ (m a b : ℕ), min a b = m → (a + 1) * (b + 1) = ∑ r ∈ range (m + 1), (a + b - 2 * r + 1) := by
      intro m; induction m with
      | zero =>
        intro a b hm
        by_cases ha : a = 0
        · subst ha; simp
        · have hb : b = 0 := by omega
          subst hb; simp
      | succ m ih =>
        intro a b hm
        match a, b with
        | 0, _ => omega
        | _, 0 => omega
        | a' + 1, b' + 1 =>
          have hm' : min a' b' = m := by omega
          rw [Finset.sum_range_succ']
          have hsub : ∀ r ∈ range (m + 1),
              a' + 1 + (b' + 1) - 2 * (r + 1) + 1 = a' + b' - 2 * r + 1 := fun r hr ↦ by
            have := mem_range.mp hr; omega
          rw [Finset.sum_congr rfl hsub, ← ih a' b' hm']
          rw [show a' + 1 + (b' + 1) - 2 * 0 + 1 = a' + b' + 3 by omega]
          ring
    have hnat' := hnat (min a b) a b rfl
    have hcast : ((a : ℂ) + 1) * ((b : ℂ) + 1) =
        ∑ r ∈ range (min a b + 1), (((a + b - 2 * r : ℕ) : ℂ) + 1) := by
      exact_mod_cast hnat'
    rw [← hcast, pow_add]; ring
  · have hne : (α - β) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hab)
    refine mul_left_cancel₀ hne ?_
    have hlhs : (α - β) ^ 2 * (symPowTrace a α β * symPowTrace b α β) =
        (α ^ (a + 1) - β ^ (a + 1)) * (α ^ (b + 1) - β ^ (b + 1)) := by
      calc (α - β) ^ 2 * (symPowTrace a α β * symPowTrace b α β)
          = ((α - β) * symPowTrace a α β) * ((α - β) * symPowTrace b α β) := by ring
        _ = (α ^ (a + 1) - β ^ (a + 1)) * (α ^ (b + 1) - β ^ (b + 1)) := by
            rw [mul_sub_symPowTrace, mul_sub_symPowTrace]
    have hrhs : (α - β) ^ 2 * ∑ r ∈ range (min a b + 1),
          (α * β) ^ r * symPowTrace (a + b - 2 * r) α β =
        (α - β) * ∑ r ∈ range (min a b + 1),
          (α ^ (a + b + 1 - r) * β ^ r - α ^ r * β ^ (a + b + 1 - r)) := by
      rw [sq, mul_assoc, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrle : r ≤ min a b := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [show (α - β) * ((α * β) ^ r * symPowTrace (a + b - 2 * r) α β) =
        (α * β) ^ r * ((α - β) * symPowTrace (a + b - 2 * r) α β) by ring,
        mul_sub_symPowTrace, mul_pow, mul_sub]
      rw [show α ^ r * β ^ r * α ^ (a + b - 2 * r + 1) = α ^ (a + b + 1 - r) * β ^ r by
          rw [mul_right_comm, ← pow_add, show r + (a + b - 2 * r + 1) = a + b + 1 - r by omega],
        show α ^ r * β ^ r * β ^ (a + b - 2 * r + 1) = α ^ r * β ^ (a + b + 1 - r) by
          rw [mul_assoc, ← pow_add, show r + (a + b - 2 * r + 1) = a + b + 1 - r by omega]]
    have htele : ∀ m : ℕ, m ≤ min a b →
        (α - β) * ∑ r ∈ range (m + 1),
          (α ^ (a + b + 1 - r) * β ^ r - α ^ r * β ^ (a + b + 1 - r)) =
        (α ^ (a + b + 2) - α ^ (a + b + 1 - m) * β ^ (m + 1)) -
        (α ^ (m + 1) * β ^ (a + b + 1 - m) - β ^ (a + b + 2)) := by
      intro m hm
      induction m with
      | zero => simp; ring
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih (by omega)]
        have h1 : α ^ (a + b + 1 - (m + 1)) * α = α ^ (a + b + 1 - m) := by
          rw [← pow_succ, show a + b + 1 - (m + 1) + 1 = a + b + 1 - m by omega]
        have h2 : β ^ (a + b + 1 - (m + 1)) * β = β ^ (a + b + 1 - m) := by
          rw [← pow_succ, show a + b + 1 - (m + 1) + 1 = a + b + 1 - m by omega]
        have heq1 : (α - β) * (α ^ (a + b + 1 - (m + 1)) * β ^ (m + 1)) =
            α ^ (a + b + 1 - m) * β ^ (m + 1) - α ^ (a + b + 1 - (m + 1)) * β ^ (m + 2) := by
          calc (α - β) * (α ^ (a + b + 1 - (m + 1)) * β ^ (m + 1))
              = (α ^ (a + b + 1 - (m + 1)) * α) * β ^ (m + 1) -
                α ^ (a + b + 1 - (m + 1)) * (β ^ (m + 1) * β) := by ring
            _ = α ^ (a + b + 1 - m) * β ^ (m + 1) - α ^ (a + b + 1 - (m + 1)) * β ^ (m + 2) := by
                rw [h1, ← pow_succ]
        have heq2 : (α - β) * (α ^ (m + 1) * β ^ (a + b + 1 - (m + 1))) =
            α ^ (m + 2) * β ^ (a + b + 1 - (m + 1)) - α ^ (m + 1) * β ^ (a + b + 1 - m) := by
          calc (α - β) * (α ^ (m + 1) * β ^ (a + b + 1 - (m + 1)))
              = (α ^ (m + 1) * α) * β ^ (a + b + 1 - (m + 1)) -
                α ^ (m + 1) * (β ^ (a + b + 1 - (m + 1)) * β) := by ring
            _ = α ^ (m + 2) * β ^ (a + b + 1 - (m + 1)) - α ^ (m + 1) * β ^ (a + b + 1 - m) := by
                rw [← pow_succ, h2]
        rw [mul_sub, heq1, heq2]; ring
    rw [hlhs, hrhs, htele (min a b) le_rfl]
    by_cases hle : a ≤ b
    · have hm : min a b = a := min_eq_left hle
      rw [hm, show a + b + 1 - a = b + 1 by omega]; ring
    · have hm : min a b = b := min_eq_right (by omega)
      rw [hm, show a + b + 1 - b = a + 1 by omega]; ring

private lemma rsEuler_step (a b : ℕ) (α β X : ℂ) :
    rsEuler (a + 1) (b + 1) α β X =
      symEuler (a + b + 2) α β X * rsEuler a b α β (α * β * X) := by
  unfold rsEuler symEuler
  rw [Finset.prod_range_succ']
  have hinner : ∀ i ∈ range (a + 1),
      (∏ j ∈ range (b + 2), (1 - (α ^ (i + 1) * β ^ (a + 1 - (i + 1))) * (α ^ j * β ^ (b + 1 - j)) * X)) =
      (1 - α ^ (i + 1 + (b + 1)) * β ^ (a - i) * X) *
      ∏ j ∈ range (b + 1), (1 - (α ^ i * β ^ (a - i)) * (α ^ j * β ^ (b - j)) * (α * β * X)) := by
    intro i hi
    have hia : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [Finset.prod_range_succ]
    rw [show a + 1 - (i + 1) = a - i by omega, Nat.sub_self, pow_zero, mul_one, mul_comm]
    congr 1
    · rw [pow_add]; ring
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjb : j ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [show b + 1 - j = (b - j) + 1 by omega, pow_succ, pow_succ]; ring
  rw [Finset.prod_congr rfl hinner, Finset.prod_mul_distrib]
  have hbdry : (∏ i ∈ range (a + 1), (1 - α ^ (i + 1 + (b + 1)) * β ^ (a - i) * X)) *
      (∏ j ∈ range (b + 2), (1 - (α ^ 0 * β ^ (a + 1 - 0)) * (α ^ j * β ^ (b + 1 - j)) * X)) =
      ∏ k ∈ range (a + b + 3), (1 - α ^ k * β ^ (a + b + 2 - k) * X) := by
    rw [mul_comm, show a + b + 3 = (b + 2) + (a + 1) by omega]
    rw [Finset.prod_range_add (f := fun k ↦ 1 - α ^ k * β ^ (a + b + 2 - k) * X)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hjb : j ≤ b + 1 := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [pow_zero, one_mul, Nat.sub_zero,
        show β ^ (a + 1) * (α ^ j * β ^ (b + 1 - j)) = α ^ j * (β ^ (a + 1) * β ^ (b + 1 - j)) by ring,
        ← pow_add, show a + 1 + (b + 1 - j) = a + b + 2 - j by omega]
    · refine Finset.prod_congr rfl fun i hi ↦ ?_
      have hia : i ≤ a := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [show b + 2 + i = i + 1 + (b + 1) by omega, show a + b + 2 - (i + 1 + (b + 1)) = a - i by omega]
  calc (∏ i ∈ range (a + 1), (1 - α ^ (i + 1 + (b + 1)) * β ^ (a - i) * X)) *
        (∏ i ∈ range (a + 1), ∏ j ∈ range (b + 1),
          (1 - (α ^ i * β ^ (a - i)) * (α ^ j * β ^ (b - j)) * (α * β * X))) *
        (∏ j ∈ range (b + 2), (1 - (α ^ 0 * β ^ (a + 1 - 0)) * (α ^ j * β ^ (b + 1 - j)) * X))
      = ((∏ i ∈ range (a + 1), (1 - α ^ (i + 1 + (b + 1)) * β ^ (a - i) * X)) *
         (∏ j ∈ range (b + 2), (1 - (α ^ 0 * β ^ (a + 1 - 0)) * (α ^ j * β ^ (b + 1 - j)) * X))) *
        (∏ i ∈ range (a + 1), ∏ j ∈ range (b + 1),
          (1 - (α ^ i * β ^ (a - i)) * (α ^ j * β ^ (b - j)) * (α * β * X))) := by ring
    _ = _ := by rw [hbdry]

private lemma rsEuler_eq_prod_aux (m a b : ℕ) (α β X : ℂ) (hm : min a b = m) :
    rsEuler a b α β X =
      ∏ r ∈ range (m + 1), symEuler (a + b - 2 * r) α β ((α * β) ^ r * X) := by
  induction m generalizing a b X with
  | zero =>
    match a, b with
    | 0, b => simp [rsEuler, symEuler]
    | a + 1, 0 => simp [rsEuler, symEuler]
    | a + 1, b + 1 => omega
  | succ m ih =>
    match a, b with
    | 0, _ => omega
    | _, 0 => omega
    | a' + 1, b' + 1 =>
      have hm' : min a' b' = m := by omega
      rw [rsEuler_step a' b' α β X, ih a' b' (α * β * X) hm']
      conv_rhs => rw [Finset.prod_range_succ']
      rw [show a' + 1 + (b' + 1) - 2 * 0 = a' + b' + 2 by omega, pow_zero, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
      rw [show a' + 1 + (b' + 1) - 2 * (r + 1) = a' + b' - 2 * r by omega, pow_succ]
      congr 1; ring

private lemma rsEuler_eq_prod (a b : ℕ) (α β X : ℂ) :
    rsEuler a b α β X =
      ∏ r ∈ range (min a b + 1), symEuler (a + b - 2 * r) α β ((α * β) ^ r * X) :=
  rsEuler_eq_prod_aux (min a b) a b α β X rfl

theorem OMA.solution : type_of% @OMA.S_mo_172953.main := by
  refine ⟨clebsch_gordan, fun a b α β X ↦ ⟨rsEuler_step a b α β X, rsEuler_eq_prod a b α β X⟩,
    ?_, ?_, ?_, ?_⟩
  · -- Sym^2 x Sym^3 specialization for αβ = 1
    intro α β X hαβ
    constructor
    · have h := clebsch_gordan 2 3 α β
      rw [hαβ, show min 2 3 + 1 = 3 by norm_num, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
      simpa using h
    · have h := rsEuler_eq_prod 2 3 α β X
      rw [hαβ, show min 2 3 + 1 = 3 by norm_num, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one] at h
      simpa using h
  · -- Ramanujan bound and nonvanishing in ‖X‖ < 1
    intro m α β X hα hβ
    constructor
    · unfold symPowTrace
      calc ‖∑ j ∈ range (m + 1), α ^ j * β ^ (m - j)‖
          ≤ ∑ j ∈ range (m + 1), ‖α ^ j * β ^ (m - j)‖ := norm_sum_le _ _
        _ = ∑ _j ∈ range (m + 1), (1 : ℝ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, norm_pow, norm_pow, hα, hβ]; simp
        _ = (m : ℝ) + 1 := by simp
    · intro hX
      unfold symEuler
      refine Finset.prod_ne_zero_iff.mpr fun j _ h0 ↦ ?_
      have h1 : ‖α ^ j * β ^ (m - j) * X‖ = 1 := by
        rw [(sub_eq_zero.mp h0).symm, norm_one]
      rw [norm_mul, norm_mul, norm_pow, norm_pow, hα, hβ] at h1
      simp at h1; linarith
  · -- Analyticity of L_5 from Rankin-Selberg holomorphy & zero-free region
    intro U LRS L5 L3 L1 hU hRS h3 h1 h3ne h1ne heq
    have hq : AnalyticOnNhd ℂ (fun s ↦ LRS s / (L3 s * L1 s)) U :=
      hRS.div (h3.mul h1) (fun s hs ↦ mul_ne_zero (h3ne s hs) (h1ne s hs))
    refine hq.congr hU ?_
    intro s hs
    dsimp only
    have hne : L3 s * L1 s ≠ 0 := mul_ne_zero (h3ne s hs) (h1ne s hs)
    rw [heq s hs, mul_assoc, mul_div_cancel_right₀ _ hne]
  · -- Sharpness: pole at a zero s₀
    intro s₀ hA
    have hcont : ContinuousAt (fun s : ℂ ↦ (s - s₀)⁻¹) s₀ := hA.continuousAt
    have hmul : ContinuousAt (fun s : ℂ ↦ (s - s₀) * (s - s₀)⁻¹) s₀ :=
      (continuousAt_id.sub continuousAt_const).mul hcont
    have hlim0 : Filter.Tendsto (fun s : ℂ ↦ (s - s₀) * (s - s₀)⁻¹) (nhdsWithin s₀ {s₀}ᶜ) (nhds 0) := by
      simpa using hmul.tendsto.mono_left nhdsWithin_le_nhds
    have hlim1 : Filter.Tendsto (fun s : ℂ ↦ (s - s₀) * (s - s₀)⁻¹) (nhdsWithin s₀ {s₀}ᶜ) (nhds 1) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hne : s - s₀ ≠ 0 := sub_ne_zero.mpr hs
      exact (mul_inv_cancel₀ hne).symm
    exact zero_ne_one (tendsto_nhds_unique hlim0 hlim1)
