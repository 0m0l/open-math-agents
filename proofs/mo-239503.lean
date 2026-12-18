import OMAStatements.S_mo_239503
import Mathlib

namespace OMA.P_mo_239503

open Finset

theorem divmod_inj {m i i' r r' : ℕ} (hm : 0 < m) (hr : r < m) (hr' : r' < m)
    (h : m * i + r = m * i' + r') : i = i' ∧ r = r' := by
  have h1 : (r + m * i) % m = (r' + m * i') % m := by rw [add_comm r, add_comm r', h]
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr,
    Nat.mod_eq_of_lt hr'] at h1
  subst h1
  refine ⟨?_, rfl⟩
  have : m * i = m * i' := by omega
  exact Nat.eq_of_mul_eq_mul_left hm this

theorem sol_ge (m : ℕ) (hm : 1 ≤ m) :
    m ^ 3 ≤ ((((Icc 1 (m ^ 2)) ×ˢ Icc m (m + 1)) ×ˢ (Icc 1 (m ^ 2) ×ˢ Icc m (m + 1))).filter
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 ≡ x.2.1 * x.2.2 [MOD m ^ 2])).card := by
  have hc : (range m ×ˢ (range m ×ˢ range m)).card = m ^ 3 := by
    simp [card_product]; ring
  rw [← hc]
  refine card_le_card_of_injOn
    (fun p : ℕ × ℕ × ℕ => ((m * p.2.1 + p.1 + 1, m), (m * p.2.2 + p.1 + 1, m))) ?_ ?_
  · intro p hp
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp
    obtain ⟨hr, hi, hj⟩ := hp
    have b1 : m * p.2.1 + p.1 + 1 ≤ m ^ 2 := by
      have : m * p.2.1 + m ≤ m * m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      rw [sq]; omega
    have b2 : m * p.2.2 + p.1 + 1 ≤ m ^ 2 := by
      have : m * p.2.2 + m ≤ m * m := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hj
      rw [sq]; omega
    simp only [coe_filter, Set.mem_setOf_eq, mem_product, mem_Icc]
    refine ⟨⟨⟨⟨by omega, b1⟩, le_rfl, by omega⟩, ⟨by omega, b2⟩, le_rfl, by omega⟩, ?_⟩
    have e1 : (m * p.2.1 + p.1 + 1) * m = (p.1 + 1) * m + m ^ 2 * p.2.1 := by ring
    have e2 : (m * p.2.2 + p.1 + 1) * m = (p.1 + 1) * m + m ^ 2 * p.2.2 := by ring
    unfold Nat.ModEq
    rw [e1, e2, Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left]
  · intro p hp q hq hpq
    simp only [coe_product, coe_range, Set.mem_prod, Set.mem_Iio] at hp hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨⟨h1, -⟩, h2, -⟩ := hpq
    have a1 := divmod_inj (by omega) hp.1 hq.1 (by omega : m * p.2.1 + p.1 = m * q.2.1 + q.1)
    have a2 := divmod_inj (by omega) hp.1 hq.1 (by omega : m * p.2.2 + p.1 = m * q.2.2 + q.1)
    exact Prod.ext a1.2 (Prod.ext a1.1 a2.1)

theorem box_card (m : ℕ) (hm : 1 ≤ m) :
    (((Icc 1 (m ^ 2)) ×ˢ Icc m (m + 1)) ×ˢ (Icc 1 (m ^ 2) ×ˢ Icc m (m + 1))).card
      = 4 * m ^ 4 := by
  simp only [card_product, Nat.card_Icc]
  have : m + 1 + 1 - m = 2 := by omega
  rw [this, Nat.add_sub_cancel]
  ring

theorem real_step (t K : ℝ) (hK : 0 ≤ K) (ht : 128 * K + 5 ≤ t) :
    128 * K * t ^ 10 < t ^ 12 - 4 * t ^ 8 := by
  have h1 : 1 ≤ t := by linarith
  have h2 : t ≤ t ^ 2 := by nlinarith
  have h3 : 5 ≤ t ^ 2 - 128 * K := by linarith
  have h4 : 0 < t ^ 8 := by positivity
  have h5 : 0 < t ^ 2 * (t ^ 2 - 128 * K) - 4 := by nlinarith
  have e : t ^ 12 - 4 * t ^ 8 - 128 * K * t ^ 10 = t ^ 8 * (t ^ 2 * (t ^ 2 - 128 * K) - 4) := by
    ring
  nlinarith [mul_pos h4 h5]

theorem box_eq (m : ℕ) : OMA.S_mo_239503.box ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1] =
    ((Icc 1 (m ^ 2)) ×ˢ Icc m (m + 1)) ×ˢ (Icc 1 (m ^ 2) ×ˢ Icc m (m + 1)) := rfl

theorem sol_eq (m : ℕ) : OMA.S_mo_239503.sol (m ^ 2) ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1] =
    ((((Icc 1 (m ^ 2)) ×ˢ Icc m (m + 1)) ×ˢ (Icc 1 (m ^ 2) ×ˢ Icc m (m + 1))).filter
      (fun x : (ℕ × ℕ) × (ℕ × ℕ) => x.1.1 * x.1.2 ≡ x.2.1 * x.2.2 [MOD m ^ 2])) := rfl

end OMA.P_mo_239503

open OMA.S_mo_239503 OMA.P_mo_239503 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_239503.main) := by
  rintro ⟨C, n₀, h⟩
  obtain ⟨K, hKdef⟩ : ∃ K, K = max C 0 := ⟨_, rfl⟩
  have hK : 0 ≤ K := hKdef ▸ le_max_right _ _
  have hCK0 : C ≤ K := hKdef ▸ le_max_left _ _
  obtain ⟨t, htdef⟩ : ∃ t : ℕ, t = n₀ + ⌈128 * K⌉₊ + 5 := ⟨_, rfl⟩
  have ht2 : 2 ≤ t := by omega
  obtain ⟨m, hmdef⟩ : ∃ m : ℕ, m = t ^ 4 := ⟨_, rfl⟩
  have htm : t ≤ m := hmdef ▸ Nat.le_self_pow (by norm_num) t
  have hm1 : 1 ≤ m := by omega
  have hm2 : 2 ≤ m := by omega
  have hmm : m + 1 ≤ m ^ 2 := by nlinarith
  have hn0 : n₀ ≤ m ^ 2 := by omega
  have hn2 : 2 ≤ m ^ 2 := by omega
  have hnp : ¬ (m ^ 2).Prime := by
    rw [sq]; exact Nat.not_prime_mul (by omega) (by omega)
  have key := h (m ^ 2) hn0 hn2 hnp ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1] (by
    intro i
    fin_cases i <;> simp <;> omega)
  have hbox : (box ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card = 4 * m ^ 4 := by
    rw [box_eq]; exact box_card m hm1
  have hsol : m ^ 3 ≤ (sol (m ^ 2) ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card := by
    rw [sol_eq]; exact sol_ge m hm1
  rw [hbox] at key
  have hS : ((m : ℝ)) ^ 3 ≤ ((sol (m ^ 2) ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card : ℝ) := by
    exact_mod_cast hsol
  set S : ℝ := ((sol (m ^ 2) ![1, m, 1, m] ![m ^ 2, m + 1, m ^ 2, m + 1]).card : ℝ)
  have tR : (m : ℝ) = (t : ℝ) ^ 4 := by rw [hmdef]; push_cast; ring
  have tpos : (1 : ℝ) ≤ t := by exact_mod_cast (by omega : 1 ≤ t)
  have hsq : Real.sqrt (((4 * m ^ 4 : ℕ) : ℝ)) = 2 * (t : ℝ) ^ 8 := by
    rw [show (((4 * m ^ 4 : ℕ) : ℝ)) = (2 * (t : ℝ) ^ 8) ^ 2 by push_cast; rw [tR]; ring]
    exact Real.sqrt_sq (by positivity)
  have hlog : Real.log (((m ^ 2 : ℕ) : ℝ)) = 8 * Real.log t := by
    rw [show (((m ^ 2 : ℕ) : ℝ)) = (t : ℝ) ^ 8 by push_cast; rw [tR]; ring, Real.log_pow]
    norm_num
  have hdiv : (((4 * m ^ 4 : ℕ) : ℝ)) / (((m ^ 2 : ℕ) : ℝ)) = 4 * (t : ℝ) ^ 8 := by
    push_cast; rw [tR]; field_simp
  rw [hsq, hlog, hdiv] at key
  have hl0 : 0 ≤ Real.log t := Real.log_nonneg tpos
  have hlt : Real.log t ≤ t := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t); linarith
  have hlt2 : Real.log t ^ 2 ≤ (t : ℝ) ^ 2 := by nlinarith
  have hCK : C * (2 * (t : ℝ) ^ 8) * (8 * Real.log t) ^ 2 ≤ 128 * K * (t : ℝ) ^ 10 := by
    have hX : 0 ≤ 2 * (t : ℝ) ^ 8 * (8 * Real.log t) ^ 2 := by positivity
    have : C * (2 * (t : ℝ) ^ 8) * (8 * Real.log t) ^ 2
        ≤ K * (2 * (t : ℝ) ^ 8 * (8 * Real.log t) ^ 2) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCK0 hX
    have h8 : 0 ≤ (t : ℝ) ^ 8 := by positivity
    have : K * (2 * (t : ℝ) ^ 8 * (8 * Real.log t) ^ 2) ≤ 128 * K * (t : ℝ) ^ 10 := by
      have : (2 * (t : ℝ) ^ 8 * (8 * Real.log t) ^ 2) ≤ 128 * (t : ℝ) ^ 10 := by
        have : (t : ℝ) ^ 10 = (t : ℝ) ^ 8 * (t : ℝ) ^ 2 := by ring
        rw [this]; nlinarith [mul_le_mul_of_nonneg_left hlt2 h8]
      nlinarith [mul_le_mul_of_nonneg_left this hK]
    linarith
  have htK : 128 * K + 5 ≤ (t : ℝ) := by
    have : 128 * K ≤ (⌈128 * K⌉₊ : ℝ) := Nat.le_ceil _
    have : (t : ℝ) = n₀ + ⌈128 * K⌉₊ + 5 := by rw [htdef]; push_cast; ring
    have : (0 : ℝ) ≤ n₀ := Nat.cast_nonneg _
    linarith
  have hfin := real_step t K hK htK
  have hS' : (t : ℝ) ^ 12 ≤ S := by
    have : (m : ℝ) ^ 3 = (t : ℝ) ^ 12 := by rw [tR]; ring
    linarith
  have := le_abs_self (S - 4 * (t : ℝ) ^ 8)
  linarith
