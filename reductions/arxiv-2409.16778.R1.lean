import OMAStatements.S_arxiv_2409_16778
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

-- Reduction arxiv-2409.16778.R1 of A variant of the Erdos-Gyarfas problem for K_8
-- Credit: @Corcholog
--
-- Proves the t = 2 case (1 colour) and the t = 3 case (Nat.log 2 n + 1 colours via
-- highest differing base-2 quotient, with asymptotic bound Nat.log 2 n + 1 <= n^eps),
-- reducing Conjecture 1.19 to:
--   H1: the known amalgamation-product cases t = 4 and t = 5,
--   H2: the open core t >= 6.

namespace OMA.R_arxiv_2409_16778_R1

open OMA.S_arxiv_2409_16778 Filter

private lemma case_t2 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.rpow (n : ℝ) ε ∧
        ∃ color : Fin n → Fin n → Fin m, UniqueOnCliques 2 color := by
  refine ⟨2, le_rfl, fun n hn => ⟨1, Nat.zero_lt_one, ?_, fun _ _ => ⟨0, Nat.zero_lt_one⟩, ?_⟩⟩
  · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    simpa using Real.one_le_rpow hn1 hε.le
  · intro S hS
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hS
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · refine ⟨a, by simp, b, by simp, hlt, ?_⟩
      intro x hx y hy hxy _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (lt_irrefl _ hxy).elim
      · exact ⟨rfl, rfl⟩
      · exact (lt_asymm hlt hxy).elim
      · exact (lt_irrefl _ hxy).elim
    · refine ⟨b, by simp, a, by simp, hgt, ?_⟩
      intro x hx y hy hxy _
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (lt_irrefl _ hxy).elim
      · exact (lt_asymm hgt hxy).elim
      · exact ⟨rfl, rfl⟩
      · exact (lt_irrefl _ hxy).elim

private lemma div_pow_eq_of_ge {a b k j : ℕ} (h : a / 2 ^ k = b / 2 ^ k) (hkj : k ≤ j) :
    a / 2 ^ j = b / 2 ^ j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkj
  rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

private lemma diff_bit_exists {m x y : ℕ} (hxy : x < y) (hym : y < 2 ^ m) :
    ∃ k < m, x / 2 ^ k ≠ y / 2 ^ k ∧ ∀ j, k < j → x / 2 ^ j = y / 2 ^ j := by
  let s : Finset ℕ := (Finset.range m).filter (fun k => x / 2 ^ k ≠ y / 2 ^ k)
  have hm0 : 0 < m := by
    by_contra hm
    have hm' : m = 0 := by omega
    subst hm'
    omega
  have h0 : 0 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_range, pow_zero, Nat.div_one]
    exact ⟨hm0, hxy.ne⟩
  have hne : s.Nonempty := ⟨0, h0⟩
  let k := s.max' hne
  have hk_mem : k ∈ s := Finset.max'_mem s hne
  have hk_lt : k < m := (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
  have hk_ne : x / 2 ^ k ≠ y / 2 ^ k := (Finset.mem_filter.mp hk_mem).2
  refine ⟨k, hk_lt, hk_ne, fun j hkj => ?_⟩
  by_cases hjm : j < m
  · by_contra hne_j
    have hj_mem : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hne_j⟩
    have hle : j ≤ k := Finset.le_max' s j hj_mem
    omega
  · have hpow : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.div_eq_of_lt (lt_of_lt_of_le (hxy.trans hym) hpow),
        Nat.div_eq_of_lt (lt_of_lt_of_le hym hpow)]

private lemma diff_bit_unique {x y k1 k2 : ℕ}
    (h1ne : x / 2 ^ k1 ≠ y / 2 ^ k1) (h1gt : ∀ j, k1 < j → x / 2 ^ j = y / 2 ^ j)
    (h2ne : x / 2 ^ k2 ≠ y / 2 ^ k2) (h2gt : ∀ j, k2 < j → x / 2 ^ j = y / 2 ^ j) :
    k1 = k2 := by
  rcases lt_trichotomy k1 k2 with h | h | h
  · exact (h2ne (h1gt k2 h)).elim
  · exact h
  · exact (h1ne (h2gt k1 h)).elim

private lemma exists_unique_color_t3 {n m : ℕ} (hm_pos : 0 < m) (hnm : n ≤ 2 ^ m) :
    ∃ color : Fin n → Fin n → Fin m, UniqueOnCliques 3 color := by
  classical
  let f : ℕ → ℕ → ℕ := fun x y =>
    if h : ((Finset.range m).filter (fun k => x / 2 ^ k ≠ y / 2 ^ k)).Nonempty then
      ((Finset.range m).filter (fun k => x / 2 ^ k ≠ y / 2 ^ k)).max' h
    else 0
  have hf_lt : ∀ x y : Fin n, x < y → f x.val y.val < m := by
    intro x y hxy
    have h0 : 0 ∈ (Finset.range m).filter (fun k => x.val / 2 ^ k ≠ y.val / 2 ^ k) := by
      simp only [Finset.mem_filter, Finset.mem_range, pow_zero, Nat.div_one]
      exact ⟨hm_pos, (Fin.lt_def.mp hxy).ne⟩
    have hne : ((Finset.range m).filter (fun k => x.val / 2 ^ k ≠ y.val / 2 ^ k)).Nonempty := ⟨0, h0⟩
    simp only [f, dif_pos hne]
    exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1
  have hf_spec : ∀ x y : Fin n, x < y →
      x.val / 2 ^ f x.val y.val ≠ y.val / 2 ^ f x.val y.val ∧
      ∀ j, f x.val y.val < j → x.val / 2 ^ j = y.val / 2 ^ j := by
    intro x y hxy
    have hxy' : x.val < y.val := Fin.lt_def.mp hxy
    have hym : y.val < 2 ^ m := lt_of_lt_of_le y.isLt hnm
    obtain ⟨k, hkm, hkne, hkgt⟩ := diff_bit_exists hxy' hym
    have hne : ((Finset.range m).filter (fun j => x.val / 2 ^ j ≠ y.val / 2 ^ j)).Nonempty :=
      ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkm, hkne⟩⟩
    have hfk : f x.val y.val = k := by
      simp only [f, dif_pos hne]
      apply diff_bit_unique (x := x.val) (y := y.val)
      · exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
      · intro j hj
        by_cases hjm : j < m
        · by_contra hne_j
          have hmem : j ∈ (Finset.range m).filter (fun i => x.val / 2 ^ i ≠ y.val / 2 ^ i) :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hjm, hne_j⟩
          have hle := Finset.le_max' _ j hmem
          omega
        · have hpow : 2 ^ m ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          rw [Nat.div_eq_of_lt (lt_of_lt_of_le (hxy'.trans hym) hpow),
              Nat.div_eq_of_lt (lt_of_lt_of_le hym hpow)]
      · exact hkne
      · exact hkgt
    rw [hfk]
    exact ⟨hkne, hkgt⟩
  let color : Fin n → Fin n → Fin m := fun x y =>
    if h : x < y then ⟨f x.val y.val, hf_lt x y h⟩ else ⟨0, hm_pos⟩
  refine ⟨color, fun S hS => ?_⟩
  obtain ⟨a0, b0, c0, hab0, hac0, hbc0, rfl⟩ := Finset.card_eq_three.mp hS
  have hsorted : ∃ a b c : Fin n, a < b ∧ b < c ∧ ({a0, b0, c0} : Finset (Fin n)) = {a, b, c} := by
    rcases lt_or_gt_of_ne hab0 with h1 | h1 <;>
    rcases lt_or_gt_of_ne hac0 with h2 | h2 <;>
    rcases lt_or_gt_of_ne hbc0 with h3 | h3
    · exact ⟨a0, b0, c0, h1, h3, rfl⟩
    · exact ⟨a0, c0, b0, h2, h3, by ext x; simp; tauto⟩
    · exact (lt_asymm (h1.trans h3) h2).elim
    · exact ⟨c0, a0, b0, h2, h1, by ext x; simp; tauto⟩
    · exact ⟨b0, a0, c0, h1, h2, by ext x; simp; tauto⟩
    · exact (lt_asymm (h3.trans h1) h2).elim
    · exact ⟨b0, c0, a0, h3, h2, by ext x; simp; tauto⟩
    · exact ⟨c0, b0, a0, h3, h1, by ext x; simp; tauto⟩
  obtain ⟨a, b, c, hab, hbc, hEq⟩ := hsorted
  rw [hEq]
  have hac : a < c := hab.trans hbc
  have hsp_ac := hf_spec a c hac
  have hsp_ab := hf_spec a b hab
  have hsp_bc := hf_spec b c hbc
  set k := f a.val c.val
  have hdiv_succ : a.val / 2 ^ (k + 1) = c.val / 2 ^ (k + 1) := hsp_ac.2 (k + 1) (Nat.lt_succ_self k)
  have hdiv_le_ab : a.val / 2 ^ k ≤ b.val / 2 ^ k := Nat.div_le_div_right (Fin.lt_def.mp hab).le
  have hdiv_le_bc : b.val / 2 ^ k ≤ c.val / 2 ^ k := Nat.div_le_div_right (Fin.lt_def.mp hbc).le
  have hdiv_a2 : (a.val / 2 ^ k) / 2 = (c.val / 2 ^ k) / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_succ, hdiv_succ]
  have hstep : c.val / 2 ^ k = a.val / 2 ^ k + 1 := by
    have hne := hsp_ac.1
    omega
  have hcases : b.val / 2 ^ k = a.val / 2 ^ k ∨ b.val / 2 ^ k = c.val / 2 ^ k := by omega
  rcases hcases with hba | hbc_eq
  · have hfab_lt : f a.val b.val < k := by
      by_contra hge
      have hle : k ≤ f a.val b.val := by omega
      exact hsp_ab.1 (div_pow_eq_of_ge hba.symm hle)
    have hfbc_eq : f b.val c.val = k := by
      apply diff_bit_unique (x := b.val) (y := c.val) hsp_bc.1 hsp_bc.2
      · rw [hba]; exact hsp_ac.1
      · intro j hj
        have h1 := div_pow_eq_of_ge hba (by omega : k ≤ j)
        rw [h1, hsp_ac.2 j hj]
    refine ⟨a, by simp, b, by simp, hab, ?_⟩
    intro x hx y hy hxy hcol
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hval : f x.val y.val = f a.val b.val := by
      have h1 : (color x y).val = (color a b).val := congrArg Fin.val hcol
      simpa [color, dif_pos hxy, dif_pos hab] using h1
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (lt_irrefl _ hxy).elim
    · exact ⟨rfl, rfl⟩
    · omega
    · exact (lt_asymm hab hxy).elim
    · exact (lt_irrefl _ hxy).elim
    · omega
    · exact (lt_asymm hac hxy).elim
    · exact (lt_asymm hbc hxy).elim
    · exact (lt_irrefl _ hxy).elim
  · have hfbc_lt : f b.val c.val < k := by
      by_contra hge
      have hle : k ≤ f b.val c.val := by omega
      exact hsp_bc.1 (div_pow_eq_of_ge hbc_eq hle)
    have hfab_eq : f a.val b.val = k := by
      apply diff_bit_unique (x := a.val) (y := b.val) hsp_ab.1 hsp_ab.2
      · rw [hbc_eq]; exact hsp_ac.1
      · intro j hj
        have h1 := div_pow_eq_of_ge hbc_eq (by omega : k ≤ j)
        rw [h1, hsp_ac.2 j hj]
    refine ⟨b, by simp, c, by simp, hbc, ?_⟩
    intro x hx y hy hxy hcol
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    have hval : f x.val y.val = f b.val c.val := by
      have h1 : (color x y).val = (color b c).val := congrArg Fin.val hcol
      simpa [color, dif_pos hxy, dif_pos hbc] using h1
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (lt_irrefl _ hxy).elim
    · omega
    · omega
    · exact (lt_asymm hab hxy).elim
    · exact (lt_irrefl _ hxy).elim
    · exact ⟨rfl, rfl⟩
    · exact (lt_asymm hac hxy).elim
    · exact (lt_asymm hbc hxy).elim
    · exact (lt_irrefl _ hxy).elim

private lemma case_t3 (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.rpow (n : ℝ) ε ∧
        ∃ color : Fin n → Fin n → Fin m, UniqueOnCliques 3 color := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_pos : 0 < (1 / Real.log 2 + 1)⁻¹ := by positivity
  have hlo := (isLittleO_log_rpow_atTop hε).bound hc_pos
  rw [Filter.eventually_atTop] at hlo
  obtain ⟨R, hR⟩ := hlo
  obtain ⟨N0, hN0⟩ := exists_nat_ge (max (max R 2) (Real.exp 1))
  refine ⟨N0, by
    have : (2 : ℝ) ≤ (N0 : ℝ) := ((le_max_right R 2).trans (le_max_left _ _)).trans hN0
    exact_mod_cast this, ?_⟩
  intro n hn
  let m : ℕ := Nat.log 2 n + 1
  have hn2 : 2 ≤ n := by
    have h1 : (2 : ℝ) ≤ (N0 : ℝ) := ((le_max_right R 2).trans (le_max_left _ _)).trans hN0
    have h2 : (N0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact_mod_cast (h1.trans h2)
  have hnm : n ≤ 2 ^ m := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  refine ⟨m, Nat.succ_pos _, ?_, exists_unique_color_t3 (Nat.succ_pos _) hnm⟩
  have hnR : R ≤ (n : ℝ) := (((le_max_left R 2).trans (le_max_left _ _)).trans hN0).trans (by exact_mod_cast hn)
  have hbound := hR (n : ℝ) hnR
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h1_le_log : 1 ≤ Real.log (n : ℝ) := by
    have hexp : Real.exp 1 ≤ (n : ℝ) :=
      ((le_max_right (max R 2) (Real.exp 1)).trans hN0).trans (by exact_mod_cast hn)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) hexp
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ ε := Real.rpow_nonneg hn_pos.le ε
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg hrpow_nonneg] at hbound
  have hnatlog : (Nat.log 2 n : ℝ) ≤ Real.log (n : ℝ) / Real.log 2 := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 n) ≤ (n : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show n ≠ 0 by omega)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    exact (le_div_iff₀ hlog2_pos).mpr hlog
  have hm_le : (m : ℝ) ≤ (1 / Real.log 2 + 1) * Real.log (n : ℝ) := by
    have hcast : (m : ℝ) = (Nat.log 2 n : ℝ) + 1 := by simp [m]
    rw [hcast]
    have h1 : (Nat.log 2 n : ℝ) ≤ (1 / Real.log 2) * Real.log (n : ℝ) := by
      simpa [div_eq_mul_inv, mul_comm] using hnatlog
    linarith
  have hmul : (1 / Real.log 2 + 1) * Real.log (n : ℝ) ≤ (n : ℝ) ^ ε := by
    have hpos : 0 < 1 / Real.log 2 + 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hbound hpos.le
    rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
    exact h2
  exact hm_le.trans hmul

/-- Known amalgamation-product cases t = 4 and t = 5 (Yip, arXiv:2409.16778). -/
def H1 : Prop :=
  ∀ t : ℕ, (t = 4 ∨ t = 5) → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.rpow (n : ℝ) ε ∧
        ∃ color : Fin n → Fin n → Fin m, UniqueOnCliques t color

/-- Open core of Conjecture 1.19 for cliques of size t >= 6. -/
def H2 : Prop :=
  ∀ t : ℕ, 6 ≤ t → ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, 2 ≤ N ∧ ∀ n : ℕ, N ≤ n →
      ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.rpow (n : ℝ) ε ∧
        ∃ color : Fin n → Fin n → Fin m, UniqueOnCliques t color

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2409_16778.main := by
  intro h1 h2 t ht ε hε
  by_cases ht2 : t = 2
  · subst ht2; exact case_t2 ε hε
  by_cases ht3 : t = 3
  · subst ht3; exact case_t3 ε hε
  by_cases ht5 : t ≤ 5
  · exact h1 t (by omega) ε hε
  · exact h2 t (by omega) ε hε

end OMA.R_arxiv_2409_16778_R1
