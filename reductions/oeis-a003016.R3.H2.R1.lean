import OMAReductions.R_oeis_a003016_R3
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

-- Credit: @MK-Henry
-- Based on Matomäki, Radziwiłł, Shao, Tao and Teräväinen, arXiv:2106.03335.

namespace OMA.R_oeis_a003016_R3_H2_R1

open Finset Real

/-! ### Teil 1: Elementare Binomial-Monotonie -/

private lemma choose_row_inj {r₁ r₂ k : ℕ} (hk : 1 ≤ k) (h1 : k ≤ r₁) (h2 : k ≤ r₂)
    (heq : r₁.choose k = r₂.choose k) : r₁ = r₂ :=
  OMA.R_oeis_a003016_R3.choose_row_inj hk h1 h2 heq

private lemma choose_lt_choose_succ_half {r k : ℕ} (h : 2 * (k + 1) ≤ r) :
    r.choose k < r.choose (k + 1) := by
  have heq : r.choose (k + 1) * (k + 1) = r.choose k * (r - k) := Nat.choose_succ_right_eq r k
  have hpos : 0 < r.choose k := Nat.choose_pos (by omega)
  have hmul : r.choose k * (k + 1) < r.choose k * (r - k) :=
    Nat.mul_lt_mul_of_pos_left (by omega) hpos
  rw [← heq] at hmul
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma choose_strictMono_right_half {r k₁ k₂ : ℕ} (hlt : k₂ < k₁) (hhalf : 2 * k₁ ≤ r) :
    r.choose k₂ < r.choose k₁ := by
  have hle : k₂ + 1 ≤ k₁ := by omega
  induction k₁, hle using Nat.le_induction with
  | base => exact choose_lt_choose_succ_half hhalf
  | succ m hm ih => exact lt_trans (ih (by omega) (by omega)) (choose_lt_choose_succ_half hhalf)

private lemma row_le_choose_half {r k : ℕ} (hk : 1 ≤ k) (hhalf : 2 * k ≤ r) :
    r ≤ r.choose k := by
  rcases eq_or_lt_of_le hk with rfl | hlt
  · simp only [Nat.choose_one_right, le_refl]
  · have h := choose_strictMono_right_half hlt hhalf
    simpa only [Nat.choose_one_right] using h.le

private lemma card_le_of_lt_bound {t T₀ : ℕ} (ht : t < T₀) (s : Finset (ℕ × ℕ))
    (hs : ∀ x ∈ s, 3 ≤ x.2 ∧ 2 * x.2 ≤ x.1 ∧ x.1.choose x.2 = t) :
    s.card ≤ T₀ := by
  have hinj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := hs x hx
    have hy' := hs y hy
    have heq : x.1.choose x.2 = y.1.choose x.2 := by rw [hx'.2.2, hxy, hy'.2.2]
    exact Prod.ext (choose_row_inj (by omega) (by omega) (by omega) heq) hxy
  have hsub : s.image Prod.snd ⊆ range T₀ := by
    intro k hk
    rcases mem_image.mp hk with ⟨⟨r, k'⟩, hmem, rfl⟩
    have hspec := hs (r, k') hmem
    have hr_le : r ≤ t := hspec.2.2 ▸ row_le_choose_half (by omega) hspec.2.1
    exact mem_range.mpr (by omega)
  calc s.card
      = (s.image Prod.snd).card := (card_image_of_injOn hinj).symm
    _ ≤ (range T₀).card := card_le_card hsub
    _ = T₀ := card_range T₀

private lemma exists_three_cols {t : ℕ} {s : Finset (ℕ × ℕ)} (hcard : 3 ≤ s.card)
    (hs : ∀ x ∈ s, 1 ≤ x.2 ∧ 2 * x.2 ≤ x.1 ∧ x.1.choose x.2 = t) :
    ∃ x₁ ∈ s, ∃ x₂ ∈ s, ∃ x₃ ∈ s, x₃.2 < x₂.2 ∧ x₂.2 < x₁.2 := by
  have hinj : Set.InjOn Prod.snd (s : Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    have hx' := hs x hx
    have hy' := hs y hy
    exact Prod.ext
      (choose_row_inj hx'.1 (by omega) (by omega) (by rw [hx'.2.2, ← hy'.2.2, hxy])) hxy
  let ks := s.image Prod.snd
  have hks_card : 3 ≤ ks.card := by rw [card_image_of_injOn hinj]; exact hcard
  have hks_ne : ks.Nonempty := card_pos.mp (by omega)
  let k1 := ks.max' hks_ne
  have hk1_mem : k1 ∈ ks := max'_mem ks hks_ne
  let ks1 := ks.erase k1
  have hks1_card : 2 ≤ ks1.card := by rw [card_erase_of_mem hk1_mem]; omega
  have hks1_ne : ks1.Nonempty := card_pos.mp (by omega)
  let k2 := ks1.max' hks1_ne
  have hk2_mem1 : k2 ∈ ks1 := max'_mem ks1 hks1_ne
  have hk2_mem : k2 ∈ ks := mem_of_mem_erase hk2_mem1
  have hk2_lt_k1 : k2 < k1 := lt_of_le_of_ne (le_max' ks k2 hk2_mem) (ne_of_mem_erase hk2_mem1)
  let ks2 := ks1.erase k2
  have hks2_card : 1 ≤ ks2.card := by rw [card_erase_of_mem hk2_mem1]; omega
  have hks2_ne : ks2.Nonempty := card_pos.mp (by omega)
  let k3 := ks2.max' hks2_ne
  have hk3_mem2 : k3 ∈ ks2 := max'_mem ks2 hks2_ne
  have hk3_mem1 : k3 ∈ ks1 := mem_of_mem_erase hk3_mem2
  have hk3_mem : k3 ∈ ks := mem_of_mem_erase hk3_mem1
  have hk3_lt_k2 : k3 < k2 := lt_of_le_of_ne (le_max' ks1 k3 hk3_mem1) (ne_of_mem_erase hk3_mem2)
  rcases mem_image.mp hk1_mem with ⟨x1, hx1, hx1_eq⟩
  rcases mem_image.mp hk2_mem with ⟨x2, hx2, hx2_eq⟩
  rcases mem_image.mp hk3_mem with ⟨x3, hx3, hx3_eq⟩
  refine ⟨x1, hx1, x2, hx2, x3, hx3, ?_, ?_⟩
  · rw [hx3_eq, hx2_eq]; exact hk3_lt_k2
  · rw [hx2_eq, hx1_eq]; exact hk2_lt_k1

/-! ### Teil 2: Domäneninklusion ab r ≥ 2^34 (ohne nlinarith) -/

private lemma row_ge_of_choose_ge_two_pow {r k R₀ : ℕ} (hkr : k ≤ r)
    (ht : 2 ^ R₀ ≤ r.choose k) : R₀ ≤ r := by
  have hle : r.choose k ≤ 2 ^ r := by
    rw [← Nat.sum_range_choose r]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hkr))
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp (le_trans ht hle)

private lemma nat_poly_bound {a : ℕ} (ha : 34 ≤ a) : 14 * (a + 1) ^ 17 ≤ a ^ 18 := by
  have hlin : 34 * (a + 1) ≤ 35 * a := by omega
  have hpow : (34 * (a + 1)) ^ 17 ≤ (35 * a) ^ 17 := Nat.pow_le_pow_left hlin 17
  rw [mul_pow, mul_pow] at hpow
  have hnum : 14 * 35 ^ 17 ≤ 34 ^ 18 := by norm_num
  have hmul : 34 ^ 17 * (14 * (a + 1) ^ 17) ≤ 34 ^ 17 * a ^ 18 := by
    calc 34 ^ 17 * (14 * (a + 1) ^ 17)
        = 14 * (34 ^ 17 * (a + 1) ^ 17) := by ring
      _ ≤ 14 * (35 ^ 17 * a ^ 17) := Nat.mul_le_mul_left 14 hpow
      _ = (14 * 35 ^ 17) * a ^ 17 := by ring
      _ ≤ 34 ^ 18 * a ^ 17 := Nat.mul_le_mul_right _ hnum
      _ = 34 ^ 17 * (34 * a ^ 17) := by ring
      _ ≤ 34 ^ 17 * (a * a ^ 17) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ha)
      _ = 34 ^ 17 * a ^ 18 := by ring
  exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma domain_inclusion {r k : ℕ} (hk : 3 ≤ k) (hbig : 2 ^ 34 ≤ r)
    (hdom : 4 * r ≤ k ^ 2 ∨ (Nat.log 2 r) ^ 3 ≤ (Nat.log 2 k) ^ 4) :
    Real.exp ((Real.log (r : ℝ)) ^ ((17 : ℝ) / 24)) ≤ (k : ℝ) := by
  have hr_pos : (0 : ℝ) < r := by
    have : 0 < r := lt_of_lt_of_le (by positivity) hbig
    exact_mod_cast this
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hlog2_gt : (11 : ℝ) / 16 < Real.log 2 := by
    have h := Real.log_two_gt_d9
    linarith only [h]
  have hlogr_ge : (16 : ℝ) ≤ Real.log (r : ℝ) := by
    have h1 : ((2 : ℝ) ^ (34 : ℕ)) ≤ (r : ℝ) := by exact_mod_cast hbig
    have h2 : Real.log ((2 : ℝ) ^ (34 : ℕ)) ≤ Real.log (r : ℝ) :=
      Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith only [h2, hlog2_gt]
  have hlogr_pos : 0 < Real.log (r : ℝ) := by linarith only [hlogr_ge]
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  suffices hpow : (Real.log (r : ℝ)) ^ 17 ≤ (Real.log (k : ℝ)) ^ 24 by
    rw [← Real.exp_log hk_pos]
    apply Real.exp_le_exp.mpr
    have h24 : ((Real.log (r : ℝ)) ^ ((17 : ℝ) / 24)) ^ (24 : ℕ) ≤ (Real.log (k : ℝ)) ^ (24 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlogr_pos.le]
      have hexp : ((17 : ℝ) / 24) * ((24 : ℕ) : ℝ) = ((17 : ℕ) : ℝ) := by norm_num
      rw [hexp, Real.rpow_natCast]
      exact hpow
    exact le_of_pow_le_pow_left₀ (by norm_num) hlogk_pos.le h24
  rcases hdom with hquad | hlog
  · have hk2 : (r : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : r ≤ k ^ 2 := by omega
      exact_mod_cast this
    have hhalf : Real.log (r : ℝ) ≤ 2 * Real.log (k : ℝ) := by
      have h := Real.log_le_log hr_pos hk2
      rw [Real.log_pow] at h
      simpa only [Nat.cast_ofNat] using h
    have hpow7 : (2 : ℝ) ^ 24 ≤ (Real.log (r : ℝ)) ^ 7 := by
      calc (2 : ℝ) ^ 24 ≤ (16 : ℝ) ^ 7 := by norm_num
        _ ≤ (Real.log (r : ℝ)) ^ 7 := pow_le_pow_left₀ (by norm_num) hlogr_ge 7
    have hmul : (2 : ℝ) ^ 24 * (Real.log (r : ℝ)) ^ 17 ≤ (Real.log (r : ℝ)) ^ 24 := by
      calc (2 : ℝ) ^ 24 * (Real.log (r : ℝ)) ^ 17
          ≤ (Real.log (r : ℝ)) ^ 7 * (Real.log (r : ℝ)) ^ 17 :=
            mul_le_mul_of_nonneg_right hpow7 (by positivity)
        _ = (Real.log (r : ℝ)) ^ 24 := by ring
    have h2k : (Real.log (r : ℝ)) ^ 24 ≤ (2 : ℝ) ^ 24 * (Real.log (k : ℝ)) ^ 24 := by
      simpa only [mul_pow] using pow_le_pow_left₀ hlogr_pos.le hhalf 24
    exact le_of_mul_le_mul_left (le_trans hmul h2k) (by norm_num : (0 : ℝ) < (2 : ℝ) ^ 24)
  · set a := Nat.log 2 r
    set b := Nat.log 2 k
    have ha34 : 34 ≤ a := Nat.le_log_of_pow_le (by norm_num) hbig
    have ha18_le_b24 : a ^ 18 ≤ b ^ 24 := by
      calc a ^ 18 = (a ^ 3) ^ 6 := by ring
        _ ≤ (b ^ 4) ^ 6 := Nat.pow_le_pow_left hlog 6
        _ = b ^ 24 := by ring
    have h14 : (14 : ℝ) * ((a : ℝ) + 1) ^ 17 ≤ (b : ℝ) ^ 24 := by
      have hnat : 14 * (a + 1) ^ 17 ≤ b ^ 24 := le_trans (nat_poly_bound ha34) ha18_le_b24
      exact_mod_cast hnat
    have hlog2_7 : (1 : ℝ) ≤ 14 * (Real.log 2) ^ 7 := by
      have h1 : ((11 : ℝ) / 16) ^ 7 ≤ (Real.log 2) ^ 7 :=
        pow_le_pow_left₀ (by norm_num) hlog2_gt.le 7
      have hnum : (1 : ℝ) ≤ 14 * ((11 : ℝ) / 16) ^ 7 := by norm_num
      exact le_trans hnum (mul_le_mul_of_nonneg_left h1 (by norm_num))
    have hlogr_ub : Real.log (r : ℝ) ≤ ((a : ℝ) + 1) * Real.log 2 := by
      have hlt : (r : ℝ) ≤ (2 : ℝ) ^ (a + 1) := by
        exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) r).le
      have h := Real.log_le_log hr_pos hlt
      rw [Real.log_pow] at h
      simpa only [Nat.cast_add, Nat.cast_one] using h
    have hlogk_lb : (b : ℝ) * Real.log 2 ≤ Real.log (k : ℝ) := by
      have hle : (2 : ℝ) ^ b ≤ (k : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : k ≠ 0)
      have h := Real.log_le_log (by positivity) hle
      rw [Real.log_pow] at h
      exact h
    calc (Real.log (r : ℝ)) ^ 17
        ≤ (((a : ℝ) + 1) * Real.log 2) ^ 17 := pow_le_pow_left₀ hlogr_pos.le hlogr_ub 17
      _ = ((a : ℝ) + 1) ^ 17 * (Real.log 2) ^ 17 := by ring
      _ ≤ (14 * (Real.log 2) ^ 7) * (((a : ℝ) + 1) ^ 17 * (Real.log 2) ^ 17) :=
          le_mul_of_one_le_left (by positivity) hlog2_7
      _ = (14 * ((a : ℝ) + 1) ^ 17) * (Real.log 2) ^ 24 := by ring
      _ ≤ (b : ℝ) ^ 24 * (Real.log 2) ^ 24 :=
          mul_le_mul_of_nonneg_right h14 (by positivity)
      _ = ((b : ℝ) * Real.log 2) ^ 24 := by ring
      _ ≤ (Real.log (k : ℝ)) ^ 24 := pow_le_pow_left₀ (by positivity) hlogk_lb 24

/-! ### Die 2 eigenständigen Hypothesen für R3.H2.R1 -/

/-- H1 (Archimedische Säule, MRSTT Proposition 1.10):
    Für hinreichend großes t liegen keine 3 linkshälftigen Lösungen im Fenster ⌊(log t)^(1/6)⌋. -/
def H1 : Prop :=
  ∃ T_conv : ℕ, ∀ t : ℕ, T_conv ≤ t →
    ∀ r₁ k₁ r₂ k₂ r₃ k₃ : ℕ,
      3 ≤ k₃ → k₃ < k₂ → k₂ < k₁ →
      2 * k₁ ≤ r₁ → 2 * k₂ ≤ r₂ → 2 * k₃ ≤ r₃ →
      r₁.choose k₁ = t → r₂.choose k₂ = t → r₃.choose k₃ = t →
      ¬ ((k₁ - k₃) + (r₃ - r₁) ≤ Nat.floor ((Real.log (t : ℝ)) ^ ((1 : ℝ) / 6)))

/-- H2 (Nicht-archimedische Säule, MRSTT Proposition 1.9):
    Für hinreichend großes t liegen je 2 Lösungen im 17/24-Inneren im Fenster ⌊(log t)^(1/6)⌋. -/
def H2 : Prop :=
  ∃ T_dist : ℕ, ∀ t : ℕ, T_dist ≤ t →
    ∀ r₁ k₁ r₃ k₃ : ℕ,
      3 ≤ k₃ → k₃ < k₁ → 2 * k₁ ≤ r₁ → 2 * k₃ ≤ r₃ →
      Real.exp ((Real.log (r₁ : ℝ)) ^ ((17 : ℝ) / 24)) ≤ (k₁ : ℝ) →
      Real.exp ((Real.log (r₃ : ℝ)) ^ ((17 : ℝ) / 24)) ≤ (k₃ : ℝ) →
      r₁.choose k₁ = t → r₃.choose k₃ = t →
      (k₁ - k₃) + (r₃ - r₁) ≤ Nat.floor ((Real.log (t : ℝ)) ^ ((1 : ℝ) / 6))

/-! ### Teil 3: Haupttheorem der Reduktion (H1 → H2 → R3.H2) -/

theorem couple (R B : ℕ) (hR : 2 ^ 34 ≤ R) (hB : 2 ^ R ≤ B)
    (h1 : H1) (h2 : H2) : OMA.R_oeis_a003016_R3.H2 := by
  rcases h1 with ⟨T_conv, hconv⟩
  rcases h2 with ⟨T_dist, hdist⟩
  set T₀ := max (max T_conv T_dist) B
  refine ⟨max 2 T₀, fun t _ s hs => ?_⟩
  by_cases hlt : t < T₀
  · exact le_trans (card_le_of_lt_bound hlt s fun x hx =>
      let ⟨ha, hb, _, hd⟩ := hs x hx; ⟨ha, hb, hd⟩) (le_max_right 2 T₀)
  · have hge : T₀ ≤ t := le_of_not_gt hlt
    have hge_conv : T_conv ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hge
    have hge_dist : T_dist ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hge
    have hge_B : B ≤ t := le_trans (le_max_right _ _) hge
    have hge_pow : 2 ^ R ≤ t := hB.trans hge_B
    have hcard2 : s.card ≤ 2 := by
      by_contra hgt
      have hge3 : 3 ≤ s.card := by omega
      obtain ⟨x1, hx1, x2, hx2, x3, hx3, hk32, hk21⟩ :=
        exists_three_cols hge3 fun x hx => let ⟨ha, hb, _, hd⟩ := hs x hx; ⟨by omega, hb, hd⟩
      have hx1s := hs x1 hx1
      have hx2s := hs x2 hx2
      have hx3s := hs x3 hx3
      have hrow1 : R ≤ x1.1 := row_ge_of_choose_ge_two_pow (by omega) (hx1s.2.2.2 ▸ hge_pow)
      have hrow3 : R ≤ x3.1 := row_ge_of_choose_ge_two_pow (by omega) (hx3s.2.2.2 ▸ hge_pow)
      have hin1 := domain_inclusion hx1s.1 (hR.trans hrow1) hx1s.2.2.1
      have hin3 := domain_inclusion hx3s.1 (hR.trans hrow3) hx3s.2.2.1
      have hwin := hdist t hge_dist x1.1 x1.2 x3.1 x3.2
        hx3s.1 (lt_trans hk32 hk21) hx1s.2.1 hx3s.2.1 hin1 hin3 hx1s.2.2.2 hx3s.2.2.2
      exact hconv t hge_conv x1.1 x1.2 x2.1 x2.2 x3.1 x3.2
        hx3s.1 hk32 hk21 hx1s.2.1 hx2s.2.1 hx3s.2.1 hx1s.2.2.2 hx2s.2.2.2 hx3s.2.2.2 hwin
    exact le_trans hcard2 (le_max_left 2 T₀)

theorem main : H1 → H2 → OMA.R_oeis_a003016_R3.H2 :=
  couple (2 ^ 34) (2 ^ (2 ^ 34)) le_rfl le_rfl

end OMA.R_oeis_a003016_R3_H2_R1