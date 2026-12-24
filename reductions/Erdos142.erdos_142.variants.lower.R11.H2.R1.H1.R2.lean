import OMAReductions.R_Erdos142_erdos_142_variants_lower_R11_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R11.H2.R1.H1.R2 of step Erdos142.erdos_142.variants.lower.R11.H2.R1.H1
-- Credit: @megasnappyjay

/-!
# Gowers U^(k-1) generalized von Neumann reduction for quasipolynomial ZMod p bound
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R2

open Erdos142 Filter Real
open scoped Topology

/-- General Gowers `U^s` generalized von Neumann inequality on `ZMod p`. -/
def H1 : Prop :=
  ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
    ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
    ∀ (f : Fin (s + 1) → ZMod p → ℝ),
      (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
        ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
          ∏ ω : Fin s → Bool,
            f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0)

/-- Gowers `U^(k-1)` quasipolynomial inverse bound in `ZMod p` for `k >= 4`. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ D : ℕ, 2 ≤ D ∧ ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime], ∀ E : Finset (ZMod p),
    let α : ℝ := (E.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
    (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) →
    (E.card : ℝ) < (p : ℝ) * Real.exp (-Real.log (p : ℝ) ^ (1 / (D : ℝ)))

lemma prod_sub_prod_eq_sum : ∀ (k : ℕ) (u v : Fin k → ℝ),
    (∏ i : Fin k, u i) - (∏ i : Fin k, v i) =
    ∑ m : Fin k, ∏ i : Fin k,
      if i < m then v i else if i = m then u i - v i else u i := by
  intro k
  induction k with
  | zero => intro u v; simp
  | succ k ih =>
    intro u v
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have hsplit : (∏ i : Fin k, u i.castSucc) * u (Fin.last k) -
        (∏ i : Fin k, v i.castSucc) * v (Fin.last k) =
        ((∏ i : Fin k, u i.castSucc) - (∏ i : Fin k, v i.castSucc)) * u (Fin.last k) +
        (∏ i : Fin k, v i.castSucc) * (u (Fin.last k) - v (Fin.last k)) := by ring
    rw [hsplit, ih (fun i => u i.castSucc) (fun i => v i.castSucc), Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro m _
      rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last k < m.castSucc) := not_lt.mpr (Fin.le_last _)
      have hlast2 : Fin.last k ≠ m.castSucc := (Fin.castSucc_lt_last m).ne'
      simp only [hlast1, hlast2, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_castSucc_iff, Fin.castSucc_inj]
    · rw [Fin.prod_univ_castSucc]
      have hlast1 : ¬ (Fin.last k < Fin.last k) := lt_irrefl _
      simp only [hlast1, ↓reduceIte]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      simp [Fin.castSucc_lt_last i]

lemma ap_count_no_nontriv {k p : ℕ} [Fact p.Prime] (hk : 1 ≤ k) (S : Finset (ZMod p))
    (hfree : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0) :
    (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k,
      (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) = (S.card : ℝ) := by
  classical
  have hinner : ∀ x : ZMod p,
      (∑ d : ZMod p, ∏ i : Fin k, (if x + (i.val : ZMod p) * d ∈ S then (1 : ℝ) else 0)) =
      if x ∈ S then (1 : ℝ) else 0 := by
    intro x
    rw [Finset.sum_eq_single (0 : ZMod p)]
    · by_cases hx : x ∈ S
      · simp [hx]
      · simp only [mul_zero, add_zero, hx, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin k)) rfl
    · intro d _ hd0
      have hnot : ¬ ∀ i : Fin k, x + (i.val : ZMod p) * d ∈ S := fun h => hd0 (hfree x d h)
      push Not at hnot
      obtain ⟨i, hi⟩ := hnot
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    · intro h; exact (h (Finset.mem_univ 0)).elim
  simp_rw [hinner]
  simp

lemma large_u_norm_of_free {k p : ℕ} [Fact p.Prime] (hk : 3 ≤ k) (hkp : k < p)
    (hvn : ∀ (s p : ℕ) [Fact p.Prime], 1 ≤ s →
      ∀ (c : Fin (s + 1) → ZMod p), Function.Injective c →
      ∀ (f : Fin (s + 1) → ZMod p → ℝ),
        (∀ i : Fin s, ∀ x : ZMod p, |f i.castSucc x| ≤ 1) →
        (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f i (x + c i * d)) ^ (2 ^ s) ≤
        (p : ℝ) ^ (2 ^ (s + 1) - s - 1) *
          ∑ x : ZMod p, ∑ h : Fin s → ZMod p,
            ∏ ω : Fin s → Bool,
              f (Fin.last s) (x + ∑ j : Fin s, if ω j then h j else 0))
    (S : Finset (ZMod p))
    (hfree : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ S) → d = 0)
    (hdense : (2 : ℝ) ≤ (p : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (k - 1)) :
    let α : ℝ := (S.card : ℝ) / (p : ℝ)
    let f : ZMod p → ℝ := fun x => (if x ∈ S then (1 : ℝ) else 0) - α
    (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
      ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
        ∏ ω : Fin (k - 1) → Bool,
          f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) := by
  classical
  intro α f
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hp_pos.le
  have hα1 : α ≤ 1 := by
    rw [div_le_one hp_pos]
    have hc : S.card ≤ Fintype.card (ZMod p) := Finset.card_le_univ S
    rw [ZMod.card] at hc
    exact_mod_cast hc
  let indS : ZMod p → ℝ := fun x => if x ∈ S then 1 else 0
  let g : Fin k → Fin k → ZMod p → ℝ := fun m i y =>
    if i < m then α else if i = m then f y else indS y
  have hcount : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, indS (x + (i.val : ZMod p) * d)) =
      (S.card : ℝ) := ap_count_no_nontriv (by omega) S hfree
  have hconst : (∑ _x : ZMod p, ∑ _d : ZMod p, ∏ _i : Fin k, α) = (p : ℝ) ^ 2 * α ^ k := by
    simp [ZMod.card, sq, mul_assoc]
  have htele : (S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k =
      ∑ m : Fin k, ∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    rw [← hcount, ← hconst, ← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, prod_sub_prod_eq_sum]
    trans ∑ x : ZMod p, ∑ m : Fin k, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)
    · apply Finset.sum_congr rfl; intro x _; exact Finset.sum_comm
    · exact Finset.sum_comm
  have hcard_le : (S.card : ℝ) ≤ (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
    have hS_eq : (S.card : ℝ) = (p : ℝ) * α := by dsimp [α]; field_simp
    have hpow : α ^ k = α * α ^ (k - 1) := by
      conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
    rw [hS_eq, hpow]
    have hmul := mul_le_mul_of_nonneg_left hdense (mul_nonneg hp_pos.le hα0)
    linarith
  have hdisc : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤
      ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    have h1 : (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) ≤ |(S.card : ℝ) - (p : ℝ) ^ 2 * α ^ k| := by
      rw [abs_of_nonpos (by linarith)]; linarith
    exact h1.trans (htele ▸ Finset.abs_sum_le_sum_abs _ _)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hex_m : ∃ m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) ≤
      |∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| := by
    by_contra hno
    push Not at hno
    have hsum_lt : ∑ m : Fin k, |∑ x : ZMod p, ∑ d : ZMod p,
        ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| <
        ∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      · intro m _; exact hno m
    have hrhs : (∑ _m : Fin k, (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) =
        (1 / 2 : ℝ) * ((p : ℝ) ^ 2 * α ^ k) := by
      simp [Fintype.card_fin]; field_simp
    linarith
  obtain ⟨m, hm⟩ := hex_m
  let s : ℕ := k - 1
  have hsk : s + 1 = k := by omega
  let e : Fin (s + 1) ≃ Fin k := finCongr hsk
  let σ : Fin (s + 1) ≃ Fin (s + 1) := Equiv.swap (e.symm m) (Fin.last s)
  let c' : Fin (s + 1) → ZMod p := fun i => ((e (σ i)).val : ZMod p)
  have hc'_inj : Function.Injective c' := by
    intro i j hij
    have hi : (e (σ i)).val < p := lt_trans (e (σ i)).isLt hkp
    have hj : (e (σ j)).val < p := lt_trans (e (σ j)).isLt hkp
    have hval := congrArg ZMod.val hij
    rw [ZMod.val_natCast_of_lt hi, ZMod.val_natCast_of_lt hj] at hval
    exact σ.injective (e.injective (Fin.ext hval))
  let f' : Fin (s + 1) → ZMod p → ℝ := fun i y => g m (e (σ i)) y
  have hf'_bdd : ∀ i : Fin s, ∀ y : ZMod p, |f' i.castSucc y| ≤ 1 := by
    intro i y
    have hne : e (σ i.castSucc) ≠ m := by
      intro heq
      have h1 : σ i.castSucc = e.symm m := by rw [← heq, Equiv.symm_apply_apply]
      have h2 : i.castSucc = Fin.last s := by
        apply σ.injective; rw [h1, Equiv.swap_apply_right]
      exact (Fin.castSucc_lt_last i).ne h2
    dsimp [f', g]
    by_cases hlt : e (σ i.castSucc) < m
    · rw [if_pos hlt, abs_of_nonneg hα0]; exact hα1
    · rw [if_neg hlt, if_neg hne]; dsimp [indS]; split_ifs <;> norm_num
  have hf'_last : f' (Fin.last s) = f := by
    ext y
    have heq : e (σ (Fin.last s)) = m := by
      dsimp [σ]; rw [Equiv.swap_apply_right, Equiv.apply_symm_apply]
    dsimp [f', g]; rw [heq, if_neg (lt_irrefl _), if_pos rfl]
  have hsum_eq : (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin (s + 1), f' i (x + c' i * d)) =
      ∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d) := by
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro d _
    exact Fintype.prod_equiv (σ.trans e) _ _ (fun _ => rfl)
  have hvn_app := hvn s p (by omega) c' hc'_inj f' hf'_bdd
  rw [hf'_last, hsum_eq] at hvn_app
  have heven : Even (2 ^ s) := by
    rw [show s = (s - 1) + 1 by omega, pow_succ']; exact even_two_mul _
  have hnn_lhs : 0 ≤ (p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ)) :=
    div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg hα0 k)) (mul_nonneg (by norm_num) hk_pos.le)
  have hpow_le : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) ≤
      (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)) ^ (2 ^ s) := by
    calc ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)
        ≤ |∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)| ^ (2 ^ s) :=
          pow_le_pow_left₀ hnn_lhs hm (2 ^ s)
      _ = (∑ x : ZMod p, ∑ d : ZMod p, ∏ i : Fin k, g m i (x + (i.val : ZMod p) * d)) ^ (2 ^ s) :=
          heven.pow_abs _
  have hcomb := hpow_le.trans hvn_app
  have hexp_eq : 2 * (2 ^ s) = (2 ^ (s + 1) - s - 1) + k := by
    have hpow2 : 2 ^ (s + 1) = 2 * 2 ^ s := by rw [pow_succ']
    have hge : s + 1 ≤ 2 ^ (s + 1) := by
      have : s + 1 < 2 ^ (s + 1) := Nat.lt_two_pow_self
      omega
    omega
  have hlhs_rewrite : ((p : ℝ) ^ 2 * α ^ k / (2 * (k : ℝ))) ^ (2 ^ s) =
      (p : ℝ) ^ (2 ^ (s + 1) - s - 1) * ((p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ s)) := by
    rw [mul_div_assoc, mul_pow, ← pow_mul, hexp_eq, pow_add, mul_assoc]
  rw [hlhs_rewrite] at hcomb
  exact le_of_mul_le_mul_left hcomb (pow_pos hp_pos _)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1.H1 := by
  intro hvn hinv k hk
  obtain ⟨D, hD2, hbound⟩ := hinv k hk
  obtain ⟨P₀, hP₀⟩ := eventually_atTop.mp hbound
  refine ⟨D, by omega, eventually_atTop.mpr ⟨max (max P₀ (k + 2)) 4, fun m hm p hp_prime hp_ge A hAdens => ?_⟩⟩
  haveI : Fact p.Prime := ⟨hp_prime⟩
  have hp_ge_P0 : P₀ ≤ p := by
    have h1 : m < 4 ^ (m ^ D) := by
      have hm1 : m ≤ m ^ D := Nat.le_self_pow (by omega) m
      exact lt_of_le_of_lt hm1 (Nat.lt_pow_self (by norm_num : 1 < 4))
    have : P₀ ≤ m := (le_max_left P₀ (k + 2)).trans ((le_max_left _ 4).trans hm)
    omega
  have hp_gt_k : k < p := by
    have h1 : m < 4 ^ (m ^ D) := lt_of_le_of_lt (Nat.le_self_pow (by omega) m) (Nat.lt_pow_self (by norm_num : 1 < 4))
    have : k + 2 ≤ m := (le_max_right P₀ (k + 2)).trans ((le_max_left _ 4).trans hm)
    omega
  by_contra hno
  have hA_free : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ A) → d = 0 := by
    intro a d hAP; by_contra hd; exact hno ⟨a, d, hd, fun i hi => hAP ⟨i, hi⟩⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hα_ge : ((2 : ℝ) ^ m)⁻¹ ≤ (A.card : ℝ) / (p : ℝ) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hp_pos]
    have : (p : ℝ) ≤ (2 : ℝ) ^ m * (A.card : ℝ) := by exact_mod_cast hAdens
    linarith
  have hα2 : (2 : ℝ) ≤ (p : ℝ) * ((A.card : ℝ) / (p : ℝ)) ^ (k - 1) := by
    have hm4 : 4 ≤ m := (le_max_right _ 4).trans hm
    have hk_le_m : k ≤ m := by have := (le_max_right P₀ (k + 2)).trans ((le_max_left _ 4).trans hm); omega
    have hexp : 1 + m * (k - 1) ≤ 2 * m ^ D := by
      have h1 : m ^ 2 ≤ m ^ D := Nat.pow_le_pow_right (by omega) hD2
      have h2 : m * (k - 1) ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left m (by omega)
      have h3 : 1 ≤ m ^ 2 := by nlinarith
      omega
    have h2le_p : 2 * (2 ^ m) ^ (k - 1) ≤ p := by
      have h4 : 4 ^ (m ^ D) = 2 ^ (2 * m ^ D) := by rw [pow_mul]; norm_num
      have hpow : 2 * (2 ^ m) ^ (k - 1) = 2 ^ (1 + m * (k - 1)) := by
        rw [← pow_mul, pow_add, pow_one]
      rw [hpow]
      exact (Nat.pow_le_pow_right (by norm_num) hexp).trans (h4 ▸ hp_ge)
    have h2leR : 2 * ((2 : ℝ) ^ m) ^ (k - 1) ≤ (p : ℝ) := by exact_mod_cast h2le_p
    have hpow_lb : (((2 : ℝ) ^ m) ^ (k - 1))⁻¹ ≤ ((A.card : ℝ) / (p : ℝ)) ^ (k - 1) := by
      rw [← inv_pow]
      exact pow_le_pow_left₀ (by positivity) hα_ge (k - 1)
    calc (2 : ℝ) = (2 * ((2 : ℝ) ^ m) ^ (k - 1)) * (((2 : ℝ) ^ m) ^ (k - 1))⁻¹ := by field_simp [(by positivity : ((2 : ℝ) ^ m) ^ (k - 1) ≠ 0)]
      _ ≤ (p : ℝ) * ((A.card : ℝ) / (p : ℝ)) ^ (k - 1) := mul_le_mul h2leR hpow_lb (by positivity) hp_pos.le
  have hU := large_u_norm_of_free (k := k) (by omega) hp_gt_k hvn A hA_free hα2
  have hlt := hP₀ p hp_ge_P0 A hU
  -- Compare (p / 2^m) <= A.card < p * exp(-log(p)^(1/D)):
  -- Since p >= 4^(m^D), log p >= m^D * log 4 >= m^D, so log(p)^(1/D) >= m >= m * log 2!
  have hlog4 : (1 : ℝ) ≤ Real.log 4 := by
    have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log 4 := Real.log_le_log (Real.exp_pos 1) he.le
  have hlogp_ge : (m : ℝ) ^ D ≤ Real.log (p : ℝ) := by
    have h1 : (4 : ℝ) ^ (m ^ D) ≤ (p : ℝ) := by exact_mod_cast hp_ge
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow] at h2; push_cast at h2; nlinarith [show (0 : ℝ) ≤ (m : ℝ) ^ D by positivity]
  have hroot : (m : ℝ) ≤ Real.log (p : ℝ) ^ (1 / (D : ℝ)) := by
    have h1 := Real.rpow_le_rpow (by positivity) hlogp_ge (by positivity : (0 : ℝ) ≤ 1 / (D : ℝ))
    rw [← Real.rpow_natCast (m : ℝ) D, ← Real.rpow_mul (Nat.cast_nonneg m),
        mul_one_div_cancel (by positivity : (D : ℝ) ≠ 0), Real.rpow_one] at h1
    exact h1
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.exp_one_gt_d9
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) (by linarith)
      _ = 1 := Real.log_exp 1
  have hexp_le : Real.exp (-Real.log (p : ℝ) ^ (1 / (D : ℝ))) ≤ ((2 : ℝ) ^ m)⁻¹ := by
    have hinv : ((2 : ℝ) ^ m)⁻¹ = Real.exp (-(m : ℝ) * Real.log 2) := by
      rw [neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    rw [hinv]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hA_lb : (p : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ (A.card : ℝ) := by
    have : (p : ℝ) ≤ (2 : ℝ) ^ m * (A.card : ℝ) := by exact_mod_cast hAdens
    have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    calc (p : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ ((2 : ℝ) ^ m * (A.card : ℝ)) * ((2 : ℝ) ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right this (inv_nonneg.mpr h2m_pos.le)
      _ = (A.card : ℝ) := by field_simp [h2m_pos.ne']
  have hA_ub : (A.card : ℝ) < (p : ℝ) * ((2 : ℝ) ^ m)⁻¹ :=
    lt_of_lt_of_le hlt (mul_le_mul_of_nonneg_left hexp_le hp_pos.le)
  linarith

end OMA.R_Erdos142_erdos_142_variants_lower_R11_H2_R1_H1_R2
