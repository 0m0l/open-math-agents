import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2
-- Credit: @megasnappyjay

/-!
# Bertrand prime and Gowers U^(k-1) generalized von Neumann reduction for exponential-threshold k-AP density increment (k >= 6)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2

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

/-- Gowers `U^(k - 1)` inverse-to-subprogression step at exponential density thresholds (`k >= 6`). -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ (γ L K₀ B₀ : ℝ) (J₀ : ℕ), 0 < γ ∧ γ < 1 ∧ 0 < L ∧ 0 < K₀ ∧
    ∀ j : ℕ, J₀ ≤ j → ∀ (N p : ℕ) [Fact p.Prime] (S : Finset ℕ),
      2 ≤ N → 2 * N < p → p ≤ 4 * N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      (N : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) ≤ (S.card : ℝ) →
      K₀ * ((j + 1 : ℕ) : ℝ) ^ (1 - γ) + B₀ ≤ Real.log (Real.log (N : ℝ)) →
      let Smod : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
      let α : ℝ := (Smod.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ Smod then (1 : ℝ) else 0) - α
      (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
          ∏ ω : Fin (k - 1) → Bool,
            f (x + ∑ r : Fin (k - 1), if ω r then h r else 0) →
      ∃ a q M : ℕ, 0 < q ∧ 0 < M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
        (M : ℝ) * Real.exp (-(j : ℝ)) ≤
          ((Finset.Icc 1 M).filter fun i ↦ a + (i - 1) * q ∈ S).card ∧
        Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L / ((j + 1 : ℕ) : ℝ) ^ γ

lemma lift_zmod_ap {k N p : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p) {S : Finset ℕ}
    (hS : S ⊆ Finset.Icc 1 N)
    (hmod : ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i < k, a + (i : ZMod p) * d ∈ S.image (Nat.cast : ℕ → ZMod p)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ S := by
  classical
  obtain ⟨a, d, hd, hAP⟩ := hmod
  have hmem : ∀ i : ℕ, i < k → ∃ x ∈ S, (x : ZMod p) = a + (i : ZMod p) * d := by
    intro i hi
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp (hAP i hi)
    exact ⟨x, hx, he⟩
  choose! x hxS hxmod using hmem
  have hxbd : ∀ i < k, 1 ≤ x i ∧ x i ≤ N := fun i hi => Finset.mem_Icc.mp (hS (hxS i hi))
  have hx01 : x 0 ≠ x 1 := by
    intro heq
    have h0 := hxmod 0 (by omega)
    have h1 := hxmod 1 (by omega)
    rw [heq] at h0
    have : a + (0 : ℕ) * d = a + (1 : ℕ) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul] at this
    exact hd (by linear_combination -this)
  have hmid : ∀ i, i + 2 < k → 2 * x (i + 1) = x i + x (i + 2) := by
    intro i hi
    have h0 := hxmod i (by omega)
    have h1 := hxmod (i + 1) (by omega)
    have h2 := hxmod (i + 2) hi
    have hcong : ((2 * x (i + 1) : ℕ) : ZMod p) = ((x i + x (i + 2) : ℕ) : ZMod p) := by
      push_cast
      rw [h0, h1, h2]
      push_cast
      ring
    have hmod' := (ZMod.natCast_eq_natCast_iff' _ _ p).mp hcong
    have b0 := hxbd i (by omega)
    have b1 := hxbd (i + 1) (by omega)
    have b2 := hxbd (i + 2) hi
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod'
    exact hmod'
  rcases lt_or_gt_of_ne hx01 with hlt | hgt
  · refine ⟨x 0, x 1 - x 0, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j = x 0 + j * (x 1 - x 0) by
      rw [← hform i hi]; exact hxS i hi
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 1 - x 0) = m * (x 1 - x 0) + 2 * (x 1 - x 0) := by ring
        have : (m + 1) * (x 1 - x 0) = m * (x 1 - x 0) + (x 1 - x 0) := by ring
        omega
  · refine ⟨x (k - 1), x 0 - x 1, by omega, fun i hi => ?_⟩
    suffices hform : ∀ j, j < k → x j + j * (x 0 - x 1) = x 0 by
      have h1 := hform (k - 1 - i) (by omega)
      have h2 := hform (k - 1) (by omega)
      have heq : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by
        have hmul : (k - 1 - i) * (x 0 - x 1) + i * (x 0 - x 1) = (k - 1) * (x 0 - x 1) := by
          rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
        omega
      rw [heq]; exact hxS (k - 1 - i) (by omega)
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      match j with
      | 0 => simp
      | 1 => omega
      | m + 2 =>
        have hm0 := ih m (by omega) (by omega)
        have hm1 := ih (m + 1) (by omega) (by omega)
        have hm := hmid m hj
        have : (m + 2) * (x 0 - x 1) = m * (x 0 - x 1) + 2 * (x 0 - x 1) := by ring
        have : (m + 1) * (x 0 - x 1) = m * (x 0 - x 1) + (x 0 - x 1) := by ring
        omega

lemma embed_card_eq {N p : ℕ} (hp : 2 * N < p) {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N) :
    (S.image (Nat.cast : ℕ → ZMod p)).card = S.card := by
  refine Finset.card_image_of_injOn fun x hx y hy hxy => ?_
  have hxN : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hx)).2 (by omega)
  have hyN : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp (hS hy)).2 (by omega)
  have hmod := (ZMod.natCast_eq_natCast_iff' x y p).mp hxy
  rw [Nat.mod_eq_of_lt hxN, Nat.mod_eq_of_lt hyN] at hmod
  exact hmod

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

lemma large_u_norm_of_free {k p : ℕ} [Fact p.Prime] (hk : 5 ≤ k) (hkp : k < p)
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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro hvn hinc k hk
  obtain ⟨γ, L, K₀, B₀₂, J₀₂, hγ0, hγ1, hL0, hK0, hstep⟩ := hinc k hk
  have h1γ : 0 < 1 - γ := by linarith
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  let m : ℕ := ⌈1 / (1 - γ)⌉₊ + 1
  have hm_ge : 1 ≤ (1 - γ) * (m : ℝ) := by
    have h1 : 1 / (1 - γ) ≤ (m : ℝ) := by
      have := Nat.le_ceil (1 / (1 - γ))
      dsimp [m]; push_cast; linarith
    have := mul_le_mul_of_nonneg_left h1 h1γ.le
    rwa [mul_div_cancel₀ _ h1γ.ne'] at this
  have htend : Tendsto (fun x : ℝ => x ^ m * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m
  have hCpos : 0 < K₀ ^ m / (3 * ((k - 1 : ℕ) : ℝ)) := by positivity
  obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp ((tendsto_order.1 htend).2 _ hCpos)
  have hjtend : Tendsto (fun j : ℕ => K₀ * ((j + 1 : ℕ) : ℝ) ^ (1 - γ)) atTop atTop :=
    Tendsto.const_mul_atTop hK0
      ((tendsto_rpow_atTop h1γ).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp (hjtend.eventually_ge_atTop (max X₀ (Real.log (k : ℝ) + 2)))
  let B₀ : ℝ := max B₀₂ 1
  let J₀ : ℕ := max J₀₂ J₁
  refine ⟨γ, L, K₀, B₀, J₀, hγ0, hγ1, hL0, hK0, ?_⟩
  intro j hj N S hS hfree hdens hbud
  have hB₀2 : B₀₂ ≤ B₀ := le_max_left B₀₂ 1
  have hB₀1 : (1 : ℝ) ≤ B₀ := le_max_right B₀₂ 1
  have hj2 : J₀₂ ≤ j := le_trans (le_max_left J₀₂ J₁) hj
  have hj1 : J₁ ≤ j := le_trans (le_max_right J₀₂ J₁) hj
  set x : ℝ := K₀ * ((j + 1 : ℕ) : ℝ) ^ (1 - γ) with hxdef
  have hx_ge : max X₀ (Real.log (k : ℝ) + 2) ≤ x := hJ₁ j hj1
  have hx_pos : 0 < x := by positivity
  have hllN_ge : x + 1 ≤ Real.log (Real.log (N : ℝ)) := by linarith
  have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
  have hN_gt1 : 1 < N := by
    by_contra hle
    have hN01 : N = 0 ∨ N = 1 := by omega
    rcases hN01 with rfl | rfl <;> simp at hllN_pos
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast hN_gt1)
  have hlogN_ge_expx : Real.exp x ≤ Real.log (N : ℝ) := by
    have := Real.exp_le_exp.mpr (show x ≤ Real.log (Real.log (N : ℝ)) by linarith)
    rwa [Real.exp_log hlogN_pos] at this
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_lt_N : k < N := by
    have h1 : Real.log (k : ℝ) + 2 ≤ x := le_trans (le_max_right _ _) hx_ge
    have h2 : (k : ℝ) < Real.exp x := by
      have : Real.log (k : ℝ) < x := by linarith
      have := Real.exp_lt_exp.mpr this
      rwa [Real.exp_log (by positivity)] at this
    have h3 : (k : ℝ) < Real.log (N : ℝ) := lt_of_lt_of_le h2 hlogN_ge_expx
    have h4 : (k : ℝ) < (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hN_pos]
    exact_mod_cast h4
  have hScard_pos : 0 < S.card := by
    have hpos : (0 : ℝ) < (N : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) := by positivity
    have : (0 : ℝ) < (S.card : ℝ) := lt_of_lt_of_le hpos hdens
    exact_mod_cast this
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  let Smod : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hScard_eq : Smod.card = S.card := embed_card_eq hlo hS
  have hfree_mod : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ Smod) → d = 0 := by
    intro a d hAP
    by_contra hd
    exact hfree (lift_zmod_ap (by omega : 2 ≤ k) hlo hS ⟨a, d, hd, fun i hi => hAP ⟨i, hi⟩⟩)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : p ≤ 4 * N)
  have h2Np : 2 * (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo.le
  have hα_lb : (1 / 4 : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) ≤ (Smod.card : ℝ) / (p : ℝ) := by
    rw [hScard_eq, le_div_iff₀ hp_pos]
    calc (1 / 4 : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) * (p : ℝ)
        ≤ (1 / 4 : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) * (4 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hp4N (by positivity)
      _ = (N : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ)) := by ring
      _ ≤ (S.card : ℝ) := hdens
  have hlog4_lt2 : Real.log (4 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hkm1_le_logN : ((k - 1 : ℕ) : ℝ) * (Real.log 4 + ((j + 1 : ℕ) : ℝ)) ≤ Real.log (N : ℝ) := by
    have hj1_ge1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ j + 1)
    have hj_le_pow : ((j + 1 : ℕ) : ℝ) ≤ (((j + 1 : ℕ) : ℝ) ^ (1 - γ)) ^ m := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      conv_lhs => rw [← Real.rpow_one ((j + 1 : ℕ) : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hj1_ge1 hm_ge
    have hxm_eq : x ^ m = K₀ ^ m * (((j + 1 : ℕ) : ℝ) ^ (1 - γ)) ^ m := by
      rw [hxdef, mul_pow]
    have hsmall : x ^ m * Real.exp (-x) < K₀ ^ m / (3 * ((k - 1 : ℕ) : ℝ)) :=
      hX₀ x (le_trans (le_max_left _ _) hx_ge)
    have hxm_le : x ^ m ≤ (K₀ ^ m / (3 * ((k - 1 : ℕ) : ℝ))) * Real.exp x := by
      have := mul_lt_mul_of_pos_right hsmall (Real.exp_pos x)
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
      exact this.le
    have h3j_le : 3 * ((k - 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) ≤ Real.exp x := by
      have hKmp : 0 < K₀ ^ m := pow_pos hK0 m
      have h1 : K₀ ^ m * ((j + 1 : ℕ) : ℝ) ≤ x ^ m := by
        rw [hxm_eq]; exact mul_le_mul_of_nonneg_left hj_le_pow hKmp.le
      have h2 : K₀ ^ m * ((j + 1 : ℕ) : ℝ) ≤ (K₀ ^ m / (3 * ((k - 1 : ℕ) : ℝ))) * Real.exp x :=
        h1.trans hxm_le
      have h3 : (3 * ((k - 1 : ℕ) : ℝ)) * (K₀ ^ m * ((j + 1 : ℕ) : ℝ)) ≤ K₀ ^ m * Real.exp x := by
        have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 3 * ((k - 1 : ℕ) : ℝ))
        have hcancel : 3 * ((k - 1 : ℕ) : ℝ) * ((K₀ ^ m / (3 * ((k - 1 : ℕ) : ℝ))) * Real.exp x) =
            K₀ ^ m * Real.exp x := by
          have hne : (3 * ((k - 1 : ℕ) : ℝ)) ≠ 0 := by positivity
          field_simp [hne]
        rwa [hcancel] at hmul
      have h4 : K₀ ^ m * (3 * ((k - 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ)) ≤ K₀ ^ m * Real.exp x := by
        calc K₀ ^ m * (3 * ((k - 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ))
            = (3 * ((k - 1 : ℕ) : ℝ)) * (K₀ ^ m * ((j + 1 : ℕ) : ℝ)) := by ring
          _ ≤ K₀ ^ m * Real.exp x := h3
      exact le_of_mul_le_mul_left h4 hKmp
    have hlin : Real.log 4 + ((j + 1 : ℕ) : ℝ) ≤ 3 * ((j + 1 : ℕ) : ℝ) := by linarith
    have hstep1 : ((k - 1 : ℕ) : ℝ) * (Real.log 4 + ((j + 1 : ℕ) : ℝ)) ≤
        3 * ((k - 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlin hkm1_pos.le
      calc ((k - 1 : ℕ) : ℝ) * (Real.log 4 + ((j + 1 : ℕ) : ℝ))
          ≤ ((k - 1 : ℕ) : ℝ) * (3 * ((j + 1 : ℕ) : ℝ)) := this
        _ = 3 * ((k - 1 : ℕ) : ℝ) * ((j + 1 : ℕ) : ℝ) := by ring
    exact (hstep1.trans h3j_le).trans hlogN_ge_expx
  have hα2 : (2 : ℝ) ≤ (p : ℝ) * ((Smod.card : ℝ) / (p : ℝ)) ^ (k - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) hα_lb (k - 1)
    have h1 : (2 * (N : ℝ)) * ((1 / 4 : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ))) ^ (k - 1) ≤
        (p : ℝ) * ((Smod.card : ℝ) / (p : ℝ)) ^ (k - 1) :=
      mul_le_mul h2Np hpow (by positivity) hp_pos.le
    refine le_trans ?_ h1
    have hexp_le : (4 * Real.exp (((j + 1 : ℕ) : ℝ))) ^ (k - 1) ≤ (N : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hkm1_le_logN
      rw [Real.exp_log hN_pos, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num)] at hexp
      exact hexp
    have hrew : (2 * (N : ℝ)) * ((1 / 4 : ℝ) * Real.exp (-((j + 1 : ℕ) : ℝ))) ^ (k - 1) =
        2 * (N : ℝ) / (4 * Real.exp (((j + 1 : ℕ) : ℝ))) ^ (k - 1) := by
      rw [one_div, Real.exp_neg, ← mul_inv, inv_pow, ← div_eq_mul_inv]
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith
  have hus := large_u_norm_of_free (by omega : 5 ≤ k) (by omega : k < p) hvn Smod hfree_mod hα2
  exact hstep j hj2 N p S (by omega) hlo (by omega) hS hScard_pos hdens (by linarith) hus

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2
