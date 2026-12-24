import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R1.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R1.H2
-- Credit: @megasnappyjay

/-!
# Bertrand prime, Gowers U^(k-1) generalized von Neumann, and subprogression rigidity reduction for k-AP potential descent (k >= 6)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H2_R2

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

/-- Gowers `U^(k - 1)` inverse-to-subprogression potential descent without strict length drop (`k >= 6`). -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ (α ν c L K₀ T₀ B₀ : ℝ), 0 ≤ α ∧ α < ν ∧ ν < 1 ∧ 0 < c ∧ 0 < L ∧ 0 < K₀ ∧
    ∀ (N p : ℕ) [Fact p.Prime] (S : Finset ℕ),
      2 ≤ N → 2 * N < p → p ≤ 4 * N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      let Smod : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
      let δ : ℝ := (Smod.card : ℝ) / (p : ℝ)
      let f : ZMod p → ℝ := fun x => (if x ∈ Smod then (1 : ℝ) else 0) - δ
      (p : ℝ) ^ k * (δ ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
          ∏ ω : Fin (k - 1) → Bool,
            f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) →
      let lp := max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))
      T₀ < lp → B₀ ≤ Real.log (Real.log (N : ℝ)) - K₀ * lp ^ (1 - (ν - α) / 2) →
      ∃ a q M : ℕ, 0 < q ∧ 2 ≤ M ∧
        (∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N) ∧
        let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
        let u := max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ)))
        0 < U.card ∧ u + c * lp ^ ν ≤ lp ∧
          Real.log (Real.log (N : ℝ)) - Real.log (Real.log (M : ℝ)) ≤ L * lp ^ α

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

lemma subprog_lt_of_strict_density {N M a q : ℕ} {S : Finset ℕ}
    (hN : 2 ≤ N) (hS : S ⊆ Finset.Icc 1 N) (hM : 2 ≤ M) (hq : 0 < q)
    (hfit : ∀ i ∈ Finset.Icc 1 M, a + (i - 1) * q ∈ Finset.Icc 1 N)
    (hstrict :
      let U := (Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)
      max 2 (Real.log (2 * (M : ℝ) / (U.card : ℝ))) <
        max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ)))) :
    M < N := by
  have ha1 : 1 ≤ a := by
    have h1 := Finset.mem_Icc.mp (hfit 1 (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩))
    simpa using h1.1
  have hMN_end : a + (M - 1) * q ≤ N :=
    (Finset.mem_Icc.mp (hfit M (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))).2
  have hMleN : M ≤ N := by
    have : M - 1 ≤ (M - 1) * q := Nat.le_mul_of_pos_right (M - 1) hq
    omega
  rcases hMleN.eq_or_lt with rfl | hlt
  · exfalso
    have hq1 : q = 1 := by
      by_contra hqne
      have hq2 : 2 ≤ q := by omega
      have : 2 * (M - 1) ≤ (M - 1) * q := by nlinarith
      omega
    subst hq1
    have haeq : a = 1 := by omega
    subst haeq
    have hUeq : (Finset.Icc 1 M).filter (fun i ↦ 1 + (i - 1) * 1 ∈ S) = S := by
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hi, hmem⟩
        have h1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have heq : 1 + (i - 1) * 1 = i := by omega
        rwa [heq] at hmem
      · intro hi
        have hIcc := hS hi
        have h1 : 1 ≤ i := (Finset.mem_Icc.mp hIcc).1
        refine ⟨hIcc, ?_⟩
        have heq : 1 + (i - 1) * 1 = i := by omega
        rwa [heq]
    dsimp only at hstrict
    rw [hUeq] at hstrict
    exact lt_irrefl _ hstrict
  · exact hlt

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1.H2 := by
  intro hvn hinc k hk
  obtain ⟨α, ν, c, L, K₀, T₀, B₀₂, hα0, hαν, hν1, hc0, hL0, hK0, hstep⟩ := hinc k hk
  let β : ℝ := 1 - (ν - α) / 2
  have hβ0 : 0 < β := by dsimp [β]; linarith
  let A : ℝ := 1 / β
  have hA0 : 0 < A := by positivity
  have hβA : β * A = 1 := by dsimp [A]; field_simp [hβ0.ne']
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  let nA : ℕ := ⌈A⌉₊
  have htend : Tendsto (fun y : ℝ => y ^ nA * Real.exp (-y)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero nA
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.mp
    ((tendsto_order.1 htend).2 (K₀ ^ A / (2 * ((k - 1 : ℕ) : ℝ))) (by positivity))
  let Y₀ : ℝ := max (max 2 Y₁)
    (max (Real.log (2 * ((k - 1 : ℕ) : ℝ) * Real.log 2) + 1)
         (Real.log (Real.log ((k + 2 : ℕ) : ℝ)) + 1))
  let B₀ : ℝ := max B₀₂ Y₀
  refine ⟨α, ν, c, L, K₀, T₀, B₀, hα0, hαν, hν1, hc0, hL0, hK0, ?_⟩
  intro N S hN hS hcard hfree lp hT hbud
  have hlp2 : (2 : ℝ) ≤ lp := le_max_left _ _
  have hlp0 : 0 < lp := by linarith
  have hlpβ0 : 0 ≤ lp ^ β := Real.rpow_nonneg hlp0.le β
  have hY₀_ge2 : 2 ≤ Y₀ := le_trans (le_max_left 2 Y₁) (le_max_left _ _)
  have hB₀_ge_Y₀ : Y₀ ≤ B₀ := le_max_right B₀₂ Y₀
  have hB₀_ge_B₀₂ : B₀₂ ≤ B₀ := le_max_left B₀₂ Y₀
  set y : ℝ := Real.log (Real.log (N : ℝ)) with hydef
  have hy_ge_B₀ : B₀ ≤ y := by
    have hKnonneg : 0 ≤ K₀ * lp ^ β := mul_nonneg hK0.le hlpβ0
    dsimp [β] at hKnonneg
    linarith
  have hy_ge_Y₀ : Y₀ ≤ y := hB₀_ge_Y₀.trans hy_ge_B₀
  have hy_ge_Y₁ : Y₁ ≤ y := (le_trans (le_max_right 2 Y₁) (le_max_left _ _)).trans hy_ge_Y₀
  have hk2_lt_N : k + 2 < N := by
    have hlogk : Real.log (Real.log ((k + 2 : ℕ) : ℝ)) < y := by
      have := le_trans (le_max_right (Real.log (2 * ((k - 1 : ℕ) : ℝ) * Real.log 2) + 1)
        (Real.log (Real.log ((k + 2 : ℕ) : ℝ)) + 1)) (le_max_right (max 2 Y₁) _)
      linarith
    have hlogkpos : 0 < Real.log ((k + 2 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < k + 2))
    have hlogNpos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have h1 : Real.log ((k + 2 : ℕ) : ℝ) < Real.log (N : ℝ) :=
      (Real.log_lt_log_iff hlogkpos hlogNpos).mp hlogk
    have h2 : ((k + 2 : ℕ) : ℝ) < (N : ℝ) :=
      (Real.log_lt_log_iff (by positivity) (by exact_mod_cast (by omega : 0 < N))).mp h1
    exact_mod_cast h2
  have hexpy : Real.exp y = Real.log (N : ℝ) := by
    rw [hydef, Real.exp_log (Real.log_pos (by exact_mod_cast (by omega : 1 < N)))]
  have hlp_le_logN : lp ≤ Real.log (N : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) := by
    have h1 : K₀ * lp ^ β ≤ y := by dsimp [β]; linarith
    have h2 : lp ^ β ≤ y / K₀ := (le_div_iff₀' hK0).mpr h1
    have h3 : lp ≤ (y / K₀) ^ A := by
      have := Real.rpow_le_rpow hlpβ0 h2 hA0.le
      rw [← Real.rpow_mul hlp0.le, hβA, Real.rpow_one] at this
      exact this
    have h4 : (y / K₀) ^ A = y ^ A / K₀ ^ A := Real.div_rpow (by linarith) hK0.le A
    have h5 : y ^ A * Real.exp (-y) ≤ K₀ ^ A / (2 * ((k - 1 : ℕ) : ℝ)) := by
      have hy1 : (1 : ℝ) ≤ y := by linarith
      have hpow_le : y ^ A ≤ y ^ nA := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hy1 (Nat.le_ceil A)
      exact (mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos (-y)).le).trans (hY₁ y hy_ge_Y₁).le
    have h6 : y ^ A ≤ (K₀ ^ A / (2 * ((k - 1 : ℕ) : ℝ))) * Real.exp y := by
      have := mul_le_mul_of_nonneg_right h5 (Real.exp_pos y).le
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at this
      exact this
    have hKA0 : 0 < K₀ ^ A := Real.rpow_pos_of_pos hK0 A
    rw [h4] at h3; rw [hexpy] at h6
    have h7 : y ^ A / K₀ ^ A ≤ Real.log (N : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) := by
      rw [div_le_iff₀ hKA0]
      calc y ^ A ≤ (K₀ ^ A / (2 * ((k - 1 : ℕ) : ℝ))) * Real.log (N : ℝ) := h6
        _ = Real.log (N : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) * K₀ ^ A := by ring
    exact h3.trans h7
  have hlog2_le : Real.log 2 ≤ Real.log (N : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) := by
    have hpos : 0 < 2 * ((k - 1 : ℕ) : ℝ) * Real.log 2 := by positivity
    have hlt : Real.log (2 * ((k - 1 : ℕ) : ℝ) * Real.log 2) < y := by
      have := le_trans (le_max_left (Real.log (2 * ((k - 1 : ℕ) : ℝ) * Real.log 2) + 1)
        (Real.log (Real.log ((k + 2 : ℕ) : ℝ)) + 1)) (le_max_right (max 2 Y₁) _)
      linarith
    have hexp := Real.exp_lt_exp.mpr hlt
    rw [Real.exp_log hpos, hexpy] at hexp
    rw [le_div_iff₀ (by positivity : 0 < 2 * ((k - 1 : ℕ) : ℝ))]
    linarith
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  let Smod : Finset (ZMod p) := S.image (Nat.cast : ℕ → ZMod p)
  have hScard_eq : Smod.card = S.card := embed_card_eq hlo hS
  have hfree_mod : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ Smod) → d = 0 := by
    intro a d hAP
    by_contra hd
    exact hfree (lift_zmod_ap (by omega : 2 ≤ k) hlo hS ⟨a, d, hd, fun i hi => hAP ⟨i, hi⟩⟩)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hcard
  have hS_lb : 2 * (N : ℝ) * Real.exp (-lp) ≤ (S.card : ℝ) := by
    have hlogle : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ lp := le_max_right _ _
    have hexp := Real.exp_le_exp.mpr hlogle
    rw [Real.exp_log (by positivity)] at hexp
    have hmul := (div_le_iff₀ hS_pos).mp hexp
    have h1 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-lp)).le
    have h2 : Real.exp (-lp) * (Real.exp lp * (S.card : ℝ)) = (S.card : ℝ) := by
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  have hα_lb : (1 / 2 : ℝ) * Real.exp (-lp) ≤ (Smod.card : ℝ) / (p : ℝ) := by
    rw [hScard_eq, le_div_iff₀ hp_pos]
    have hp4 : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : p ≤ 4 * N)
    calc (1 / 2 : ℝ) * Real.exp (-lp) * (p : ℝ)
        ≤ (1 / 2 : ℝ) * Real.exp (-lp) * (4 * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hp4 (by positivity)
      _ = 2 * (N : ℝ) * Real.exp (-lp) := by ring
      _ ≤ (S.card : ℝ) := hS_lb
  have hα2 : (2 : ℝ) ≤ (p : ℝ) * ((Smod.card : ℝ) / (p : ℝ)) ^ (k - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) hα_lb (k - 1)
    have h2Np : 2 * (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo.le
    have h1 : (2 * (N : ℝ)) * ((1 / 2 : ℝ) * Real.exp (-lp)) ^ (k - 1) ≤
        (p : ℝ) * ((Smod.card : ℝ) / (p : ℝ)) ^ (k - 1) :=
      mul_le_mul h2Np hpow (by positivity) hp_pos.le
    refine le_trans ?_ h1
    have hlog_bd : ((k - 1 : ℕ) : ℝ) * (lp + Real.log 2) ≤ Real.log (N : ℝ) := by
      have hsum : lp + Real.log 2 ≤ Real.log (N : ℝ) / ((k - 1 : ℕ) : ℝ) := by
        have := add_le_add hlp_le_logN hlog2_le
        have hhalf : Real.log (N : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) +
            Real.log (N : ℝ) / (2 * ((k - 1 : ℕ) : ℝ)) =
            Real.log (N : ℝ) / ((k - 1 : ℕ) : ℝ) := by
          field_simp [hkm1_pos.ne']; ring
        linarith
      exact (le_div_iff₀' hkm1_pos).mp hsum
    have hexp_ge : (2 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * lp) ≤ (N : ℝ) := by
      have he := Real.exp_le_exp.mpr hlog_bd
      rw [Real.exp_log hN_pos, Real.exp_nat_mul, Real.exp_add, Real.exp_log (by norm_num)] at he
      calc (2 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * lp)
          = (2 : ℝ) ^ (k - 1) * (Real.exp lp) ^ (k - 1) := by rw [Real.exp_nat_mul]
        _ = (Real.exp lp * 2) ^ (k - 1) := by rw [mul_pow, mul_comm]
        _ ≤ (N : ℝ) := he
    have hrew : (2 * (N : ℝ)) * ((1 / 2 : ℝ) * Real.exp (-lp)) ^ (k - 1) =
        2 * (N : ℝ) / ((2 : ℝ) ^ (k - 1) * Real.exp (((k - 1 : ℕ) : ℝ) * lp)) := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_neg, Real.exp_neg, one_div, inv_pow, ← mul_inv,
        ← div_eq_mul_inv]
    rw [hrew, le_div_iff₀ (by positivity)]
    linarith
  have hus := large_u_norm_of_free (by omega : 5 ≤ k) (by omega : k < p) hvn Smod hfree_mod hα2
  obtain ⟨a, q, M, hq, hM2, hfit, hUcard, hdrop, hloss⟩ :=
    hstep N p S hN hlo (by omega) hS hcard hus hT (by linarith)
  have hMltN : M < N := by
    have hstrict : max 2 (Real.log (2 * (M : ℝ) /
        (((Finset.Icc 1 M).filter (fun i ↦ a + (i - 1) * q ∈ S)).card : ℝ))) < lp := by
      have hpos : 0 < c * lp ^ ν := mul_pos hc0 (Real.rpow_pos_of_pos hlp0 ν)
      linarith
    exact subprog_lt_of_strict_density hN hS hM2 hq hfit hstrict
  exact ⟨a, q, M, hq, hM2, hMltN, hfit, hUcard, hdrop, hloss⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R1_H2_R2
