import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1.R3 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R1.H1.R4.H1
-- Credit: @megasnappyjay

/-!
# Bertrand prime and Gowers U^(k-1) generalized von Neumann reduction for nilsequence patch correlation (k >= 4)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R3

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

/-- Quantitative Gowers `U^(k-1)` inverse theorem producing a correlated polynomial nilsequence patch (`k >= 4`). -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k → ∃ (s : ℕ) (ν c B D p₀ C₁ : ℝ), 0 < ν ∧ ν < 1 ∧ 0 < c ∧ 0 ≤ B ∧ 0 ≤ D ∧
    ∀ (N q : ℕ) [Fact q.Prime] (S : Finset ℕ) (p : ℝ),
      2 ≤ N → 2 * N < q → q ≤ 4 * N → S ⊆ Finset.Icc 1 N → 0 < S.card →
      let Smod : Finset (ZMod q) := S.image (Nat.cast : ℕ → ZMod q)
      let α : ℝ := (Smod.card : ℝ) / (q : ℝ)
      let f : ZMod q → ℝ := fun x => (if x ∈ Smod then (1 : ℝ) else 0) - α
      (q : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
        ∑ x : ZMod q, ∑ h : Fin (k - 1) → ZMod q,
          ∏ ω : Fin (k - 1) → Bool,
            f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) →
      p = max 2 (Real.log (2 * (N : ℝ) / (S.card : ℝ))) →
      p₀ ≤ p → p ^ (1 - ν / 2) + C₁ ≤ Real.log (Real.log (N : ℝ)) →
      ∃ (d M a r : ℕ) (U G : ℝ) (w : Fin d → ℕ)
        (P : (i : Fin d) → MvPolynomial (Unit ⊕ Fin i.val) ℝ)
        (Φ : (Fin d → ℝ) → ℝ) (L : NNReal),
        (∀ i, 1 ≤ w i ∧ w i ≤ s) ∧ Monotone w ∧
        (∀ i, P i ∈ MvPolynomial.restrictSupport ℝ
          {m | Finsupp.weight (Sum.elim (fun _ : Unit ↦ (1 : ℕ))
            (fun j : Fin i.val ↦ w ⟨j.val, lt_trans j.isLt i.isLt⟩)) m ≤ w i}) ∧
        (∀ x, 0 ≤ Φ x ∧ Φ x ≤ 1) ∧ (∀ x, Φ x ≠ 0 → ∀ i, |x i| ≤ 1 / 4) ∧
        LipschitzWith L Φ ∧
        0 < r ∧ (∀ n < M, a + r * n ∈ Finset.Icc 1 N) ∧ 1 ≤ U ∧
        Real.log (N : ℝ) - U ≤ Real.log (M : ℝ) ∧ (L : ℝ) + 1 ≤ Real.exp U ∧
        Real.log ((d : ℝ) + 1) ≤ B * Real.log (2 + p) ∧
        Real.log U ≤ D * p ^ (1 / 4 : ℝ) * Real.log (2 + p) ∧
        0 < G ∧ c * p ^ ν ≤ Real.log G ∧
        Real.exp (-U) ≤ (∑ n ∈ Finset.range M,
          ((if a + r * n ∈ S then (1 : ℝ) else 0) - G * ((S.card : ℝ) / (N : ℝ))) *
            ∑' b : Fin d → ℤ, Φ (fun i ↦ (b i : ℝ) - MvPolynomial.aeval
              (Sum.elim (fun _ : Unit ↦ (n : ℝ))
                (fun j : Fin i.val ↦ (b ⟨j.val, lt_trans j.isLt i.isLt⟩ : ℝ))) (P i))) /
          (M : ℝ)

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

lemma large_u_norm_of_free {k p : ℕ} [Fact p.Prime] (hk : 4 ≤ k) (hkp : k < p)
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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4.H1 := by
  intro hvn hinc k hk
  obtain ⟨s, ν, c, B, D, p₀₂, C₁₂, hν0, hν1, hc0, hB0, hD0, hstep⟩ := hinc k hk
  let C₁ : ℝ := max C₁₂ 0
  let p₀ : ℝ := max p₀₂ ((12 * ((k : ℝ) + 2)) ^ 2 + 4)
  refine ⟨s, ν, c, B, D, p₀, C₁, hν0, hν1, hc0, hB0, hD0, ?_⟩
  intro N S p hN hS hScard hfree hp_eq hp0 hbud
  have hp02 : p₀₂ ≤ p := le_trans (le_max_left _ _) hp0
  have hp_big : (12 * ((k : ℝ) + 2)) ^ 2 + 4 ≤ p := le_trans (le_max_right _ _) hp0
  have hp_ge2 : (2 : ℝ) ≤ p := by rw [hp_eq]; exact le_max_left _ _
  have hp_pos : 0 < p := by linarith
  have hC₁2 : C₁₂ ≤ C₁ := le_max_left _ _
  have hC₁0 : 0 ≤ C₁ := le_max_right _ _
  set x : ℝ := p ^ (1 - ν / 2) with hxdef
  have hx_nn : 0 ≤ x := Real.rpow_nonneg hp_pos.le _
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - ν / 2 := by linarith
  have hp1 : (1 : ℝ) ≤ p := by linarith
  have hsqrt_le_x : p ^ (1 / 2 : ℝ) ≤ x := Real.rpow_le_rpow_of_exponent_le hp1 hhalf_le
  have hsqrt_ge : 12 * ((k : ℝ) + 2) ≤ p ^ (1 / 2 : ℝ) := by
    have h1 : (12 * ((k : ℝ) + 2)) ^ 2 ≤ p := by linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [show ((12 * ((k : ℝ) + 2)) ^ 2) ^ (1 / 2 : ℝ) = 12 * ((k : ℝ) + 2) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num] at h2
    exact h2
  have hx3_ge : 12 * ((k : ℝ) + 2) * p ≤ x ^ 3 := by
    have h1 : (p ^ (1 / 2 : ℝ)) ^ 3 ≤ x ^ 3 := pow_le_pow_left₀ (by positivity) hsqrt_le_x 3
    have h2 : (p ^ (1 / 2 : ℝ)) ^ 3 = p ^ (1 / 2 : ℝ) * p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
      norm_num
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hp_pos, Real.rpow_one]
    have h3 : 12 * ((k : ℝ) + 2) * p ≤ p ^ (1 / 2 : ℝ) * p :=
      mul_le_mul_of_nonneg_right hsqrt_ge hp_pos.le
    linarith
  have hx3_le_exp : x ^ 3 / 6 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_nn 4
    have hexpand : ∑ i ∈ Finset.range 4, x ^ i / (i.factorial : ℝ) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
      simp [Finset.sum_range_succ, Nat.factorial]
    rw [hexpand] at hsum
    have hsq : 0 ≤ x ^ 2 / 2 := by positivity
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN_ge_expx : Real.exp x ≤ Real.log (N : ℝ) := by
    have h1 : x ≤ Real.log (Real.log (N : ℝ)) := by linarith
    have := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log hlogN_pos] at this
  have h2kp_le_logN : 2 * ((k : ℝ) + 2) * p ≤ Real.log (N : ℝ) := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_lt_N : k < N := by
    have h1 : (k : ℝ) < Real.log (N : ℝ) := by nlinarith
    have h2 : (k : ℝ) < (N : ℝ) := by linarith [Real.log_le_sub_one_of_pos hN_pos]
    exact_mod_cast h2
  obtain ⟨q, hq_prime, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact q.Prime := ⟨hq_prime⟩
  let Smod : Finset (ZMod q) := S.image (Nat.cast : ℕ → ZMod q)
  have hScard_eq : Smod.card = S.card := embed_card_eq hlo hS
  have hfree_mod : ∀ a d : ZMod q, (∀ i : Fin k, a + (i.val : ZMod q) * d ∈ Smod) → d = 0 := by
    intro a d hAP
    by_contra hd
    exact hfree (lift_zmod_ap (by omega : 2 ≤ k) hlo hS ⟨a, d, hd, fun i hi => hAP ⟨i, hi⟩⟩)
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hScard
  have hlog4r_le : Real.log (4 * (N : ℝ) / (S.card : ℝ)) ≤ 2 * p := by
    have hsplit : Real.log (4 * (N : ℝ) / (S.card : ℝ)) =
        Real.log 2 + Real.log (2 * (N : ℝ) / (S.card : ℝ)) := by
      have heq : 4 * (N : ℝ) / (S.card : ℝ) = 2 * (2 * (N : ℝ) / (S.card : ℝ)) := by ring
      rw [heq, Real.log_mul (by norm_num) (by positivity)]
    have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hlog2r_le : Real.log (2 * (N : ℝ) / (S.card : ℝ)) ≤ p := by rw [hp_eq]; exact le_max_right _ _
    linarith
  have hkm1_le : ((k - 1 : ℕ) : ℝ) * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ≤ Real.log (N : ℝ) := by
    have hkm1k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) + 2 := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
      linarith
    have h1 : ((k - 1 : ℕ) : ℝ) * Real.log (4 * (N : ℝ) / (S.card : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) * (2 * p) :=
      mul_le_mul_of_nonneg_left hlog4r_le (by positivity)
    have h2 : ((k - 1 : ℕ) : ℝ) * (2 * p) ≤ 2 * ((k : ℝ) + 2) * p := by nlinarith
    linarith
  have hq4N : (q : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : q ≤ 4 * N)
  have h2Nq : 2 * (N : ℝ) ≤ (q : ℝ) := by exact_mod_cast hlo.le
  have hα_lb : (S.card : ℝ) / (4 * (N : ℝ)) ≤ (Smod.card : ℝ) / (q : ℝ) := by
    rw [hScard_eq]; exact div_le_div_of_nonneg_left hS_pos.le hq_pos hq4N
  have hα2 : (2 : ℝ) ≤ (q : ℝ) * ((Smod.card : ℝ) / (q : ℝ)) ^ (k - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) hα_lb (k - 1)
    have h1 : (2 * (N : ℝ)) * ((S.card : ℝ) / (4 * (N : ℝ))) ^ (k - 1) ≤
        (q : ℝ) * ((Smod.card : ℝ) / (q : ℝ)) ^ (k - 1) :=
      mul_le_mul h2Nq hpow (by positivity) hq_pos.le
    refine le_trans ?_ h1
    have hpow_le_N : (4 * (N : ℝ) / (S.card : ℝ)) ^ (k - 1) ≤ (N : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hkm1_le
      rw [Real.exp_log hN_pos] at hexp
      have heq : Real.exp (((k - 1 : ℕ) : ℝ) * Real.log (4 * (N : ℝ) / (S.card : ℝ))) =
          (4 * (N : ℝ) / (S.card : ℝ)) ^ (k - 1) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rwa [heq] at hexp
    have hpos_r : (0 : ℝ) < (4 * (N : ℝ) / (S.card : ℝ)) ^ (k - 1) := by positivity
    have hrew : (2 * (N : ℝ)) * ((S.card : ℝ) / (4 * (N : ℝ))) ^ (k - 1) =
        2 * (N : ℝ) / (4 * (N : ℝ) / (S.card : ℝ)) ^ (k - 1) := by
      rw [div_pow, div_pow, div_div_eq_mul_div]; ring
    rw [hrew, le_div_iff₀ hpos_r]
    linarith
  have hus := large_u_norm_of_free hk (by omega : k < q) hvn Smod hfree_mod hα2
  exact hstep N q S p hN hlo (by omega) hS hScard hus hp_eq hp02 (by linarith)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R1_H1_R4_H1_R3
