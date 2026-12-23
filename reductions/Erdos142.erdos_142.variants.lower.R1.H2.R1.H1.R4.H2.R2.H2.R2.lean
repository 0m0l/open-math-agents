import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R2.H2.R2 of step Erdos142.erdos_142.variants.lower.R1.H2.R1.H1.R4.H2.R2.H2
-- Credit: @megasnappyjay

/-!
# Bertrand prime and Gowers U^(k-1) generalized von Neumann reduction for polylogarithmic k-AP density increment on range N (k >= 6)
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R2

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

/-- Gowers `U^(k-1)` inverse-to-subprogression polylogarithmic density increment on `Finset.range N` (`k >= 5`). -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k →
    ∃ (C c : ℝ) (B q : ℕ), 1 ≤ C ∧ 0 < c ∧ c ≤ 1 ∧ 0 < B ∧
      ∀ (N p : ℕ) [Fact p.Prime] (A : Finset ℕ),
        2 ≤ N → 2 * N < p → p ≤ 4 * N → A ⊆ Finset.range N → 0 < A.card →
        C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N : ℝ) →
        let E : Finset (ZMod p) := A.image (Nat.cast : ℕ → ZMod p)
        let α : ℝ := (E.card : ℝ) / (p : ℝ)
        let f : ZMod p → ℝ := fun x => (if x ∈ E then (1 : ℝ) else 0) - α
        (p : ℝ) ^ k * (α ^ k / (2 * (k : ℝ))) ^ (2 ^ (k - 1)) ≤
          ∑ x : ZMod p, ∑ h : Fin (k - 1) → ZMod p,
            ∏ ω : Fin (k - 1) → Bool,
              f (x + ∑ j : Fin (k - 1), if ω j then h j else 0) →
        ∃ (a d N' : ℕ), 0 < d ∧ 0 < N' ∧
          a + (N' - 1) * d < N ∧
          Real.log (N : ℝ) - C * (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ B ≤ Real.log (N' : ℝ) ∧
          (1 + c / (2 + Real.log ((N : ℝ) / (A.card : ℝ))) ^ q) * ((A.card : ℝ) / (N : ℝ)) ≤
            (((Finset.range N').filter (fun i => a + i * d ∈ A)).card : ℝ) / (N' : ℝ)

lemma embed_range_card_eq {N p : ℕ} (hp : 2 * N < p) {A : Finset ℕ} (hA : A ⊆ Finset.range N) :
    (A.image (Nat.cast : ℕ → ZMod p)).card = A.card := by
  haveI : NeZero p := ⟨by omega⟩
  apply Finset.card_image_of_injOn
  intro x hx y hy hxy
  have hx' : x < N := Finset.mem_range.mp (hA hx)
  have hy' : y < N := Finset.mem_range.mp (hA hy)
  have hval := congrArg ZMod.val hxy
  simpa [ZMod.val_natCast_of_lt (by omega : x < p), ZMod.val_natCast_of_lt (by omega : y < p)] using hval

lemma lift_zmod_ap_range {k N p : ℕ} (hk : 2 ≤ k) (hp : 2 * N < p)
    {A : Finset ℕ} (hA : A ⊆ Finset.range N)
    (hmod : ∃ x d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < k → x + (i : ZMod p) * d ∈ A.image (Nat.cast : ℕ → ZMod p)) :
    ∃ a d : ℕ, 0 < d ∧ ∀ i : Fin k, a + i.val * d ∈ A := by
  haveI : NeZero p := ⟨by omega⟩
  rcases hmod with ⟨x, d, hd, hAP⟩
  have hval_mem : ∀ i < k, ∃ m ∈ A, (m : ZMod p) = x + (i : ZMod p) * d := fun i hi => by
    rcases Finset.mem_image.mp (hAP i hi) with ⟨m, hmA, hmeq⟩
    exact ⟨m, hmA, hmeq⟩
  choose f hfA hfeq using hval_mem
  have hf_lt : ∀ i (hi : i < k), f i hi < N := fun i hi => Finset.mem_range.mp (hA (hfA i hi))
  have hne : f 0 (by omega) ≠ f 1 (by omega) := by
    intro heq
    have h0 := hfeq 0 (by omega); have h1 := hfeq 1 (by omega)
    rw [heq] at h0
    have h01 : x + ((0 : ℕ) : ZMod p) * d = x + ((1 : ℕ) : ZMod p) * d := h0.symm.trans h1
    simp only [Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul] at h01
    exact hd (add_left_cancel (h01.symm.trans (add_zero x).symm))
  by_cases hlt : f 0 (by omega) < f 1 (by omega)
  · refine ⟨f 0 (by omega), f 1 (by omega) - f 0 (by omega), by omega, fun ⟨i, hi⟩ => ?_⟩
    have hstep : ∀ j (hj : j < k), f j hj = f 0 (by omega) + j * (f 1 (by omega) - f 0 (by omega)) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj' : j < k := by omega
        have hprev := ih hj'
        have hdiff_mod : ((f (j + 1) hj : ℕ) : ZMod p) + (f 0 (by omega) : ZMod p) =
            ((f j hj' : ℕ) : ZMod p) + (f 1 (by omega) : ZMod p) := by
          rw [hfeq (j + 1) hj, hfeq 0 (by omega), hfeq j hj', hfeq 1 (by omega)]
          push_cast; ring
        have hval := congrArg ZMod.val hdiff_mod
        have hL : f (j + 1) hj + f 0 (by omega) < p := by
          have := hf_lt (j + 1) hj; have := hf_lt 0 (by omega); omega
        have hR : f j hj' + f 1 (by omega) < p := by
          have := hf_lt j hj'; have := hf_lt 1 (by omega); omega
        rw [← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast_of_lt hL, ZMod.val_natCast_of_lt hR] at hval
        have h_eq : f (j + 1) hj = f j hj' + (f 1 (by omega) - f 0 (by omega)) := by omega
        rw [h_eq, hprev]; ring
    rw [← hstep i hi]
    exact hfA i hi
  · have hgt : f 1 (by omega) < f 0 (by omega) := by omega
    have hstep : ∀ j (hj : j < k), f j hj + j * (f 0 (by omega) - f 1 (by omega)) = f 0 (by omega) := by
      intro j
      induction j with
      | zero => intro _; simp
      | succ j ih =>
        intro hj
        have hj' : j < k := by omega
        have hprev := ih hj'
        have hdiff_mod : ((f (j + 1) hj : ℕ) : ZMod p) + (f 0 (by omega) : ZMod p) =
            ((f j hj' : ℕ) : ZMod p) + (f 1 (by omega) : ZMod p) := by
          rw [hfeq (j + 1) hj, hfeq 0 (by omega), hfeq j hj', hfeq 1 (by omega)]
          push_cast; ring
        have hval := congrArg ZMod.val hdiff_mod
        have hL : f (j + 1) hj + f 0 (by omega) < p := by
          have := hf_lt (j + 1) hj; have := hf_lt 0 (by omega); omega
        have hR : f j hj' + f 1 (by omega) < p := by
          have := hf_lt j hj'; have := hf_lt 1 (by omega); omega
        rw [← Nat.cast_add, ← Nat.cast_add, ZMod.val_natCast_of_lt hL, ZMod.val_natCast_of_lt hR] at hval
        have h_eq : f (j + 1) hj + (f 0 (by omega) - f 1 (by omega)) = f j hj' := by omega
        have hmul : (j + 1) * (f 0 (by omega) - f 1 (by omega)) =
            (f 0 (by omega) - f 1 (by omega)) + j * (f 0 (by omega) - f 1 (by omega)) := by ring
        rw [hmul, ← add_assoc, h_eq, hprev]
    refine ⟨f (k - 1) (by omega), f 0 (by omega) - f 1 (by omega), by omega, fun ⟨i, hi⟩ => ?_⟩
    have hlast := hstep (k - 1) (by omega)
    have hi' : k - 1 - i < k := by omega
    have hcur := hstep (k - 1 - i) hi'
    have hkey : f (k - 1) (by omega) + i * (f 0 (by omega) - f 1 (by omega)) = f (k - 1 - i) hi' := by
      have hsum : (k - 1 - i) + i = k - 1 := by omega
      have hmul : (k - 1 - i) * (f 0 (by omega) - f 1 (by omega)) +
          i * (f 0 (by omega) - f 1 (by omega)) =
          (k - 1) * (f 0 (by omega) - f 1 (by omega)) := by rw [← add_mul, hsum]
      omega
    rw [hkey]
    exact hfA (k - 1 - i) hi'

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

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2.H2 := by
  intro hvn hinc k hk
  obtain ⟨C₂, c, B, q, hC₂, hc0, hc1, hB, hstep⟩ := hinc k hk
  let C : ℝ := max C₂ (k : ℝ)
  have hC1 : 1 ≤ C := le_trans (by exact_mod_cast (by omega : 1 ≤ k)) (le_max_right C₂ (k : ℝ))
  refine ⟨C, c, B, q, hC1, hc0, hc1, hB, ?_⟩
  intro N A hA hAcard hscale hnok
  have hAleN : A.card ≤ N := by
    calc A.card ≤ (Finset.range N).card := Finset.card_le_card hA
      _ = N := Finset.card_range N
  have hN_pos_nat : 0 < N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos_nat
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hAcard
  have hratio_ge1 : (1 : ℝ) ≤ (N : ℝ) / (A.card : ℝ) := by
    rw [one_le_div hA_pos]; exact_mod_cast hAleN
  have hlogr_nn : 0 ≤ Real.log ((N : ℝ) / (A.card : ℝ)) := Real.log_nonneg hratio_ge1
  set L : ℝ := 2 + Real.log ((N : ℝ) / (A.card : ℝ)) with hLdef
  have hL_ge2 : (2 : ℝ) ≤ L := by linarith
  have hL_le_LB : L ≤ L ^ B := by
    have h1 : L ^ 1 ≤ L ^ B := pow_le_pow_right₀ (by linarith) hB
    simpa using h1
  have hk_le_C : (k : ℝ) ≤ C := le_max_right C₂ (k : ℝ)
  have hk_lt_N : k < N := by
    have h1 : (k : ℝ) ≤ Real.log (N : ℝ) := by
      have : (k : ℝ) * 1 ≤ C * L ^ B := mul_le_mul hk_le_C (by linarith) (by norm_num) (by linarith)
      linarith
    have hek : Real.exp (k : ℝ) ≤ (N : ℝ) := by
      have := Real.exp_le_exp.mpr h1; rwa [Real.exp_log hN_pos] at this
    have hgt : (k : ℝ) < Real.exp (k : ℝ) := by
      linarith [Real.add_one_lt_exp (by positivity : (k : ℝ) ≠ 0)]
    have : (k : ℝ) < (N : ℝ) := lt_of_lt_of_le hgt hek
    exact_mod_cast this
  have hlog4_lt2 : Real.log (4 : ℝ) < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he := Real.exp_one_gt_d9
    have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith
  have hkm1_log4r : ((k - 1 : ℕ) : ℝ) * Real.log (4 * (N : ℝ) / (A.card : ℝ)) ≤ Real.log (N : ℝ) := by
    have hsplit : Real.log (4 * (N : ℝ) / (A.card : ℝ)) = Real.log 4 + Real.log ((N : ℝ) / (A.card : ℝ)) := by
      rw [mul_div_assoc, Real.log_mul (by norm_num) (by positivity)]
    have hleL : Real.log (4 * (N : ℝ) / (A.card : ℝ)) ≤ L := by linarith
    have hkm1k : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : k - 1 ≤ k)
    have h1 : ((k - 1 : ℕ) : ℝ) * Real.log (4 * (N : ℝ) / (A.card : ℝ)) ≤ ((k - 1 : ℕ) : ℝ) * L :=
      mul_le_mul_of_nonneg_left hleL (by positivity)
    have h2 : ((k - 1 : ℕ) : ℝ) * L ≤ C * L ^ B :=
      mul_le_mul (hkm1k.trans hk_le_C) hL_le_LB (by linarith) (by linarith)
    linarith
  have hscale₂ : C₂ * L ^ B ≤ Real.log (N : ℝ) := by
    have hC₂C : C₂ ≤ C := le_max_left C₂ (k : ℝ)
    have : C₂ * L ^ B ≤ C * L ^ B := mul_le_mul_of_nonneg_right hC₂C (by positivity)
    linarith
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 * N) (by omega)
  haveI : Fact p.Prime := ⟨hp⟩
  let E : Finset (ZMod p) := A.image (Nat.cast : ℕ → ZMod p)
  have hEcard : E.card = A.card := embed_range_card_eq hlo hA
  have hfree_mod : ∀ a d : ZMod p, (∀ i : Fin k, a + (i.val : ZMod p) * d ∈ E) → d = 0 := by
    intro a d hAP
    by_contra hd
    exact hnok (lift_zmod_ap_range (by omega : 2 ≤ k) hlo hA ⟨a, d, hd, fun i hi => hAP ⟨i, hi⟩⟩)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp4N : (p : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (by omega : p ≤ 4 * N)
  have h2Np : 2 * (N : ℝ) ≤ (p : ℝ) := by exact_mod_cast hlo.le
  have hα_lb : (A.card : ℝ) / (4 * (N : ℝ)) ≤ (E.card : ℝ) / (p : ℝ) := by
    rw [hEcard]; exact div_le_div_of_nonneg_left hA_pos.le hp_pos hp4N
  have hα2 : (2 : ℝ) ≤ (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ (k - 1) := by
    have hpow := pow_le_pow_left₀ (by positivity) hα_lb (k - 1)
    have h1 : (2 * (N : ℝ)) * ((A.card : ℝ) / (4 * (N : ℝ))) ^ (k - 1) ≤
        (p : ℝ) * ((E.card : ℝ) / (p : ℝ)) ^ (k - 1) :=
      mul_le_mul h2Np hpow (by positivity) hp_pos.le
    refine le_trans ?_ h1
    have hpow_le_N : (4 * (N : ℝ) / (A.card : ℝ)) ^ (k - 1) ≤ (N : ℝ) := by
      have hexp := Real.exp_le_exp.mpr hkm1_log4r
      rw [Real.exp_log hN_pos] at hexp
      have heq : Real.exp (((k - 1 : ℕ) : ℝ) * Real.log (4 * (N : ℝ) / (A.card : ℝ))) =
          (4 * (N : ℝ) / (A.card : ℝ)) ^ (k - 1) := by
        rw [Real.exp_nat_mul, Real.exp_log (by positivity)]
      rwa [heq] at hexp
    have hpos_r : (0 : ℝ) < (4 * (N : ℝ) / (A.card : ℝ)) ^ (k - 1) := by positivity
    have hrew : (2 * (N : ℝ)) * ((A.card : ℝ) / (4 * (N : ℝ))) ^ (k - 1) =
        2 * (N : ℝ) / (4 * (N : ℝ) / (A.card : ℝ)) ^ (k - 1) := by
      rw [div_pow, div_pow, div_div_eq_mul_div]; ring
    rw [hrew, le_div_iff₀ hpos_r]
    linarith
  have hus := large_u_norm_of_free (by omega : 5 ≤ k) (by omega : k < p) hvn E hfree_mod hα2
  obtain ⟨a, d, N', hd, hN', hfit, hloss, hdens⟩ :=
    hstep N p A (by omega) hlo (by omega) hA hAcard hscale₂ hus
  have hloss' : Real.log (N : ℝ) - C * L ^ B ≤ Real.log (N' : ℝ) := by
    have hC₂C : C₂ ≤ C := le_max_left C₂ (k : ℝ)
    have : C₂ * L ^ B ≤ C * L ^ B := mul_le_mul_of_nonneg_right hC₂C (by positivity)
    linarith
  exact ⟨a, d, N', hd, hN', hfit, hloss', hdens⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R1_H1_R4_H2_R2_H2_R2
