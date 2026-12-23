import OMAReductions.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1
import Mathlib
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f4913899974cb826773031cdde13485a048ba2e7/proofs/Erdos5.erdos_5.variants.merikoski_measure.R1.H1.R1.H1.R2.H1.R1.H3.lean

-- Credit: @bigdegenenergy

/-!
Proof of the discrete multidimensional Maynard-Tao-Merikoski variational simplex
profile theorem via truncated harmonic profiles and finite-sum second-moment concentration.
-/

namespace OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H4

open Finset Real
open scoped BigOperators

noncomputable def harm (T : ℕ) : ℝ :=
  ∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ)

lemma harm_ge_one {T : ℕ} (hT : 1 ≤ T) : 1 ≤ harm T := by
  dsimp [harm]
  have hmem : (1 : ℕ) ∈ Icc 1 T := mem_Icc.mpr ⟨le_rfl, hT⟩
  have hle : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ ∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ) :=
    Finset.single_le_sum (f := fun s : ℕ => (1 : ℝ) / (s : ℝ)) (fun s _ => by positivity) hmem
  have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) = 1 := by norm_num
  rwa [h1] at hle

lemma harm_pos {T : ℕ} (hT : 1 ≤ T) : 0 < harm T :=
  lt_of_lt_of_le zero_lt_one (harm_ge_one hT)

lemma harm_pow_two_ge (m : ℕ) : 1 + (m : ℝ) / 2 ≤ harm (2 ^ m) := by
  induction m with
  | zero =>
    dsimp [harm]
    norm_num
  | succ n ih =>
    let P : ℕ := 2 ^ n
    let Q : ℕ := 2 ^ (n + 1)
    have hpow1 : 1 ≤ P := Nat.one_le_pow n 2 (by norm_num)
    have hQP : Q = 2 * P := by dsimp [P, Q]; rw [pow_succ']
    have hsplit : Icc 1 Q = Icc 1 P ∪ Ioc P Q := by
      ext x
      simp only [mem_union, mem_Icc, mem_Ioc]
      omega
    have hdisj : Disjoint (Icc 1 P) (Ioc P Q) :=
      Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [mem_Icc, mem_Ioc] at h1 h2
        omega
    have htail : (1 / 2 : ℝ) ≤ ∑ s ∈ Ioc P Q, (1 : ℝ) / (s : ℝ) := by
      have hterm : ∀ s ∈ Ioc P Q, (1 : ℝ) / (Q : ℝ) ≤ (1 : ℝ) / (s : ℝ) := by
        intro s hs
        have hs_pos : (0 : ℝ) < (s : ℝ) := by
          exact_mod_cast (show 0 < s by simp only [mem_Ioc] at hs; omega)
        have hs_hi : (s : ℝ) ≤ (Q : ℝ) := by
          exact_mod_cast (mem_Ioc.mp hs).2
        exact one_div_le_one_div_of_le hs_pos hs_hi
      have hsum_ge := Finset.sum_le_sum hterm
      rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul] at hsum_ge
      have hsub : Q - P = P := by omega
      rw [hsub] at hsum_ge
      have hhalf : (P : ℝ) * ((1 : ℝ) / (Q : ℝ)) = 1 / 2 := by
        have hPpos : (0 : ℝ) < (P : ℝ) := by exact_mod_cast hpow1
        have hQR : (Q : ℝ) = 2 * (P : ℝ) := by exact_mod_cast hQP
        rw [hQR]
        field_simp [hPpos.ne']
      linarith
    change 1 + ((n + 1 : ℕ) : ℝ) / 2 ≤ ∑ s ∈ Icc 1 Q, (1 : ℝ) / (s : ℝ)
    change 1 + (n : ℝ) / 2 ≤ ∑ s ∈ Icc 1 P, (1 : ℝ) / (s : ℝ) at ih
    rw [hsplit, Finset.sum_union hdisj]
    push_cast
    linarith

lemma sum_inv_sq_le_two {T : ℕ} (hT : 1 ≤ T) :
    (∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ) ^ 2) ≤ 2 - 1 / (T : ℝ) := by
  induction T, hT using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hsplit : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : n + 1 ∉ Icc 1 n := by simp only [mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    have hdiff : 0 ≤ 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1) ^ 2 := by
      rw [show 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1) ^ 2 =
          1 / ((n : ℝ) * ((n : ℝ) + 1) ^ 2) by field_simp; ring]
      positivity
    linarith

noncomputable def prof (T s : ℕ) : ℝ :=
  if s = 0 then 1
  else if s ≤ T then 1 / (Real.sqrt (2 * harm T) * (s : ℝ))
  else 0

lemma prof_nonneg (T s : ℕ) : 0 ≤ prof T s := by
  dsimp [prof]
  split_ifs <;> positivity

lemma prof_zero (T : ℕ) : prof T 0 = 1 := rfl

lemma prof_gt_zero {T s : ℕ} (hs : T < s) : prof T s = 0 := by
  dsimp [prof]
  have hs0 : s ≠ 0 := by omega
  have hnot : ¬ s ≤ T := by omega
  rw [if_neg hs0, if_neg hnot]

lemma sum_fin_eq_zero_add_Icc {T k : ℕ} (hTk : T ≤ k) (f : ℕ → ℝ)
    (hzero : ∀ s : ℕ, T < s → f s = 0) :
    (∑ s : Fin (k + 1), f s.val) = f 0 + ∑ s ∈ Icc 1 T, f s := by
  rw [Fin.sum_univ_eq_sum_range f (k + 1)]
  have hsub : Icc 0 T ⊆ range (k + 1) := by
    intro s hs
    rw [mem_range]
    have := (mem_Icc.mp hs).2
    omega
  have hvan : ∀ s ∈ range (k + 1), s ∉ Icc 0 T → f s = 0 := by
    intro s _ hnot
    rw [mem_Icc] at hnot
    exact hzero s (by omega)
  rw [← Finset.sum_subset hsub hvan]
  have hins : Icc 0 T = insert 0 (Icc 1 T) := by
    ext x
    simp only [mem_Icc, mem_insert]
    omega
  have h0not : (0 : ℕ) ∉ Icc 1 T := by simp only [mem_Icc]; omega
  rw [hins, Finset.sum_insert h0not]

noncomputable def s1 (T : ℕ) : ℝ :=
  1 + harm T / Real.sqrt (2 * harm T)

noncomputable def s2 (T : ℕ) : ℝ :=
  1 + (1 / (2 * harm T)) * (∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ) ^ 2)

lemma sum_prof_eq_s1 {T k : ℕ} (hTk : T ≤ k) :
    (∑ s : Fin (k + 1), prof T s.val) = s1 T := by
  rw [sum_fin_eq_zero_add_Icc hTk (prof T) (fun _ hs => prof_gt_zero hs)]
  dsimp [s1]
  rw [prof_zero]
  congr 1
  have hrhs : harm T / Real.sqrt (2 * harm T) =
      ∑ s ∈ Icc 1 T, 1 / (Real.sqrt (2 * harm T) * (s : ℝ)) := by
    dsimp [harm]
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
  have hsT : s ≤ T := (mem_Icc.mp hs).2
  dsimp [prof]
  rw [if_neg (by omega : s ≠ 0), if_pos hsT]

lemma sum_prof_sq_eq_s2 {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ s : Fin (k + 1), (prof T s.val) ^ 2) = s2 T := by
  rw [sum_fin_eq_zero_add_Icc hTk (fun s => (prof T s) ^ 2)
    (fun s hs => by rw [prof_gt_zero hs]; ring)]
  dsimp [s2]
  rw [prof_zero, one_pow]
  congr 1
  rw [Finset.mul_sum]
  have h2h_pos : 0 < 2 * harm T := by linarith [harm_pos hT1]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
  have hsT : s ≤ T := (mem_Icc.mp hs).2
  dsimp [prof]
  rw [if_neg (by omega : s ≠ 0), if_pos hsT, div_pow, one_pow, mul_pow,
    Real.sq_sqrt h2h_pos.le]
  ring

lemma s2_ge_one {T : ℕ} (hT1 : 1 ≤ T) : 1 ≤ s2 T := by
  dsimp [s2]
  have hh := harm_pos hT1
  have hnn : 0 ≤ (1 / (2 * harm T)) * (∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ) ^ 2) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  linarith

lemma s2_le_two {T : ℕ} (hT1 : 1 ≤ T) : s2 T ≤ 2 := by
  dsimp [s2]
  have hh1 : 1 ≤ harm T := harm_ge_one hT1
  have hsq : (∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ) ^ 2) ≤ 2 := by
    have h := sum_inv_sq_le_two hT1
    have hpos : 0 ≤ 1 / (T : ℝ) := by positivity
    linarith
  have h1 : 1 / (2 * harm T) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hsq_nn : 0 ≤ ∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ) ^ 2 :=
    Finset.sum_nonneg fun _ _ => by positivity
  nlinarith

lemma s1_sq_div_s2_ge {T : ℕ} (hT1 : 1 ≤ T) :
    harm T / 4 ≤ (s1 T) ^ 2 / s2 T := by
  have hh_pos : 0 < harm T := harm_pos hT1
  have hs2_pos : 0 < s2 T := lt_of_lt_of_le zero_lt_one (s2_ge_one hT1)
  have hs2_le : s2 T ≤ 2 := s2_le_two hT1
  have hs1_ge : harm T / Real.sqrt (2 * harm T) ≤ s1 T := by dsimp [s1]; linarith
  have hquot_nn : 0 ≤ harm T / Real.sqrt (2 * harm T) := by positivity
  have hs1_sq : harm T / 2 ≤ (s1 T) ^ 2 := by
    have hsq := pow_le_pow_left₀ hquot_nn hs1_ge 2
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * harm T)] at hsq
    have hrew : (harm T) ^ 2 / (2 * harm T) = harm T / 2 := by
      field_simp [hh_pos.ne']
    linarith
  rw [le_div_iff₀ hs2_pos]
  nlinarith

lemma sum_first_moment {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ s : Fin (k + 1), (s.val : ℝ) * (prof T s.val) ^ 2) = 1 / 2 := by
  rw [sum_fin_eq_zero_add_Icc hTk (fun s => (s : ℝ) * (prof T s) ^ 2)
    (fun s hs => by rw [prof_gt_zero hs]; ring)]
  simp only [Nat.cast_zero, zero_mul, zero_add]
  have hh_pos : 0 < harm T := harm_pos hT1
  have h2h_pos : 0 < 2 * harm T := by linarith
  have hcongr : (∑ s ∈ Icc 1 T, (s : ℝ) * (prof T s) ^ 2) =
      (1 / (2 * harm T)) * ∑ s ∈ Icc 1 T, (1 : ℝ) / (s : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hsT : s ≤ T := (mem_Icc.mp hs).2
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    dsimp [prof]
    rw [if_neg (by omega : s ≠ 0), if_pos hsT, div_pow, one_pow, mul_pow,
      Real.sq_sqrt h2h_pos.le]
    field_simp [h2h_pos.ne', hs_pos.ne']
  rw [hcongr]
  change (1 / (2 * harm T)) * harm T = 1 / 2
  field_simp [hh_pos.ne']

lemma sum_second_moment_le {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ s : Fin (k + 1), (s.val : ℝ) ^ 2 * (prof T s.val) ^ 2) ≤ (T : ℝ) := by
  rw [sum_fin_eq_zero_add_Icc hTk (fun s => (s : ℝ) ^ 2 * (prof T s) ^ 2)
    (fun s hs => by rw [prof_gt_zero hs]; ring)]
  simp only [Nat.cast_zero, sq, zero_mul, zero_add]
  have hh1 : 1 ≤ harm T := harm_ge_one hT1
  have h2h_pos : 0 < 2 * harm T := by linarith
  have hterm : ∀ s ∈ Icc 1 T, (s : ℝ) * (s : ℝ) * (prof T s * prof T s) ≤ 1 := by
    intro s hs
    have hs1 : 1 ≤ s := (mem_Icc.mp hs).1
    have hsT : s ≤ T := (mem_Icc.mp hs).2
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs1
    dsimp [prof]
    rw [if_neg (by omega : s ≠ 0), if_pos hsT]
    have heq : (s : ℝ) * (s : ℝ) *
        (1 / (Real.sqrt (2 * harm T) * (s : ℝ)) * (1 / (Real.sqrt (2 * harm T) * (s : ℝ)))) =
        1 / (Real.sqrt (2 * harm T) ^ 2) := by
      field_simp [hs_pos.ne', (Real.sqrt_pos.mpr h2h_pos).ne']
    rw [heq, Real.sq_sqrt h2h_pos.le]
    exact div_le_one_of_le₀ (by linarith) h2h_pos.le
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_const, Nat.card_Icc, show T + 1 - 1 = T by omega, nsmul_eq_mul, mul_one] at hsum
  exact hsum

noncomputable def wMass (T k : ℕ) (t : Fin k → Fin (k + 1)) : ℝ :=
  ∏ l : Fin k, (prof T (t l).val) ^ 2

lemma wMass_nonneg (T k : ℕ) (t : Fin k → Fin (k + 1)) : 0 ≤ wMass T k t :=
  Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma sum_prod_coord {k : ℕ} (f : Fin k → Fin (k + 1) → ℝ) :
    (∑ t : Fin k → Fin (k + 1), ∏ l : Fin k, f l (t l)) =
      ∏ l : Fin k, ∑ s : Fin (k + 1), f l s :=
  (Fintype.prod_sum f).symm

lemma prod_ite_one {k : ℕ} (l₀ : Fin k) (A : ℝ) :
    (∏ l : Fin k, if l = l₀ then (1 : ℝ) else A) = A ^ (k - 1) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ l₀), if_pos rfl, one_mul]
  have hcongr : (∏ l ∈ univ.erase l₀, if l = l₀ then (1 : ℝ) else A) =
      ∏ _l ∈ univ.erase l₀, A :=
    Finset.prod_congr rfl fun l hl => if_neg (mem_erase.mp hl).1
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (mem_univ l₀), Finset.card_fin]

lemma prod_ite_two {k : ℕ} (hk : 2 ≤ k) {i j : Fin k} (hij : i ≠ j) (A : ℝ) :
    (∏ l : Fin k, if l = i ∨ l = j then (1 : ℝ) else A) = A ^ (k - 2) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), if_pos (Or.inl rfl), one_mul]
  have hj_mem : j ∈ (univ : Finset (Fin k)).erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
  rw [← Finset.mul_prod_erase (univ.erase i) _ hj_mem, if_pos (Or.inr rfl), one_mul]
  have hcongr : (∏ l ∈ (univ.erase i).erase j, if l = i ∨ l = j then (1 : ℝ) else A) =
      ∏ _l ∈ (univ.erase i).erase j, A :=
    Finset.prod_congr rfl fun l hl => by
      have hlj : l ≠ j := (mem_erase.mp hl).1
      have hli : l ≠ i := (mem_erase.mp (mem_erase.mp hl).2).1
      exact if_neg (by tauto)
  rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem hj_mem,
    Finset.card_erase_of_mem (mem_univ i), Finset.card_fin,
    show k - 1 - 1 = k - 2 by omega]

lemma sum_wMass {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ t : Fin k → Fin (k + 1), wMass T k t) = (s2 T) ^ k := by
  dsimp [wMass]
  rw [sum_prod_coord (fun _ s => (prof T s.val) ^ 2)]
  simp_rw [sum_prof_sq_eq_s2 hT1 hTk]
  rw [Finset.prod_const, Finset.card_fin]

lemma sum_zero_indicator (T k : ℕ) :
    (∑ s : Fin (k + 1), if s.val = 0 then (prof T s.val) ^ 2 else 0) = 1 := by
  let z0 : Fin (k + 1) := ⟨0, Nat.zero_lt_succ k⟩
  have hcongr : (∑ s : Fin (k + 1), if s.val = 0 then (prof T s.val) ^ 2 else 0) =
      ∑ s : Fin (k + 1), if s = z0 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s.val = 0
    · have hsz : s = z0 := Fin.ext hs
      rw [if_pos hs, if_pos hsz, hs, prof_zero, one_pow]
    · have hsz : s ≠ z0 := fun h => hs (congrArg Fin.val h)
      rw [if_neg hs, if_neg hsz]
  rw [hcongr, Finset.sum_ite_eq' univ z0 (fun _ => (1 : ℝ)), if_pos (mem_univ z0)]

lemma sum_wMass_fix1 {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) (l₀ : Fin k) :
    (∑ t : Fin k → Fin (k + 1), if (t l₀).val = 0 then wMass T k t else 0) =
      (s2 T) ^ (k - 1) := by
  let f : Fin k → Fin (k + 1) → ℝ := fun l s =>
    if l = l₀ then (if s.val = 0 then (prof T s.val) ^ 2 else 0) else (prof T s.val) ^ 2
  have hpt : ∀ t : Fin k → Fin (k + 1),
      (if (t l₀).val = 0 then wMass T k t else 0) = ∏ l : Fin k, f l (t l) := by
    intro t
    by_cases ht0 : (t l₀).val = 0
    · rw [if_pos ht0]
      dsimp [wMass, f]
      refine Finset.prod_congr rfl fun l _ => ?_
      by_cases hll : l = l₀
      · subst hll; rw [if_pos rfl, if_pos ht0]
      · rw [if_neg hll]
    · rw [if_neg ht0]
      symm
      refine Finset.prod_eq_zero (mem_univ l₀) ?_
      dsimp [f]
      rw [if_pos rfl, if_neg ht0]
  simp_rw [hpt]
  rw [sum_prod_coord f]
  have hinner : ∀ l : Fin k, (∑ s : Fin (k + 1), f l s) = if l = l₀ then 1 else s2 T := by
    intro l
    dsimp [f]
    by_cases hll : l = l₀
    · simp_rw [if_pos hll]; exact sum_zero_indicator T k
    · simp_rw [if_neg hll]; exact sum_prof_sq_eq_s2 hT1 hTk
  simp_rw [hinner]
  exact prod_ite_one l₀ (s2 T)

lemma sum_wMass_fix2 {T k : ℕ} (hk : 2 ≤ k) (hT1 : 1 ≤ T) (hTk : T ≤ k)
    {i j : Fin k} (hij : i ≠ j) :
    (∑ t : Fin k → Fin (k + 1),
      if (t i).val = 0 ∧ (t j).val = 0 then wMass T k t else 0) =
      (s2 T) ^ (k - 2) := by
  let f : Fin k → Fin (k + 1) → ℝ := fun l s =>
    if l = i ∨ l = j then (if s.val = 0 then (prof T s.val) ^ 2 else 0) else (prof T s.val) ^ 2
  have hpt : ∀ t : Fin k → Fin (k + 1),
      (if (t i).val = 0 ∧ (t j).val = 0 then wMass T k t else 0) =
        ∏ l : Fin k, f l (t l) := by
    intro t
    by_cases hti : (t i).val = 0
    · by_cases htj : (t j).val = 0
      · rw [if_pos ⟨hti, htj⟩]
        dsimp [wMass, f]
        refine Finset.prod_congr rfl fun l _ => ?_
        by_cases hli : l = i
        · subst hli; rw [if_pos (Or.inl rfl), if_pos hti]
        · by_cases hlj : l = j
          · subst hlj; rw [if_pos (Or.inr rfl), if_pos htj]
          · rw [if_neg (by tauto)]
      · rw [if_neg (fun h => htj h.2)]
        symm
        refine Finset.prod_eq_zero (mem_univ j) ?_
        dsimp [f]; rw [if_pos (Or.inr rfl), if_neg htj]
    · rw [if_neg (fun h => hti h.1)]
      symm
      refine Finset.prod_eq_zero (mem_univ i) ?_
      dsimp [f]; rw [if_pos (Or.inl rfl), if_neg hti]
  simp_rw [hpt]
  rw [sum_prod_coord f]
  have hinner : ∀ l : Fin k, (∑ s : Fin (k + 1), f l s) = if l = i ∨ l = j then 1 else s2 T := by
    intro l
    dsimp [f]
    by_cases hl : l = i ∨ l = j
    · simp_rw [if_pos hl]; exact sum_zero_indicator T k
    · simp_rw [if_neg hl]; exact sum_prof_sq_eq_s2 hT1 hTk
  simp_rw [hinner]
  exact prod_ite_two hk hij (s2 T)

noncomputable def mu1 (T : ℕ) : ℝ :=
  (1 / 2 : ℝ) / s2 T

lemma sum_centered_1d {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ s : Fin (k + 1), ((s.val : ℝ) - mu1 T) * (prof T s.val) ^ 2) = 0 := by
  have hrew : (∑ s : Fin (k + 1), ((s.val : ℝ) - mu1 T) * (prof T s.val) ^ 2) =
      (∑ s : Fin (k + 1), (s.val : ℝ) * (prof T s.val) ^ 2) -
        mu1 T * (∑ s : Fin (k + 1), (prof T s.val) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, sum_first_moment hT1 hTk, sum_prof_sq_eq_s2 hT1 hTk]
  dsimp [mu1]
  have hs2_pos : 0 < s2 T := lt_of_lt_of_le zero_lt_one (s2_ge_one hT1)
  rw [div_mul_cancel₀ _ hs2_pos.ne']
  ring

lemma sum_centered_sq_1d_le {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ s : Fin (k + 1), ((s.val : ℝ) - mu1 T) ^ 2 * (prof T s.val) ^ 2) ≤
      (T : ℝ) * s2 T := by
  have hrew : (∑ s : Fin (k + 1), ((s.val : ℝ) - mu1 T) ^ 2 * (prof T s.val) ^ 2) =
      (∑ s : Fin (k + 1), (s.val : ℝ) ^ 2 * (prof T s.val) ^ 2) -
        2 * mu1 T * (∑ s : Fin (k + 1), (s.val : ℝ) * (prof T s.val) ^ 2) +
        (mu1 T) ^ 2 * (∑ s : Fin (k + 1), (prof T s.val) ^ 2) := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew, sum_first_moment hT1 hTk, sum_prof_sq_eq_s2 hT1 hTk]
  have hs2_ge1 : 1 ≤ s2 T := s2_ge_one hT1
  have hs2_pos : 0 < s2 T := lt_of_lt_of_le zero_lt_one hs2_ge1
  have hsub_nn : 0 ≤ 2 * mu1 T * (1 / 2 : ℝ) - (mu1 T) ^ 2 * s2 T := by
    dsimp [mu1]
    have heq : 2 * ((1 / 2 : ℝ) / s2 T) * (1 / 2 : ℝ) - ((1 / 2 : ℝ) / s2 T) ^ 2 * s2 T =
        (1 / 4 : ℝ) / s2 T := by
      field_simp [hs2_pos.ne']
      ring
    rw [heq]
    positivity
  have h2m := sum_second_moment_le hT1 hTk
  have hT_le : (T : ℝ) ≤ (T : ℝ) * s2 T := le_mul_of_one_le_right (Nat.cast_nonneg T) hs2_ge1
  linarith

lemma sum_centered_cross {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k)
    {a b : Fin k} (hab : a ≠ b) :
    (∑ t : Fin k → Fin (k + 1),
      (((t a).val : ℝ) - mu1 T) * (((t b).val : ℝ) - mu1 T) * wMass T k t) = 0 := by
  let f : Fin k → Fin (k + 1) → ℝ := fun l s =>
    (if l = a then ((s.val : ℝ) - mu1 T)
     else if l = b then ((s.val : ℝ) - mu1 T) else 1) * (prof T s.val) ^ 2
  have hpt : ∀ t : Fin k → Fin (k + 1),
      (((t a).val : ℝ) - mu1 T) * (((t b).val : ℝ) - mu1 T) * wMass T k t =
        ∏ l : Fin k, f l (t l) := by
    intro t
    dsimp [f, wMass]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase univ _ (mem_univ a), if_pos rfl]
    have hb_mem : b ∈ (univ : Finset (Fin k)).erase a := mem_erase.mpr ⟨hab.symm, mem_univ b⟩
    rw [← Finset.mul_prod_erase (univ.erase a) _ hb_mem, if_neg hab.symm, if_pos rfl]
    have hrest : (∏ l ∈ (univ.erase a).erase b,
        if l = a then (((t l).val : ℝ) - mu1 T)
        else if l = b then (((t l).val : ℝ) - mu1 T) else (1 : ℝ)) = 1 := by
      apply Finset.prod_eq_one
      intro l hl
      have hlb : l ≠ b := (mem_erase.mp hl).1
      have hla : l ≠ a := (mem_erase.mp (mem_erase.mp hl).2).1
      rw [if_neg hla, if_neg hlb]
    rw [hrest, mul_one]
  simp_rw [hpt]
  rw [sum_prod_coord f]
  refine Finset.prod_eq_zero (mem_univ a) ?_
  dsimp [f]
  simp only [ite_true]
  exact sum_centered_1d hT1 hTk

lemma sum_centered_diag_le {T k : ℕ} (hk : 1 ≤ k) (hT1 : 1 ≤ T) (hTk : T ≤ k) (a : Fin k) :
    (∑ t : Fin k → Fin (k + 1),
      (((t a).val : ℝ) - mu1 T) ^ 2 * wMass T k t) ≤ (T : ℝ) * (s2 T) ^ k := by
  let f : Fin k → Fin (k + 1) → ℝ := fun l s =>
    (if l = a then ((s.val : ℝ) - mu1 T) ^ 2 else 1) * (prof T s.val) ^ 2
  have hpt : ∀ t : Fin k → Fin (k + 1),
      (((t a).val : ℝ) - mu1 T) ^ 2 * wMass T k t = ∏ l : Fin k, f l (t l) := by
    intro t
    dsimp [f, wMass]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [← Finset.mul_prod_erase univ _ (mem_univ a), if_pos rfl]
    have hrest : (∏ l ∈ univ.erase a,
        if l = a then (((t l).val : ℝ) - mu1 T) ^ 2 else (1 : ℝ)) = 1 :=
      Finset.prod_eq_one fun l hl => if_neg (mem_erase.mp hl).1
    rw [hrest, mul_one]
  simp_rw [hpt]
  rw [sum_prod_coord f]
  rw [← Finset.mul_prod_erase univ _ (mem_univ a)]
  have ha_val : (∑ s : Fin (k + 1), f a s) ≤ (T : ℝ) * s2 T := by
    dsimp [f]
    simp only [ite_true]
    exact sum_centered_sq_1d_le hT1 hTk
  have hrest_eq : (∏ l ∈ univ.erase a, ∑ s : Fin (k + 1), f l s) = (s2 T) ^ (k - 1) := by
    have hcongr : (∏ l ∈ univ.erase a, ∑ s : Fin (k + 1), f l s) =
        ∏ _l ∈ univ.erase a, s2 T := by
      refine Finset.prod_congr rfl fun l hl => ?_
      dsimp [f]
      simp_rw [if_neg (mem_erase.mp hl).1, one_mul]
      exact sum_prof_sq_eq_s2 hT1 hTk
    rw [hcongr, Finset.prod_const, Finset.card_erase_of_mem (mem_univ a), Finset.card_fin]
  rw [hrest_eq]
  have hs2_nn : 0 ≤ (s2 T) ^ (k - 1) := pow_nonneg (lt_of_lt_of_le zero_lt_one (s2_ge_one hT1)).le _
  calc (∑ s : Fin (k + 1), f a s) * (s2 T) ^ (k - 1)
      ≤ ((T : ℝ) * s2 T) * (s2 T) ^ (k - 1) := mul_le_mul_of_nonneg_right ha_val hs2_nn
    _ = (T : ℝ) * (s2 T * (s2 T) ^ (k - 1)) := by ring
    _ = (T : ℝ) * (s2 T) ^ k := by rw [← pow_succ', show k - 1 + 1 = k by omega]

lemma sum_total_var_le {T k : ℕ} (hk : 1 ≤ k) (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ t : Fin k → Fin (k + 1),
      (∑ l : Fin k, (((t l).val : ℝ) - mu1 T)) ^ 2 * wMass T k t) ≤
      (k : ℝ) * (T : ℝ) * (s2 T) ^ k := by
  have hexpand : ∀ t : Fin k → Fin (k + 1),
      (∑ l : Fin k, (((t l).val : ℝ) - mu1 T)) ^ 2 * wMass T k t =
        ∑ a : Fin k, ∑ b : Fin k,
          (((t a).val : ℝ) - mu1 T) * (((t b).val : ℝ) - mu1 T) * wMass T k t := by
    intro t
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
  simp_rw [hexpand]
  rw [Finset.sum_comm]
  have hinner : ∀ a : Fin k,
      (∑ t : Fin k → Fin (k + 1), ∑ b : Fin k,
        (((t a).val : ℝ) - mu1 T) * (((t b).val : ℝ) - mu1 T) * wMass T k t) ≤
        (T : ℝ) * (s2 T) ^ k := by
    intro a
    rw [Finset.sum_comm]
    rw [← Finset.add_sum_erase univ _ (mem_univ a)]
    have hrest_zero : (∑ b ∈ univ.erase a, ∑ t : Fin k → Fin (k + 1),
        (((t a).val : ℝ) - mu1 T) * (((t b).val : ℝ) - mu1 T) * wMass T k t) = 0 :=
      Finset.sum_eq_zero fun b hb => sum_centered_cross hT1 hTk (mem_erase.mp hb).1.symm
    rw [hrest_zero, add_zero]
    simp_rw [← sq]
    exact sum_centered_diag_le hk hT1 hTk a
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ (univ : Finset (Fin k))) => hinner a
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul] at hsum
  linarith

lemma tail_wMass_le {T k : ℕ} (hT1 : 1 ≤ T) (h8Tk : 8 * T ≤ k) :
    (∑ t : Fin k → Fin (k + 1),
      if k - T < (∑ l : Fin k, (t l).val) then wMass T k t else 0) ≤
      (16 * (T : ℝ) / (k : ℝ)) * (s2 T) ^ k := by
  have hk1 : 1 ≤ k := by omega
  have hTk : T ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hs2_ge1 : 1 ≤ s2 T := s2_ge_one hT1
  have hmu_le : mu1 T ≤ 1 / 2 := by
    dsimp [mu1]
    exact div_le_self (by norm_num) hs2_ge1
  have hpt : ∀ t : Fin k → Fin (k + 1),
      ((k : ℝ) ^ 2 / 16) * (if k - T < (∑ l : Fin k, (t l).val) then wMass T k t else 0) ≤
        (∑ l : Fin k, (((t l).val : ℝ) - mu1 T)) ^ 2 * wMass T k t := by
    intro t
    by_cases hgt : k - T < ∑ l : Fin k, (t l).val
    · rw [if_pos hgt]
      refine mul_le_mul_of_nonneg_right ?_ (wMass_nonneg T k t)
      have hsum_ge : ((k - T : ℕ) : ℝ) ≤ ((∑ l : Fin k, (t l).val : ℕ) : ℝ) := by
        exact_mod_cast hgt.le
      rw [Nat.cast_sub hTk, Nat.cast_sum] at hsum_ge
      have h8TR : 8 * (T : ℝ) ≤ (k : ℝ) := by exact_mod_cast h8Tk
      have hcent_eq : (∑ l : Fin k, (((t l).val : ℝ) - mu1 T)) =
          (∑ l : Fin k, ((t l).val : ℝ)) - (k : ℝ) * mu1 T := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hkm : (k : ℝ) * mu1 T ≤ (k : ℝ) * (1 / 2) :=
        mul_le_mul_of_nonneg_left hmu_le hk_pos.le
      have hcent_ge : (k : ℝ) / 4 ≤ ∑ l : Fin k, (((t l).val : ℝ) - mu1 T) := by
        linarith
      have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (k : ℝ) / 4) hcent_ge 2
      linarith [show ((k : ℝ) / 4) ^ 2 = (k : ℝ) ^ 2 / 16 by ring]
    · rw [if_neg hgt, mul_zero]
      exact mul_nonneg (sq_nonneg _) (wMass_nonneg T k t)
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin k → Fin (k + 1)))) => hpt t
  rw [← Finset.mul_sum] at hsum
  have hvar := hsum.trans (sum_total_var_le hk1 hT1 hTk)
  have hk2_pos : 0 < (k : ℝ) ^ 2 / 16 := by positivity
  rw [← le_div_iff₀' hk2_pos] at hvar
  refine hvar.trans (le_of_eq ?_)
  field_simp [hk_pos.ne']

noncomputable def cutF (T k : ℕ) (t : Fin k → Fin (k + 1)) : ℝ :=
  if (∑ l : Fin k, (t l).val) ≤ k then ∏ l : Fin k, prof T (t l).val else 0

lemma cutF_nonneg (T k : ℕ) (t : Fin k → Fin (k + 1)) : 0 ≤ cutF T k t := by
  dsimp [cutF]
  split_ifs
  · exact Finset.prod_nonneg fun _ _ => prof_nonneg T _
  · exact le_rfl

lemma cutF_le_prod (T k : ℕ) (t : Fin k → Fin (k + 1)) :
    cutF T k t ≤ ∏ l : Fin k, prof T (t l).val := by
  dsimp [cutF]
  split_ifs
  · exact le_rfl
  · exact Finset.prod_nonneg fun _ _ => prof_nonneg T _

lemma cutF_sq_le_wMass (T k : ℕ) (t : Fin k → Fin (k + 1)) :
    (cutF T k t) ^ 2 ≤ wMass T k t := by
  dsimp [cutF, wMass]
  split_ifs
  · rw [← Finset.prod_pow]
  · rw [zero_pow (by norm_num)]
    exact Finset.prod_nonneg fun _ _ => sq_nonneg _

lemma sum_cutF_sq_le {T k : ℕ} (hT1 : 1 ≤ T) (hTk : T ≤ k) :
    (∑ t : Fin k → Fin (k + 1), (cutF T k t) ^ 2) ≤ (s2 T) ^ k :=
  (Finset.sum_le_sum fun t _ => cutF_sq_le_wMass T k t).trans (le_of_eq (sum_wMass hT1 hTk))

lemma sum_cutF_sq_ge {T k : ℕ} (hT1 : 1 ≤ T) (h8Tk : 8 * T ≤ k) :
    (1 - 16 * (T : ℝ) / (k : ℝ)) * (s2 T) ^ k ≤
      ∑ t : Fin k → Fin (k + 1), (cutF T k t) ^ 2 := by
  have hTk : T ≤ k := by omega
  have hpt : ∀ t : Fin k → Fin (k + 1),
      wMass T k t - (if k - T < (∑ l : Fin k, (t l).val) then wMass T k t else 0) ≤
        (cutF T k t) ^ 2 := by
    intro t
    by_cases hgt : k - T < ∑ l : Fin k, (t l).val
    · rw [if_pos hgt, sub_self]; exact sq_nonneg _
    · rw [if_neg hgt, sub_zero]
      have hle : (∑ l : Fin k, (t l).val) ≤ k := by omega
      dsimp [cutF, wMass]
      rw [if_pos hle, ← Finset.prod_pow]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin k → Fin (k + 1)))) => hpt t
  rw [Finset.sum_sub_distrib, sum_wMass hT1 hTk] at hsum
  have htail := tail_wMass_le hT1 h8Tk
  linarith

lemma J_coord_ge {T k : ℕ} (hT1 : 1 ≤ T) (h8Tk : 8 * T ≤ k) (l : Fin k) :
    (1 - 32 * (T : ℝ) / (k : ℝ)) * ((s1 T) ^ 2 / s2 T) * (s2 T) ^ k ≤
      ∑ t : Fin k → Fin (k + 1),
        if (t l).val = 0 then (∑ s : Fin (k + 1), cutF T k (Function.update t l s)) ^ 2 else 0 := by
  have hTk : T ≤ k := by omega
  have hpt : ∀ t : Fin k → Fin (k + 1),
      (s1 T) ^ 2 * ((if (t l).val = 0 then wMass T k t else 0) -
        (if k - T < (∑ m : Fin k, (t m).val) then wMass T k t else 0)) ≤
      (if (t l).val = 0 then (∑ s : Fin (k + 1), cutF T k (Function.update t l s)) ^ 2 else 0) := by
    intro t
    by_cases htl : (t l).val = 0
    · rw [if_pos htl, if_pos htl]
      by_cases hgt : k - T < ∑ m : Fin k, (t m).val
      · rw [if_pos hgt, sub_self, mul_zero]; exact sq_nonneg _
      · rw [if_neg hgt, sub_zero]
        have hle_kT : (∑ m : Fin k, (t m).val) ≤ k - T := not_lt.mp hgt
        have hinner_eq : (∑ s : Fin (k + 1), cutF T k (Function.update t l s)) =
            s1 T * (∏ m ∈ univ.erase l, prof T (t m).val) := by
          rw [← sum_prof_eq_s1 hTk, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hsT : s.val ≤ T
          · have hsum_up : (∑ m : Fin k, (Function.update t l s m).val) ≤ k := by
              rw [← Finset.add_sum_erase univ _ (mem_univ l), Function.update_self]
              have hrest : (∑ m ∈ univ.erase l, (Function.update t l s m).val) =
                  ∑ m ∈ univ.erase l, (t m).val :=
                Finset.sum_congr rfl fun m hm => by
                  rw [Function.update_of_ne (mem_erase.mp hm).1]
              rw [hrest]
              have horig : (∑ m : Fin k, (t m).val) = 0 + ∑ m ∈ univ.erase l, (t m).val := by
                rw [← Finset.add_sum_erase univ _ (mem_univ l), htl]
              omega
            dsimp [cutF]
            rw [if_pos hsum_up, ← Finset.mul_prod_erase univ _ (mem_univ l), Function.update_self]
            congr 1
            exact Finset.prod_congr rfl fun m hm => by
              rw [Function.update_of_ne (mem_erase.mp hm).1]
          · have hs_gt : T < s.val := not_le.mp hsT
            rw [prof_gt_zero hs_gt, zero_mul]
            dsimp [cutF]
            split_ifs with hup
            · refine Finset.prod_eq_zero (mem_univ l) ?_
              rw [Function.update_self, prof_gt_zero hs_gt]
            · rfl
        rw [hinner_eq, mul_pow, ← Finset.prod_pow]
        have hw_eq : wMass T k t = ∏ m ∈ univ.erase l, (prof T (t m).val) ^ 2 := by
          dsimp [wMass]
          rw [← Finset.mul_prod_erase univ _ (mem_univ l), htl, prof_zero, one_pow, one_mul]
        rw [hw_eq]
    · rw [if_neg htl, if_neg htl]
      have hnn : 0 ≤ if k - T < (∑ m : Fin k, (t m).val) then wMass T k t else 0 := by
        split_ifs
        · exact wMass_nonneg T k t
        · exact le_rfl
      nlinarith [sq_nonneg (s1 T)]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin k → Fin (k + 1)))) => hpt t
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, sum_wMass_fix1 hT1 hTk l] at hsum
  have htail := tail_wMass_le hT1 h8Tk
  have hs2_pos : 0 < s2 T := lt_of_lt_of_le zero_lt_one (s2_ge_one hT1)
  have hs2_le2 : s2 T ≤ 2 := s2_le_two hT1
  have hpow_split : (s2 T) ^ k = s2 T * (s2 T) ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  have htail_le : (16 * (T : ℝ) / (k : ℝ)) * (s2 T) ^ k ≤
      (32 * (T : ℝ) / (k : ℝ)) * (s2 T) ^ (k - 1) := by
    rw [hpow_split]
    have h1 : (16 * (T : ℝ) / (k : ℝ)) * s2 T ≤ 32 * (T : ℝ) / (k : ℝ) := by
      have hnn : 0 ≤ 16 * (T : ℝ) / (k : ℝ) := by positivity
      have h32 : 32 * (T : ℝ) / (k : ℝ) = 2 * (16 * (T : ℝ) / (k : ℝ)) := by ring
      nlinarith
    have hpow_nn : 0 ≤ (s2 T) ^ (k - 1) := pow_nonneg hs2_pos.le _
    calc (16 * (T : ℝ) / (k : ℝ)) * (s2 T * (s2 T) ^ (k - 1))
        = ((16 * (T : ℝ) / (k : ℝ)) * s2 T) * (s2 T) ^ (k - 1) := by ring
      _ ≤ (32 * (T : ℝ) / (k : ℝ)) * (s2 T) ^ (k - 1) :=
          mul_le_mul_of_nonneg_right h1 hpow_nn
  have hcomb : (s1 T) ^ 2 * ((1 - 32 * (T : ℝ) / (k : ℝ)) * (s2 T) ^ (k - 1)) ≤
      (s1 T) ^ 2 * ((s2 T) ^ (k - 1) -
        ∑ t : Fin k → Fin (k + 1),
          if k - T < (∑ m : Fin k, (t m).val) then wMass T k t else 0) :=
    mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg (s1 T))
  have halg : (1 - 32 * (T : ℝ) / (k : ℝ)) * ((s1 T) ^ 2 / s2 T) * (s2 T) ^ k =
      (s1 T) ^ 2 * ((1 - 32 * (T : ℝ) / (k : ℝ)) * (s2 T) ^ (k - 1)) := by
    rw [hpow_split]
    field_simp [hs2_pos.ne']
  rw [halg]
  exact hcomb.trans hsum

lemma K_pair_le {T k : ℕ} (hk2 : 2 ≤ k) (hT1 : 1 ≤ T) (hTk : T ≤ k)
    {i j : Fin k} (hij : i ≠ j) :
    (∑ t : Fin k → Fin (k + 1),
      if (t i).val = 0 ∧ (t j).val = 0 then
        (∑ s₁ : Fin (k + 1), ∑ s₂ : Fin (k + 1),
          cutF T k (Function.update (Function.update t i s₁) j s₂)) ^ 2
      else 0) ≤ ((s1 T) ^ 2 / s2 T) ^ 2 * (s2 T) ^ k := by
  have hpt : ∀ t : Fin k → Fin (k + 1),
      (if (t i).val = 0 ∧ (t j).val = 0 then
        (∑ s₁ : Fin (k + 1), ∑ s₂ : Fin (k + 1),
          cutF T k (Function.update (Function.update t i s₁) j s₂)) ^ 2
      else 0) ≤
      (s1 T) ^ 4 * (if (t i).val = 0 ∧ (t j).val = 0 then wMass T k t else 0) := by
    intro t
    by_cases ht : (t i).val = 0 ∧ (t j).val = 0
    · rw [if_pos ht, if_pos ht]
      let R : ℝ := ∏ m ∈ (univ.erase j).erase i, prof T (t m).val
      have hR_nn : 0 ≤ R := Finset.prod_nonneg fun _ _ => prof_nonneg T _
      have hsum_nn : 0 ≤ ∑ s₁ : Fin (k + 1), ∑ s₂ : Fin (k + 1),
          cutF T k (Function.update (Function.update t i s₁) j s₂) :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => cutF_nonneg T k _
      have hinner_le : (∑ s₁ : Fin (k + 1), ∑ s₂ : Fin (k + 1),
          cutF T k (Function.update (Function.update t i s₁) j s₂)) ≤ (s1 T) ^ 2 * R := by
        have hpt2 : ∀ s₁ s₂ : Fin (k + 1),
            cutF T k (Function.update (Function.update t i s₁) j s₂) ≤
              prof T s₁.val * (prof T s₂.val * R) := by
          intro s₁ s₂
          refine (cutF_le_prod T k _).trans (le_of_eq ?_)
          rw [← Finset.mul_prod_erase univ _ (mem_univ j), Function.update_self]
          have hi_mem : i ∈ (univ : Finset (Fin k)).erase j :=
            mem_erase.mpr ⟨hij, mem_univ i⟩
          rw [← Finset.mul_prod_erase (univ.erase j) _ hi_mem,
            Function.update_of_ne hij, Function.update_self]
          have hrest : (∏ m ∈ (univ.erase j).erase i,
              prof T (Function.update (Function.update t i s₁) j s₂ m).val) = R :=
            Finset.prod_congr rfl fun m hm => by
              have hmi : m ≠ i := (mem_erase.mp hm).1
              have hmj : m ≠ j := (mem_erase.mp (mem_erase.mp hm).2).1
              rw [Function.update_of_ne hmj, Function.update_of_ne hmi]
          rw [hrest]
          ring
        have h1 : ∀ s₁ : Fin (k + 1),
            (∑ s₂ : Fin (k + 1), cutF T k (Function.update (Function.update t i s₁) j s₂)) ≤
              prof T s₁.val * (s1 T * R) := by
          intro s₁
          calc ∑ s₂ : Fin (k + 1), cutF T k (Function.update (Function.update t i s₁) j s₂)
              ≤ ∑ s₂ : Fin (k + 1), prof T s₁.val * (prof T s₂.val * R) :=
                Finset.sum_le_sum fun s₂ _ => hpt2 s₁ s₂
            _ = prof T s₁.val * ((∑ s₂ : Fin (k + 1), prof T s₂.val) * R) := by
                rw [← Finset.mul_sum, ← Finset.sum_mul]
            _ = prof T s₁.val * (s1 T * R) := by rw [sum_prof_eq_s1 hTk]
        calc ∑ s₁ : Fin (k + 1), ∑ s₂ : Fin (k + 1),
                cutF T k (Function.update (Function.update t i s₁) j s₂)
            ≤ ∑ s₁ : Fin (k + 1), prof T s₁.val * (s1 T * R) :=
              Finset.sum_le_sum fun s₁ _ => h1 s₁
          _ = (∑ s₁ : Fin (k + 1), prof T s₁.val) * (s1 T * R) := (Finset.sum_mul _ _ _).symm
          _ = (s1 T) ^ 2 * R := by rw [sum_prof_eq_s1 hTk]; ring
      have hsq_le := pow_le_pow_left₀ hsum_nn hinner_le 2
      have hR_sq : R ^ 2 = wMass T k t := by
        dsimp [R, wMass]
        rw [← Finset.prod_pow]
        symm
        rw [← Finset.mul_prod_erase univ _ (mem_univ j), ht.2, prof_zero, one_pow, one_mul]
        have hi_mem : i ∈ (univ : Finset (Fin k)).erase j :=
          mem_erase.mpr ⟨hij, mem_univ i⟩
        rw [← Finset.mul_prod_erase (univ.erase j) _ hi_mem, ht.1, prof_zero, one_pow, one_mul]
      calc (∑ s₁ : Fin (k + 1), ∑ s₂ : Fin (k + 1),
              cutF T k (Function.update (Function.update t i s₁) j s₂)) ^ 2
          ≤ ((s1 T) ^ 2 * R) ^ 2 := hsq_le
        _ = (s1 T) ^ 4 * R ^ 2 := by ring
        _ = (s1 T) ^ 4 * wMass T k t := by rw [hR_sq]
    · rw [if_neg ht, if_neg ht, mul_zero]
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin k → Fin (k + 1)))) => hpt t
  rw [← Finset.mul_sum, sum_wMass_fix2 hk2 hT1 hTk hij] at hsum
  have hs2_pos : 0 < s2 T := lt_of_lt_of_le zero_lt_one (s2_ge_one hT1)
  have halg : (s1 T) ^ 4 * (s2 T) ^ (k - 2) = ((s1 T) ^ 2 / s2 T) ^ 2 * (s2 T) ^ k := by
    have hpow : (s2 T) ^ k = (s2 T) ^ 2 * (s2 T) ^ (k - 2) := by
      rw [← pow_add, show 2 + (k - 2) = k by omega]
    rw [hpow, div_pow]
    field_simp [hs2_pos.ne']
  rwa [halg] at hsum

theorem prove_H3 :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1.H4 := by
  intro M_min δ hM_min hδ
  let m : ℕ := ⌊16 * M_min + 8⌋₊ + 1
  let T : ℕ := 2 ^ m
  have hT1 : 1 ≤ T := Nat.one_le_pow m 2 (by norm_num)
  have hT_posR : (0 : ℝ) < (T : ℝ) := by exact_mod_cast hT1
  let K : ℕ := 16 * T + ⌊24 * (T : ℝ) * (1 + δ) / δ⌋₊ + 1
  have hK1 : 1 ≤ K := by dsimp [K]; omega
  have hK_posR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK1
  have h8Tk : 8 * T ≤ 4 * K := by dsimp [K]; omega
  have hTk : T ≤ 4 * K := by omega
  have hk2 : 2 ≤ 4 * K := by omega
  have h4K_cast : ((4 * K : ℕ) : ℝ) = 4 * (K : ℝ) := by push_cast; ring
  set ε_K : ℝ := 32 * (T : ℝ) / ((4 * K : ℕ) : ℝ)
  have hε_eq : ε_K = 8 * (T : ℝ) / (K : ℝ) := by
    dsimp [ε_K]; rw [h4K_cast]; field_simp [hK_posR.ne']; ring
  have hε_nn : 0 ≤ ε_K := by positivity
  have hε_le_half : ε_K ≤ 1 / 2 := by
    rw [hε_eq, div_le_iff₀ hK_posR]
    have h16T : 16 * (T : ℝ) ≤ (K : ℝ) := by
      have hnat : 16 * T ≤ K := by dsimp [K]; omega
      exact_mod_cast hnat
    linarith
  have hε_small : 3 * (1 + δ) * ε_K ≤ δ := by
    rw [hε_eq]
    have hfl : 24 * (T : ℝ) * (1 + δ) / δ < (⌊24 * (T : ℝ) * (1 + δ) / δ⌋₊ : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hK_gt : 24 * (T : ℝ) * (1 + δ) / δ < (K : ℝ) := by
      dsimp [K]; push_cast; linarith
    have hmul : 24 * (T : ℝ) * (1 + δ) < (K : ℝ) * δ := (div_lt_iff₀ hδ).mp hK_gt
    rw [show 3 * (1 + δ) * (8 * (T : ℝ) / (K : ℝ)) = (24 * (T : ℝ) * (1 + δ)) / (K : ℝ) by ring]
    rw [div_le_iff₀ hK_posR]
    linarith
  set M₀ : ℝ := (s1 T) ^ 2 / s2 T
  have hM₀_ge : 2 * M_min ≤ M₀ := by
    have hh_ge : 1 + (m : ℝ) / 2 ≤ harm T := harm_pow_two_ge m
    have hm_gt : 16 * M_min + 8 < (m : ℝ) := by
      have hfl := Nat.lt_floor_add_one (16 * M_min + 8)
      dsimp [m]; push_cast; linarith
    have hq := s1_sq_div_s2_ge hT1
    dsimp [M₀]
    linarith
  set M : ℝ := (1 - ε_K) * M₀
  have hM_ge : M_min ≤ M := by
    dsimp [M]
    nlinarith
  refine ⟨K, hK1, M, hM_ge, cutF T (4 * K), ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    exact cutF_nonneg T (4 * K) t
  · intro t hgt
    dsimp [cutF]
    exact if_neg (not_le_of_gt hgt)
  · have hlo := sum_cutF_sq_ge hT1 h8Tk
    have h16_le : 16 * (T : ℝ) / ((4 * K : ℕ) : ℝ) ≤ ε_K := by
      have h32 : ε_K = 2 * (16 * (T : ℝ) / ((4 * K : ℕ) : ℝ)) := by dsimp [ε_K]; ring
      have : 0 ≤ 16 * (T : ℝ) / ((4 * K : ℕ) : ℝ) := by positivity
      linarith
    have hs2_pos : 0 < (s2 T) ^ (4 * K) :=
      pow_pos (lt_of_lt_of_le zero_lt_one (s2_ge_one hT1)) (4 * K)
    have hcoef_pos : 0 < 1 - 16 * (T : ℝ) / ((4 * K : ℕ) : ℝ) := by linarith
    exact lt_of_lt_of_le (mul_pos hcoef_pos hs2_pos) hlo
  · have hsum_hi := sum_cutF_sq_le hT1 hTk
    have hJ_each : ∀ l : Fin (4 * K),
        M * (∑ t, (cutF T (4 * K) t) ^ 2) ≤
          ∑ t, if (t l).val = 0 then
            (∑ s, cutF T (4 * K) (Function.update t l s)) ^ 2 else 0 := by
      intro l
      have hJl := J_coord_ge hT1 h8Tk l
      have hM_nn : 0 ≤ M := by linarith
      calc M * (∑ t, (cutF T (4 * K) t) ^ 2)
          ≤ M * (s2 T) ^ (4 * K) := mul_le_mul_of_nonneg_left hsum_hi hM_nn
        _ = (1 - ε_K) * M₀ * (s2 T) ^ (4 * K) := rfl
        _ ≤ _ := hJl
    have hsum_J := Finset.sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin (4 * K)))) => hJ_each l
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, h4K_cast] at hsum_J
    linarith
  · intro i j hij
    have hne : i ≠ j := ne_of_lt hij
    have hK_ij := K_pair_le hk2 hT1 hTk hne
    have hI_lo := sum_cutF_sq_ge hT1 h8Tk
    have h16_le : 16 * (T : ℝ) / ((4 * K : ℕ) : ℝ) ≤ ε_K := by
      have h32 : ε_K = 2 * (16 * (T : ℝ) / ((4 * K : ℕ) : ℝ)) := by dsimp [ε_K]; ring
      have : 0 ≤ 16 * (T : ℝ) / ((4 * K : ℕ) : ℝ) := by positivity
      linarith
    have hs2k_nn : 0 ≤ (s2 T) ^ (4 * K) :=
      pow_nonneg (lt_of_lt_of_le zero_lt_one (s2_ge_one hT1)).le _
    have hI_lo' : (1 - ε_K) * (s2 T) ^ (4 * K) ≤ ∑ t, (cutF T (4 * K) t) ^ 2 := by
      calc (1 - ε_K) * (s2 T) ^ (4 * K)
          ≤ (1 - 16 * (T : ℝ) / ((4 * K : ℕ) : ℝ)) * (s2 T) ^ (4 * K) :=
            mul_le_mul_of_nonneg_right (by linarith) hs2k_nn
        _ ≤ _ := hI_lo
    have hcube : 1 - 3 * ε_K ≤ (1 - ε_K) ^ 3 := by
      have hdiff : (1 - ε_K) ^ 3 - (1 - 3 * ε_K) = ε_K ^ 2 * (3 - ε_K) := by ring
      nlinarith [sq_nonneg ε_K]
    have h1_le : 1 ≤ (1 + δ) * (1 - ε_K) ^ 3 := by
      have h1 : 1 ≤ (1 + δ) * (1 - 3 * ε_K) := by nlinarith
      have h2 : (1 + δ) * (1 - 3 * ε_K) ≤ (1 + δ) * (1 - ε_K) ^ 3 :=
        mul_le_mul_of_nonneg_left hcube (by positivity)
      exact h1.trans h2
    calc (∑ t, if (t i).val = 0 ∧ (t j).val = 0 then
            (∑ s₁, ∑ s₂, cutF T (4 * K) (Function.update (Function.update t i s₁) j s₂)) ^ 2
          else 0)
        ≤ M₀ ^ 2 * (s2 T) ^ (4 * K) := hK_ij
      _ = 1 * (M₀ ^ 2 * (s2 T) ^ (4 * K)) := (one_mul _).symm
      _ ≤ ((1 + δ) * (1 - ε_K) ^ 3) * (M₀ ^ 2 * (s2 T) ^ (4 * K)) :=
          mul_le_mul_of_nonneg_right h1_le (mul_nonneg (sq_nonneg M₀) hs2k_nn)
      _ = (1 + δ) * M ^ 2 * ((1 - ε_K) * (s2 T) ^ (4 * K)) := by dsimp [M]; ring
      _ ≤ (1 + δ) * M ^ 2 * (∑ t, (cutF T (4 * K) t) ^ 2) :=
          mul_le_mul_of_nonneg_left hI_lo' (mul_nonneg (by positivity) (sq_nonneg M))

end OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H4

theorem OMA.solution :
    OMA.R_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1.H4 :=
  OMA.P_Erdos5_erdos_5_variants_merikoski_measure_R1_H1_R2_H1_R1_H4.prove_H3
