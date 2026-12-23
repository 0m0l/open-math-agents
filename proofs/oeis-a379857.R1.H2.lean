import OMAReductions.R_oeis_a379857_R1
import Mathlib

namespace OMA.P_oeis_a379857
open OMA.S_oeis_a379857

section
open Finset

lemma sqB (s : Finset ℕ) : (∀ x ∈ s, 1 ≤ x) → #s ^ 3 + #s ≤ 3 * ∑ x ∈ s, x ^ 2 := by
  induction s using induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    intro h
    have H : a ∉ s := fun h' => (ha a h').false
    have := card_le_card (show s ⊆ Ico 1 a from fun x hx => mem_Ico.2 ⟨h x (by simp [hx]), ha x hx⟩)
    simp at this
    have := h a (by simp)
    rw [card_insert_of_notMem H, sum_insert H]
    nlinarith [ih fun x hx => h x (by simp [hx]), show #s + 1 ≤ a by omega]

lemma hOne : OMA.R_oeis_a379857_R1.H1 := fun n hn => by
  rw [one_div, Real.lt_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
  exact_mod_cast (show a n ^ 3 < 3 * n by
    by_contra h
    have : a n ≤ #(Ico 1 (a n)) := card_le_card fun c hc => by
      simp at hc
      obtain ⟨s, ⟨hs1, hs2⟩, rfl⟩ := hc
      have := sqB s fun x hx => (mem_Icc.1 (hs1 hx)).1
      have : 0 < #s := by by_contra! h; simp_all
      exact mem_Ico.2 ⟨this, lt_of_pow_lt_pow_left₀ 3 (by positivity) (by omega)⟩
    simp at this
    simp [show a n = 0 by omega] at h
    omega)

lemma C (m : ℕ) : ∃ r, r ^ 3 ≤ m ∧ m < (r + 1) ^ 3 := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨r, h1, h2⟩ := ih
    by_cases h : m + 1 < (r + 1) ^ 3
    exacts [⟨r, by omega, h⟩, ⟨r + 1, by omega, by nlinarith⟩]

def g : ℕ → ℕ → ℕ → Bool
  | t, 0, _ => t = 0
  | _, _ + 1, 0 => false
  | t, k + 1, m + 1 => (m + 1) ^ 2 ≤ t && g (t - (m + 1) ^ 2) k m || g t (k + 1) m

lemma gs : ∀ m t k, g t k m → ∃ s ⊆ Icc 1 m, #s = k ∧ ∑ x ∈ s, x ^ 2 = t
  | _, t, 0, h => ⟨∅, by simp_all [g]⟩
  | 0, t, k + 1, h => by simp [g] at h
  | m + 1, t, k + 1, h => by
    simp only [g, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · obtain ⟨s, hs, rfl, h3⟩ := gs m _ k h2
      have : m + 1 ∉ s := fun h => by simpa using hs h
      exact ⟨insert (m + 1) s, insert_subset (by simp) (hs.trans (Icc_subset_Icc_right (by omega))), card_insert_of_notMem this, by rw [sum_insert this, h3]; omega⟩
    · obtain ⟨s, hs, h⟩ := gs m t (k + 1) h
      exact ⟨s, hs.trans (Icc_subset_Icc_right (by omega)), h⟩

lemma three_mul_block_sum_le (m0 k : ℕ) : 3 * ∑ x ∈ Ico m0 (m0 + k), x ^ 2 ≤ (m0 + k) ^ 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, sum_Ico_succ_top (Nat.le_add_right _ _)]
    have : (m0 + k + 1) ^ 3 = (m0 + k) ^ 3 + 3 * (m0 + k) ^ 2 + 3 * (m0 + k) + 1 := by ring
    omega

end

structure Win where
  a : ℕ
  b : ℕ
  m : ℕ

def abm : ℕ → Win
  | 0 => ⟨246, 580, 15⟩
  | j + 1 =>
    let w := abm j
    let m' := (w.b - w.a) / 2
    ⟨w.a + (w.m + 1) ^ 2, w.b + m' ^ 2, m'⟩

lemma abm_inv (j : ℕ) :
    15 ≤ (abm j).m ∧ (abm j).m ^ 2 ≤ (abm j).b ∧ 2 * (abm j).a ≤ (abm j).b ∧
    (abm j).m + 1 ≤ ((abm j).b - (abm j).a) / 2 ∧ 580 ≤ (abm j).b := by
  induction j with
  | zero =>
    dsimp only [abm]
    omega
  | succ j ih =>
    rcases ih with ⟨hm, hm2, h2a, hm1, hb⟩
    dsimp only [abm]
    set w := abm j
    set m' := (w.b - w.a) / 2
    have hm'_ge : 145 ≤ m' := by omega
    have h4m' : w.b ≤ 4 * m' + 2 := by omega
    have hm'2_ge : 30 * w.b ≤ m' ^ 2 := by nlinarith
    have hma_le : 4 * (w.a + (w.m + 1) ^ 2) ≤ 7 * w.b := by nlinarith
    have ha'_le : w.a + (w.m + 1) ^ 2 ≤ 2 * w.b := by omega
    have hm'_le : 2 * m' ≤ w.b := by omega
    refine ⟨by omega, by nlinarith, ?_, ?_, by omega⟩
    · nlinarith
    · have hsub' : w.a + (w.m + 1) ^ 2 + 2 * (m' + 1) ≤ w.b + m' ^ 2 := by
        nlinarith only [hm'2_ge, hma_le, hm'_le, hb]
      omega

lemma abm_step_bounds (j : ℕ) :
    (abm (j + 1)).a ≤ 2 * (abm j).b ∧
    2 * ((abm j).b - (abm j).a) ≤ (abm (j + 1)).b - (abm (j + 1)).a := by
  obtain ⟨hm, hm2, h2a, hm1, hb⟩ := abm_inv j
  dsimp only [abm]
  set w := abm j
  set m' := (w.b - w.a) / 2
  have hm'_ge : 145 ≤ m' := by omega
  have h4m' : w.b ≤ 4 * m' + 2 := by omega
  have hm'2_ge : 30 * w.b ≤ m' ^ 2 := by nlinarith
  have hma_le : 4 * (w.a + (w.m + 1) ^ 2) ≤ 7 * w.b := by nlinarith
  constructor <;> omega

lemma abm_width_grow (j : ℕ) :
    334 * 2 ^ j ≤ (abm j).b - (abm j).a := by
  induction j with
  | zero =>
    dsimp only [abm]
    norm_num
  | succ j ih =>
    have h2 := (abm_step_bounds j).2
    calc 334 * 2 ^ (j + 1) = 2 * (334 * 2 ^ j) := by ring
      _ ≤ 2 * ((abm j).b - (abm j).a) := by omega
      _ ≤ (abm (j + 1)).b - (abm (j + 1)).a := h2

lemma abm_exists_wide (R : ℕ) : ∃ j : ℕ, (abm j).a + R ≤ (abm j).b := by
  refine ⟨R, ?_⟩
  have hpow : R < 2 ^ R := Nat.lt_pow_self (by norm_num : 1 < 2)
  have hw := abm_width_grow R
  have h2a := (abm_inv R).2.2.1
  omega

lemma abm_cover (j r : ℕ) (hA : (abm j).a ≤ r) (hB : r ≤ (abm j).b) :
    ∃ s ⊆ Finset.Icc 1 (abm j).m, s.card = 5 + j ∧ ∑ x ∈ s, x ^ 2 = r := by
  induction j generalizing r with
  | zero =>
    dsimp only [abm] at *
    exact gs 15 r 5 ((by decide +kernel : ∀ r < 581, 246 ≤ r → g r 5 15) r (by omega) hA)
  | succ j ih =>
    obtain ⟨hm, hm2, h2a, hm1, hb⟩ := abm_inv j
    dsimp only [abm] at hA hB ⊢
    set w := abm j
    set m' := (w.b - w.a) / 2
    set x := min (Nat.sqrt (r - w.a)) m'
    have ha_le_r : w.a ≤ r := by omega
    have hx_ge : w.m + 1 ≤ x := by
      apply le_min
      · exact Nat.le_sqrt'.mpr (by omega)
      · exact hm1
    have hx_le : x ≤ m' := min_le_right _ _
    have hx_sq : x ^ 2 ≤ r - w.a := by
      calc x ^ 2 ≤ Nat.sqrt (r - w.a) ^ 2 := Nat.pow_le_pow_left (min_le_left _ _) 2
        _ ≤ r - w.a := Nat.sqrt_le' _
    have hr'_ge : w.a ≤ r - x ^ 2 := by omega
    have hr'_le : r - x ^ 2 ≤ w.b := by
      by_cases hcmp : Nat.sqrt (r - w.a) ≤ m'
      · have hx_eq : x = Nat.sqrt (r - w.a) := min_eq_left hcmp
        have hlt : r - w.a < (x + 1) ^ 2 := by
          rw [hx_eq]
          exact Nat.lt_succ_sqrt' _
        have h2x : 2 * x ≤ w.b - w.a := by omega
        have hrw : r - w.a + w.a = r := Nat.sub_add_cancel ha_le_r
        have hbw : w.b - w.a + w.a = w.b := Nat.sub_add_cancel (by omega)
        have hr_le : r ≤ w.b + x ^ 2 := by nlinarith only [hlt, hrw, hbw, h2x]
        omega
      · have hx_eq : x = m' := min_eq_right (le_of_not_ge hcmp)
        rw [hx_eq]
        omega
    obtain ⟨s, hs1, hs2, hs3⟩ := ih (r - x ^ 2) hr'_ge hr'_le
    have hx_not_mem : x ∉ s := by
      intro hmem
      have hx_le_m : x ≤ w.m := (Finset.mem_Icc.mp (hs1 hmem)).2
      omega
    refine ⟨insert x s, ?_, ?_, ?_⟩
    · intro t ht
      rw [Finset.mem_insert] at ht
      rcases ht with rfl | hts
      · exact Finset.mem_Icc.mpr ⟨by omega, hx_le⟩
      · have ht_icc := Finset.mem_Icc.mp (hs1 hts)
        exact Finset.mem_Icc.mpr ⟨ht_icc.1, by omega⟩
    · rw [Finset.card_insert_of_notMem hx_not_mem, hs2]
      ring
    · rw [Finset.sum_insert hx_not_mem, hs3]
      omega

lemma sqrt_ge_10000 {n : ℕ} (hn : 100000000 ≤ n) : 10000 ≤ Nat.sqrt n :=
  Nat.le_sqrt'.mpr (by
    have h : (10000 : ℕ) ^ 2 = 100000000 := by norm_num
    omega)

lemma sqrt_sqrt_ge_100 {n : ℕ} (hn : 100000000 ≤ n) : 100 ≤ Nat.sqrt (Nat.sqrt n) :=
  Nat.le_sqrt'.mpr (by
    have := sqrt_ge_10000 hn
    have h : (100 : ℕ) ^ 2 = 10000 := by norm_num
    omega)

lemma r3_ge_669 {n r3 : ℕ} (hn : 100000000 ≤ n) (hlt : 3 * n < (r3 + 1) ^ 3) :
    669 ≤ r3 := by
  by_contra hlt2
  have h1 : r3 + 1 ≤ 669 := by omega
  have h2 : (r3 + 1) ^ 3 ≤ 669 ^ 3 := Nat.pow_le_pow_left h1 3
  have h3 : 669 ^ 3 ≤ 3 * 100000000 := by norm_num
  omega

lemma r2_bound_r3_sq {r2 r3 n : ℕ} (hr2 : r2 ^ 2 ≤ n) (hr3_gt : 3 * n < (r3 + 1) ^ 3)
    (hr3_ge : 669 ≤ r3) (hr2_ge : 10000 ≤ r2) : 36 * r2 + 36 ≤ 7 * r3 ^ 2 := by
  have h1 : 2 * (r3 + 1) ^ 3 ≤ 3 * r3 ^ 3 := by
    have h6 : 6 * r3 + 2 ≤ r3 ^ 2 := by nlinarith only [hr3_ge]
    have h7 : 7 * r3 ^ 2 ≤ r3 ^ 3 := by
      calc 7 * r3 ^ 2 ≤ r3 * r3 ^ 2 := Nat.mul_le_mul_right _ (by omega)
        _ = r3 ^ 3 := by ring
    have hsum : 6 * r3 ^ 2 + 6 * r3 + 2 ≤ r3 ^ 3 := by omega
    have h2 : 2 * (r3 + 1) ^ 3 = 2 * r3 ^ 3 + (6 * r3 ^ 2 + 6 * r3 + 2) := by ring
    omega
  have h2 : 2 * r2 ^ 2 ≤ r3 ^ 3 := by nlinarith only [hr2, hr3_gt, h1]
  have h3 : (36 * r2 + 36) ^ 2 ≤ (37 * r2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h4 : (37 * r2) ^ 2 < 65562 * r2 ^ 2 := by nlinarith only [hr2_ge]
  have h5 : 65562 * r2 ^ 2 ≤ (7 * r3 ^ 2) ^ 2 := by
    calc 65562 * r2 ^ 2 = (49 * 669) * (2 * r2 ^ 2) := by ring
      _ ≤ (49 * r3) * r3 ^ 3 := Nat.mul_le_mul (by omega) h2
      _ = (7 * r3 ^ 2) ^ 2 := by ring
  have h6 : (36 * r2 + 36) ^ 2 < (7 * r3 ^ 2) ^ 2 := by omega
  exact Nat.le_of_lt ((Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp h6)

lemma a_lower_large (n : ℕ) (hn : 100000000 ≤ n) :
    let r4 := Nat.sqrt (Nat.sqrt n)
    ∃ r3 : ℕ, r3 ^ 3 ≤ 3 * n ∧ 3 * n < (r3 + 1) ^ 3 ∧
      4 * (r4 + 1) + 11 ≤ r3 ∧ r3 - 4 * (r4 + 1) - 10 ≤ a n := by
  set r2 := Nat.sqrt n
  set r4 := Nat.sqrt r2
  obtain ⟨r3, hr3_le, hr3_lt⟩ := C (3 * n)
  refine ⟨r3, hr3_le, hr3_lt, ?_⟩
  have hr2_sq : r2 ^ 2 ≤ n ∧ n < (r2 + 1) ^ 2 := ⟨Nat.sqrt_le' n, Nat.lt_succ_sqrt' n⟩
  have hr4_sq : r4 ^ 2 ≤ r2 ∧ r2 < (r4 + 1) ^ 2 := ⟨Nat.sqrt_le' r2, Nat.lt_succ_sqrt' r2⟩
  have hr2_ge : 10000 ≤ r2 := sqrt_ge_10000 hn
  have hr4_ge : 100 ≤ r4 := sqrt_sqrt_ge_100 hn
  have hr4_pow4 : r4 ^ 4 ≤ n := by nlinarith only [hr2_sq.1, hr4_sq.1]
  have hm0_le : 4 * (r4 + 1) + 11 ≤ r3 := by
    have h5 : 4 * (r4 + 1) + 11 ≤ 5 * r4 := by omega
    have hcube : (5 * r4) ^ 3 < 3 * n := by
      have hpos : 0 < r4 ^ 3 := by positivity
      calc (5 * r4) ^ 3 = 125 * r4 ^ 3 := by ring
        _ < (3 * r4) * r4 ^ 3 := Nat.mul_lt_mul_of_pos_right (by omega) hpos
        _ = 3 * r4 ^ 4 := by ring
        _ ≤ 3 * n := by omega
    have hlt3 : (4 * (r4 + 1) + 11) ^ 3 < (r3 + 1) ^ 3 := by
      have hle3 := Nat.pow_le_pow_left h5 3
      omega
    have hlt1 := (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp hlt3
    omega
  refine ⟨hm0_le, ?_⟩
  have hr3_ge : 669 ≤ r3 := r3_ge_669 hn hr3_lt
  have hr2_bound : 36 * r2 + 36 ≤ 7 * r3 ^ 2 :=
    r2_bound_r3_sq hr2_sq.1 hr3_lt hr3_ge hr2_ge
  let hs := abm_exists_wide (3 * r2 + 3)
  let s := Nat.find hs
  have hs_spec : (abm s).a + (3 * r2 + 3) ≤ (abm s).b := Nat.find_spec hs
  have hs_ne : s ≠ 0 := by
    intro h0
    have hsp := hs_spec
    rw [h0] at hsp
    dsimp only [abm] at hsp
    omega
  obtain ⟨s0, hs0⟩ := Nat.exists_eq_succ_of_ne_zero hs_ne
  rw [Nat.succ_eq_add_one] at hs0
  have has_lt : (abm s).a < 12 * r2 + 12 := by
    have hs0_min : ¬ ((abm s0).a + (3 * r2 + 3) ≤ (abm s0).b) :=
      Nat.find_min hs (show s0 < s by rw [hs0]; omega)
    have h2a := (abm_inv s0).2.2.1
    have hstep := (abm_step_bounds s0).1
    rw [hs0]
    omega
  set m0 := 4 * (r4 + 1)
  have hm0_sq : 14 * r2 + 13 < m0 ^ 2 := by
    have h4lt := hr4_sq.2
    dsimp only [m0]
    nlinarith only [h4lt]
  set Kmax := r3 - m0 - 10
  have hKmax_pos : 1 ≤ Kmax := by omega
  have hdiff_cube : 10 * r3 ^ 2 ≤ r3 ^ 3 - (r3 - 10) ^ 3 := by
    set t := r3 - 10
    have ht : t + 10 = r3 := Nat.sub_add_cancel (by omega)
    have h3 : (t + 10) ^ 3 = t ^ 3 + 30 * t ^ 2 + 300 * t + 1000 := by ring
    have h2 : 10 * (t + 10) ^ 2 = 10 * t ^ 2 + 200 * t + 1000 := by ring
    rw [← ht]
    omega
  have hinj :
      (Finset.Icc 1 Kmax).image (fun k => 5 + s + 1 + k) ⊆
        ((Finset.Icc 1 n).powerset.filter (fun t => ∑ x ∈ t, x ^ 2 = n)).image Finset.card := by
    intro c hc
    rw [Finset.mem_image] at hc
    obtain ⟨k, hk, rfl⟩ := hc
    rw [Finset.mem_Icc] at hk
    set L := m0 + k
    have hL_le : L ≤ r3 - 10 := by omega
    have hL_cube : L ^ 3 ≤ (r3 - 10) ^ 3 := Nat.pow_le_pow_left hL_le 3
    have hL_sq : L ^ 2 ≤ r3 ^ 2 := Nat.pow_le_pow_left (by omega) 2
    set blk := Finset.Ico m0 L
    set S := ∑ x ∈ blk, x ^ 2
    have h3S : 3 * S ≤ L ^ 3 := three_mul_block_sum_le m0 k
    have hrem_ge : L ^ 2 ≤ n - S - (abm s).a := by
      have h3all : 3 * S + 3 * (abm s).a + 3 * L ^ 2 ≤ r3 ^ 3 := by
        calc 3 * S + 3 * (abm s).a + 3 * L ^ 2
            ≤ L ^ 3 + (36 * r2 + 36) + 3 * r3 ^ 2 := by omega
          _ ≤ (r3 - 10) ^ 3 + 7 * r3 ^ 2 + 3 * r3 ^ 2 := by omega
          _ ≤ r3 ^ 3 := by omega
      omega
    set y := Nat.sqrt (n - S - (abm s).a)
    have hy_ge : L ≤ y := Nat.le_sqrt'.mpr hrem_ge
    have hy_le_r2 : y ≤ r2 := Nat.sqrt_le_sqrt (by omega)
    have hy_sq : y ^ 2 ≤ n - S - (abm s).a := Nat.sqrt_le' _
    have hy_succ : n - S - (abm s).a < (y + 1) ^ 2 := by
      have h := Nat.lt_succ_sqrt' (n - S - (abm s).a)
      rwa [Nat.succ_eq_add_one] at h
    set R := n - S - y ^ 2
    have hR_ge : (abm s).a ≤ R := by omega
    have hR_lt : R < (abm s).a + 2 * r2 + 1 := by
      have h1 : n - S - (abm s).a < y ^ 2 + 2 * y + 1 := by nlinarith only [hy_succ]
      omega
    have hR_le : R ≤ (abm s).b := by omega
    have hR_lt_m0 : R < m0 ^ 2 := by omega
    obtain ⟨TR, hTR1, hTR2, hTR3⟩ := abm_cover s R hR_ge hR_le
    have hTR_lt_m0 : ∀ x ∈ TR, x < m0 := by
      intro x hx
      have hle : x ^ 2 ≤ ∑ t ∈ TR, t ^ 2 :=
        Finset.single_le_sum (f := fun t : ℕ => t ^ 2) (fun _ _ => Nat.zero_le _) hx
      rw [hTR3] at hle
      by_contra hge
      have : m0 ^ 2 ≤ x ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    have hy_le_n : y ≤ n := by
      have h2le : r2 ≤ r2 ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    have hr3_le_n : r3 ≤ n := by
      have h2le : r3 ≤ r3 ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3le : 3 * r3 ≤ r3 ^ 3 := by nlinarith only [hr3_ge, h2le]
      omega
    have hdisj1 : Disjoint TR (blk ∪ {y}) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have hlt := hTR_lt_m0 x hx1
      rw [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hx2
      rcases hx2 with hblk | rfl <;> omega
    have hdisj2 : Disjoint blk {y} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_Ico]
      omega
    let T := TR ∪ (blk ∪ {y})
    have hT_sub : T ⊆ Finset.Icc 1 n := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_union, Finset.mem_singleton] at hx
      rw [Finset.mem_Icc]
      rcases hx with hxTR | (hxblk | rfl)
      · have hmem := Finset.mem_Icc.mp (hTR1 hxTR)
        have hlt := hTR_lt_m0 x hxTR
        exact ⟨hmem.1, by omega⟩
      · rw [Finset.mem_Ico] at hxblk
        omega
      · omega
    have hT_sum : ∑ x ∈ T, x ^ 2 = n := by
      rw [Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton, hTR3]
      change R + (S + y ^ 2) = n
      omega
    have hT_card : T.card = 5 + s + 1 + k := by
      rw [Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2,
        Finset.card_singleton, hTR2]
      have hblk_card : blk.card = k := by
        dsimp only [blk]
        rw [Nat.card_Ico]
        omega
      rw [hblk_card]
      ring
    rw [Finset.mem_image]
    refine ⟨T, ?_, hT_card⟩
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hT_sub, hT_sum⟩
  calc Kmax
      = ((Finset.Icc 1 Kmax).image (fun k => 5 + s + 1 + k)).card := by
        rw [Finset.card_image_of_injective _ (fun x y h => by omega)]
        simp
    _ ≤ a n := Finset.card_le_card hinj

lemma r4_M_lt_r3 {n r3 M : ℕ} (hn1 : 100000000 ≤ n) (hn2 : (20 * M + 1) ^ 12 ≤ n)
    (hr3_lt : 3 * n < (r3 + 1) ^ 3) (hM : 1 ≤ M) :
    (4 * Nat.sqrt (Nat.sqrt n) + 15) * M < r3 + 1 := by
  set r4 := Nat.sqrt (Nat.sqrt n)
  have hr4_ge : 100 ≤ r4 := sqrt_sqrt_ge_100 hn1
  have hr4_pow4 : r4 ^ 4 ≤ n := by
    have h1 := Nat.sqrt_le' n
    have h2 := Nat.sqrt_le' (Nat.sqrt n)
    nlinarith only [h1, h2]
  set B := (20 * M + 1) ^ 4
  have hB3 : B ^ 3 < (r3 + 1) ^ 3 := by
    have h12 : B ^ 3 = (20 * M + 1) ^ 12 := by dsimp only [B]; ring
    omega
  have hB_lt : B < r3 + 1 := (Nat.pow_lt_pow_iff_left (by norm_num : 3 ≠ 0)).mp hB3
  have h19M : (19 * M) ^ 4 < B :=
    Nat.pow_lt_pow_left (by omega) (by norm_num)
  have h4_le : (4 * r4 + 15) * M ≤ 19 * M * r4 := by
    have : 4 * r4 + 15 ≤ 19 * r4 := by omega
    nlinarith only [this]
  have hpow4 : ((4 * r4 + 15) * M) ^ 4 < (r3 + 1) ^ 4 := by
    calc ((4 * r4 + 15) * M) ^ 4
        ≤ (19 * M * r4) ^ 4 := Nat.pow_le_pow_left h4_le 4
      _ = (19 * M) ^ 4 * r4 ^ 4 := by ring
      _ ≤ B * r4 ^ 4 := Nat.mul_le_mul_right _ (le_of_lt h19M)
      _ < B * (r3 + 1) ^ 3 := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ < (r3 + 1) * (r3 + 1) ^ 3 :=
          Nat.mul_lt_mul_of_pos_right hB_lt (Nat.pow_pos (Nat.succ_pos r3))
      _ = (r3 + 1) ^ 4 := by ring
  exact (Nat.pow_lt_pow_iff_left (by norm_num : 4 ≠ 0)).mp hpow4

lemma a_equiv :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM_gt⟩ := exists_nat_gt (1 / ε)
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_trans (div_pos one_pos hε) hM_gt
  have hM_ge : 1 ≤ M := by
    by_contra h0
    have hMz : M = 0 := by omega
    rw [hMz, Nat.cast_zero] at hM_pos
    exact lt_irrefl 0 hM_pos
  refine ⟨max 100000000 ((20 * M + 1) ^ 12), fun n hn => ?_⟩
  have hn1 : 100000000 ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : (20 * M + 1) ^ 12 ≤ n := le_trans (le_max_right _ _) hn
  set r4 := Nat.sqrt (Nat.sqrt n)
  obtain ⟨r3, hr3_le, hr3_lt, hm0_le, ha_ge⟩ := a_lower_large n hn1
  have h4r4_M_lt : (4 * r4 + 15) * M < r3 + 1 := r4_M_lt_r3 hn1 hn2 hr3_lt hM_ge
  have hcbrt_pos : (0 : ℝ) < (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
  have hcbrt_lt : (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) < (r3 + 1 : ℝ) := by
    have hltR : 3 * (n : ℝ) < ((r3 + 1 : ℝ) ^ 3) := by exact_mod_cast hr3_lt
    have hr := Real.rpow_lt_rpow (by positivity) hltR (by norm_num : (0 : ℝ) < 1 / 3)
    have hrhs_nn : (0 : ℝ) ≤ (r3 + 1 : ℝ) := by positivity
    rwa [← Real.rpow_natCast (r3 + 1 : ℝ) 3, ← Real.rpow_mul hrhs_nn,
      show ((3 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 by norm_num, Real.rpow_one] at hr
  have hn_pos : 0 < n := by omega
  have ha_upper : (a n : ℝ) / (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) < 1 := by
    rw [div_lt_one hcbrt_pos]
    exact hOne n hn_pos
  have ha_ge_nat : r3 - (4 * r4 + 14) ≤ a n := by
    have heq : r3 - 4 * (r4 + 1) - 10 = r3 - (4 * r4 + 14) := by omega
    rw [← heq]
    exact ha_ge
  have ha_ge_real : (r3 : ℝ) - (4 * (r4 : ℝ) + 14) ≤ (a n : ℝ) := by
    have hle : 4 * r4 + 14 ≤ r3 := by omega
    have hcast : ((r3 - (4 * r4 + 14) : ℕ) : ℝ) ≤ (a n : ℝ) := by
      exact_mod_cast ha_ge_nat
    rw [Nat.cast_sub hle] at hcast
    push_cast at hcast
    linarith
  have ha_lower :
      1 - (4 * (r4 : ℝ) + 15) / ((r3 : ℝ) + 1) <
        (a n : ℝ) / (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
    have hr3_pos : (0 : ℝ) < (r3 : ℝ) + 1 := by positivity
    have hnum_nn : (0 : ℝ) ≤ (r3 : ℝ) - (4 * (r4 : ℝ) + 14) := by
      have : 4 * r4 + 14 ≤ r3 := by omega
      have : ((4 * r4 + 14 : ℕ) : ℝ) ≤ (r3 : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have hstep1 :
        ((r3 : ℝ) - (4 * (r4 : ℝ) + 14)) / ((r3 : ℝ) + 1) ≤
          (a n : ℝ) / ((r3 : ℝ) + 1) :=
      div_le_div_of_nonneg_right ha_ge_real hr3_pos.le
    have hstep2 :
        ((r3 : ℝ) - (4 * (r4 : ℝ) + 14)) / ((r3 : ℝ) + 1) <
          (a n : ℝ) / (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) := by
      rcases eq_or_lt_of_le hnum_nn with hzero | hpos
      · rw [← hzero, zero_div]
        have ha_pos_nat : 1 ≤ a n := by omega
        have ha_pos : (0 : ℝ) < (a n : ℝ) := by exact_mod_cast ha_pos_nat
        exact div_pos ha_pos hcbrt_pos
      · have hpos_an : (0 : ℝ) < (a n : ℝ) := lt_of_lt_of_le hpos ha_ge_real
        have hstep1' :
            ((r3 : ℝ) - (4 * (r4 : ℝ) + 14)) / ((r3 : ℝ) + 1) ≤
              (a n : ℝ) / ((r3 : ℝ) + 1) := hstep1
        have hstep2' :
            (a n : ℝ) / ((r3 : ℝ) + 1) <
              (a n : ℝ) / (3 * (n : ℝ)) ^ ((1 : ℝ) / 3) :=
          div_lt_div_of_pos_left hpos_an hcbrt_pos hcbrt_lt
        exact lt_of_le_of_lt hstep1' hstep2'
    have heq1 :
        1 - (4 * (r4 : ℝ) + 15) / ((r3 : ℝ) + 1) =
          ((r3 : ℝ) - (4 * (r4 : ℝ) + 14)) / ((r3 : ℝ) + 1) := by
      field_simp [hr3_pos.ne']
      ring
    linarith
  have hfrac_lt : (4 * (r4 : ℝ) + 15) / ((r3 : ℝ) + 1) < ε := by
    have h4r4_real : (4 * (r4 : ℝ) + 15) * (M : ℝ) < (r3 : ℝ) + 1 := by
      exact_mod_cast h4r4_M_lt
    have hr3_pos : (0 : ℝ) < (r3 : ℝ) + 1 := by positivity
    have hdiv1 : (4 * (r4 : ℝ) + 15) / ((r3 : ℝ) + 1) < 1 / (M : ℝ) := by
      rw [div_lt_div_iff₀ hr3_pos hM_pos]
      linarith
    have hdiv2 : 1 / (M : ℝ) < ε := by
      rw [div_lt_iff₀ hM_pos, mul_comm]
      exact (div_lt_iff₀ hε).mp hM_gt
    exact lt_trans hdiv1 hdiv2
  dsimp only [Pi.div_apply]
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ha_upper), neg_sub]
  linarith

end OMA.P_oeis_a379857

theorem OMA.solution : OMA.R_oeis_a379857_R1.H2 := OMA.P_oeis_a379857.a_equiv
