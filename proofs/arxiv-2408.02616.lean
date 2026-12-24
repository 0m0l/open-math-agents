import OMAStatements.S_arxiv_2408_02616
import Mathlib

namespace OMA.P2408

open PowerSeries

def Agree (φ : PowerSeries ℚ) (a : List ℤ) : Prop :=
  ∀ k < 14, coeff k φ = ((a.getD k 0 : ℤ) : ℚ)

def mulL (a b : List ℤ) : List ℤ :=
  (List.range 14).map (fun n => ∑ i ∈ Finset.range (n + 1), a.getD i 0 * b.getD (n - i) 0)

def powL (a : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulL (powL a n) a

def geomL (m : ℕ) : List ℤ := (List.range 14).map (fun k => if m ∣ k then 1 else 0)

lemma getD_mulL (a b : List ℤ) (k : ℕ) (hk : k < 14) :
    (mulL a b).getD k 0 = ∑ i ∈ Finset.range (k + 1), a.getD i 0 * b.getD (k - i) 0 := by
  simp [mulL, hk]

lemma getD_geomL (m k : ℕ) (hk : k < 14) :
    (geomL m).getD k 0 = if m ∣ k then 1 else 0 := by
  simp [geomL, hk]

lemma agree_mul {φ ψ : PowerSeries ℚ} {a b : List ℤ} (ha : Agree φ a) (hb : Agree ψ b) :
    Agree (φ * ψ) (mulL a b) := by
  intro k hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, getD_mulL _ _ _ hk]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_range] at hi
  rw [ha i (by omega), hb (k - i) (by omega)]

lemma agree_one : Agree 1 [1] := by
  intro k hk
  rw [coeff_one]
  rcases k with _ | k <;> simp

lemma agree_pow {φ : PowerSeries ℚ} {a : List ℤ} (ha : Agree φ a) (n : ℕ) :
    Agree (φ ^ n) (powL a n) := by
  induction n with
  | zero => simpa [powL] using agree_one
  | succ n ih => rw [pow_succ]; exact agree_mul ih ha

lemma inv_geom (m : ℕ) (hm : 0 < m) :
    ((1 - X ^ m : PowerSeries ℚ))⁻¹ = mk (fun k => if m ∣ k then (1 : ℚ) else 0) := by
  rw [PowerSeries.inv_eq_iff_mul_eq_one]
  · ext k
    rw [mul_sub, mul_one, map_sub, mul_comm, coeff_X_pow_mul', coeff_mk, coeff_one]
    split_ifs with h1 h2 h3 h4 h5 h6 <;> simp_all [coeff_mk]
    all_goals first
      | omega
      | (exact h2 ((Nat.dvd_sub_iff_left h1 (dvd_refl m)).mpr ‹_›))
      | (exact ‹¬ m ∣ k - m› ((Nat.dvd_sub_iff_left h1 (dvd_refl m)).mp ‹_›))
      | (exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero ‹_›) ‹m ∣ k›) (by omega))
      | (rcases Nat.lt_or_ge m k with h | h
         · exact h
         · exact absurd (show m ∣ k from (show k = m by omega) ▸ dvd_refl m) ‹_›)
  · simp [hm.ne']

lemma agree_geom (m : ℕ) (hm : 0 < m) : Agree ((1 - X ^ m : PowerSeries ℚ)⁻¹) (geomL m) := by
  intro k hk
  rw [inv_geom m hm, coeff_mk, getD_geomL m k hk]
  split_ifs <;> simp

lemma agree_geom_big (m : ℕ) (hm : 14 ≤ m) :
    Agree ((1 - X ^ m : PowerSeries ℚ)⁻¹) (geomL 14) := by
  intro k hk
  rw [inv_geom m (by omega), coeff_mk, getD_geomL 14 k hk]
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; simp
  · have h1 : ¬ m ∣ k := fun hd => by have := Nat.le_of_dvd h hd; omega
    have h2 : ¬ 14 ∣ k := fun hd => by have := Nat.le_of_dvd h hd; omega
    simp [h1, h2]

lemma tail (N : ℕ) : Agree (∏ n ∈ Finset.Ico 7 (N + 1),
    ((1 - X ^ (2 * n) : PowerSeries ℚ)⁻¹) ^ 12) (geomL 14) := by
  have hpow : powL (geomL 14) 12 = geomL 14 := by decide +kernel
  have hmul : mulL (geomL 14) (geomL 14) = geomL 14 := by decide +kernel
  have h1 : Agree 1 (geomL 14) := by
    intro k hk
    rw [getD_geomL 14 k hk, coeff_one]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · have h2 : ¬ 14 ∣ k := fun hd => by have := Nat.le_of_dvd h hd; omega
      simp [h2, h.ne']
  induction N with
  | zero => simpa using h1
  | succ N ih =>
    rcases Nat.lt_or_ge (N + 1) 7 with h | h
    · rw [Finset.Ico_eq_empty_of_le (by omega)]; simpa using h1
    · rw [Finset.prod_Ico_succ_top (by omega)]
      have := agree_mul ih (agree_pow (agree_geom_big (2 * (N + 1)) (by omega)) 12)
      rwa [hpow, hmul] at this

def headL : List ℤ :=
  mulL (mulL (mulL (mulL (mulL (mulL [1] (powL (geomL (2 * 1)) 12)) (powL (geomL (2 * 2)) 12))
    (powL (geomL (2 * 3)) 12)) (powL (geomL (2 * 4)) 12)) (powL (geomL (2 * 5)) 12))
    (powL (geomL (2 * 6)) 12)

lemma final_eq : mulL [1, 0, -1] (mulL headL (geomL 14)) =
    [1, 0, 11, 0, 78, 0, 430, 0, 2015, 0, 8373, 0, 31706, 0] := by
  decide +kernel

lemma agree_quad : Agree (1 - X ^ 2 : PowerSeries ℚ) [1, 0, -1] := by
  intro k hk
  rw [map_sub, coeff_one, coeff_X_pow]
  interval_cases k <;> simp

lemma head : Agree (∏ n ∈ Finset.Ico 1 7, ((1 - X ^ (2 * n) : PowerSeries ℚ)⁻¹) ^ 12) headL := by
  rw [Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 6), Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 5),
    Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 4), Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 3),
    Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 2), Finset.prod_Ico_succ_top (by norm_num : 1 ≤ 1),
    Finset.Ico_self, Finset.prod_empty]
  exact agree_mul (agree_mul (agree_mul (agree_mul (agree_mul (agree_mul agree_one
    (agree_pow (agree_geom _ (by norm_num)) 12)) (agree_pow (agree_geom _ (by norm_num)) 12))
    (agree_pow (agree_geom _ (by norm_num)) 12)) (agree_pow (agree_geom _ (by norm_num)) 12))
    (agree_pow (agree_geom _ (by norm_num)) 12)) (agree_pow (agree_geom _ (by norm_num)) 12)

end OMA.P2408

open PowerSeries OMA.P2408 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2408_02616.main := by
  intro N hN
  have hsplit : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := rfl
  rw [hsplit, ← Finset.prod_Ico_consecutive _ (show 1 ≤ 7 by norm_num) (show 7 ≤ N + 1 by omega)]
  have hA := agree_mul agree_quad (agree_mul head (tail N))
  rw [final_eq] at hA
  ext k
  rw [coeff_trunc]
  split_ifs with hk
  · rw [hA k hk]
    interval_cases k <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]
  · have : k ≠ 0 ∧ k ≠ 2 ∧ k ≠ 4 ∧ k ≠ 6 ∧ k ≠ 8 ∧ k ≠ 10 ∧ k ≠ 12 := by omega
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one, this]
