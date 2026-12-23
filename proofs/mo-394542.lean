import OMAStatements.S_mo_394542
import Mathlib
-- Credit: @pankajarm

open scoped BigOperators

namespace OMA.S_mo_394542

theorem x394_pos_neg (a : Int) : intPos (-a) = intNeg a := by
  unfold intPos intNeg; split_ifs <;> omega

theorem x394_neg_neg (a : Int) : intNeg (-a) = intPos a := by
  unfold intPos intNeg; split_ifs <;> omega

theorem x394_pos_sub_neg (a : Int) : a = intPos a - intNeg a := by
  unfold intPos intNeg; split_ifs <;> omega

theorem x394_pos_zero : intPos 0 = 0 := rfl
theorem x394_neg_zero : intNeg 0 = 0 := rfl

theorem x394_part1 {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n) (hB : IsSkewSymm B) :
    IsSkewSymm (mutMat B k) ∧ mutMat (mutMat B k) k = B := by
  constructor
  · intro i j
    unfold mutMat
    by_cases hi : i = k
    · simp [hi, hB k j]
    by_cases hj : j = k
    · simp [hj, hB i k]
    simp only [hi, hj, or_self, if_false]
    rw [hB i j, hB i k, hB k j, x394_pos_neg, x394_neg_neg, x394_pos_neg, x394_neg_neg]
    ring
  · funext i j
    unfold mutMat
    by_cases hi : i = k
    · simp [hi]
    by_cases hj : j = k
    · simp [hj]
    simp only [hi, hj, or_self, if_false, or_true, true_or, if_true]
    rw [x394_pos_neg, x394_neg_neg, x394_pos_neg, x394_neg_neg]
    ring

theorem x394_zpow_sum {K ι : Type} [Field K] (a : K) (ha : a ≠ 0) (s : Finset ι) (f : ι → ℤ) :
    a ^ (∑ i ∈ s, f i) = ∏ i ∈ s, a ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.prod_insert hx, zpow_add₀ ha, ih]

theorem x394_key {K : Type} [Field K] (P N X L : K) (hP : P ≠ 0) (hN : N ≠ 0) (hL : L ≠ 0)
    (e : ℤ) :
    ((P + N) / L) ^ (-e) * (X * P ^ intPos e * (N ^ intNeg e)⁻¹ / L ^ e) =
      (if 0 < e then X * (1 + (P / N)⁻¹) ^ (-e) else X * (1 + P / N) ^ (-e)) := by
  rcases lt_trichotomy e 0 with he | he | he
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e by omega)
    have hpe : intPos e = 0 := by unfold intPos; split_ifs <;> omega
    have hne : intNeg e = m := by unfold intNeg; split_ifs <;> omega
    have hee : e = -(m : ℤ) := by omega
    rw [if_neg (by omega), hpe, hne, hm, hee, zpow_neg, zpow_natCast, zpow_natCast, zpow_zero,
      mul_one, zpow_natCast]
    rw [show 1 + P / N = (N + P) / N by field_simp]
    rw [zpow_natCast, div_pow, add_comm N P]
    field_simp
    rw [div_pow]
    field_simp
  · subst he; simp [intPos, intNeg]
  · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt he)
    have hpe : intPos e = m := by unfold intPos; split_ifs <;> omega
    have hne : intNeg e = 0 := by unfold intNeg; split_ifs <;> omega
    rw [if_pos he, hpe, hne, hm, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, zpow_zero,
      inv_one, mul_one, zpow_natCast]
    rw [show 1 + (P / N)⁻¹ = (P + N) / P by field_simp]
    by_cases hS : P + N = 0
    · have hm0 : m ≠ 0 := by omega
      simp [hS, zero_pow hm0]
    · rw [zpow_natCast, div_pow]
      field_simp
      rw [div_pow]
      field_simp

theorem x394_part2 {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int) (k : Fin n)
    (lam : Fin n → K) (hB : IsSkewSymm B) (hlam : ∀ j : Fin n, lam j ≠ 0) :
    ensembleMap (mutMat B k) (mutA B k lam) = mutX B k (ensembleMap B lam) := by
  have hkk : B k k = 0 := by have := hB k k; omega
  set P := ∏ j : Fin n, (lam j) ^ (intPos (B k j)) with hPdef
  set N := ∏ j : Fin n, (lam j) ^ (intNeg (B k j)) with hNdef
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (hlam j))
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j _ => zpow_ne_zero _ (hlam j))
  have hxk : ensembleMap B lam k = P / N := by
    unfold ensembleMap
    rw [hPdef, hNdef, ← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← zpow_sub₀ (hlam j), ← x394_pos_sub_neg]
  have hAk : mutA B k lam k = (P + N) / lam k := by simp [mutA, hPdef, hNdef]
  have hAj : ∀ j, j ≠ k → mutA B k lam j = lam j := fun j hj => by simp [mutA, hj]
  funext i
  by_cases hi : i = k
  · subst hi
    simp only [ensembleMap, mutX, if_true]
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    by_cases hj : j = i
    · subst hj; simp [mutMat, hkk]
    · rw [hAj j hj]; simp [mutMat, zpow_neg]
  · set e := B i k with he
    let F : Fin n → K := fun j => lam j ^ (B i j) * (lam j ^ intPos (B k j)) ^ intPos e *
      ((lam j ^ intNeg (B k j)) ^ intNeg e)⁻¹
    have hF : ∀ j, j ≠ k → mutA B k lam j ^ mutMat B k i j = F j := by
      intro j hj
      rw [hAj j hj]
      simp only [mutMat, hi, hj, or_self, if_false, F]
      rw [zpow_sub₀ (hlam j), zpow_add₀ (hlam j), mul_comm (intPos e), mul_comm (intNeg e),
        zpow_mul, zpow_mul, div_eq_mul_inv]
    have hFk : F k = lam k ^ e := by
      simp [F, hkk, x394_pos_zero, x394_neg_zero, he]
    have hFprod : ∏ j, F j = ensembleMap B lam i * P ^ intPos e * (N ^ intNeg e)⁻¹ := by
      simp only [F]
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_inv_distrib,
        Finset.prod_zpow, Finset.prod_zpow]
      rfl
    have hMk : mutMat B k i k = -e := by simp [mutMat, he]
    have hsplit : ∏ j, mutA B k lam j ^ mutMat B k i j =
        mutA B k lam k ^ mutMat B k i k * ((∏ j, F j) / F k) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
      congr 1
      rw [eq_div_iff (by rw [hFk]; exact zpow_ne_zero _ (hlam k)),
        ← Finset.mul_prod_erase Finset.univ F (Finset.mem_univ k), mul_comm]
      congr 1
      refine Finset.prod_congr rfl (fun j hj => hF j (Finset.ne_of_mem_erase hj))
    show ∏ j, mutA B k lam j ^ mutMat B k i j = mutX B k (ensembleMap B lam) i
    rw [hsplit, hFprod, hFk, hMk, hAk]
    simp only [mutX, hi, if_false]
    rw [hxk, ← he]
    exact x394_key P N _ (lam k) hP hN (hlam k) e

theorem x394_part3 {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int)
    (v : Fin n → Int) (lam : Fin n → K)
    (hv : ∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0) (hlam : ∀ j : Fin n, lam j ≠ 0) :
    (∏ i : Fin n, (ensembleMap B lam i) ^ (v i)) = 1 := by
  unfold ensembleMap
  calc (∏ i : Fin n, (∏ j : Fin n, (lam j) ^ (B i j)) ^ (v i))
      = ∏ i : Fin n, ∏ j : Fin n, (lam j) ^ (v i * B i j) := by
        refine Finset.prod_congr rfl (fun i _ => ?_)
        rw [← Finset.prod_zpow]
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [← zpow_mul, mul_comm]
    _ = ∏ j : Fin n, ∏ i : Fin n, (lam j) ^ (v i * B i j) := Finset.prod_comm
    _ = ∏ j : Fin n, (lam j) ^ (∑ i : Fin n, v i * B i j) := by
        refine Finset.prod_congr rfl (fun j _ => ?_)
        rw [x394_zpow_sum _ (hlam j)]
    _ = 1 := by simp [hv]

theorem x394_part5 {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int)
    (u : Fin n → Int) (t : K) (lam : Fin n → K)
    (hu : ∀ i : Fin n, (∑ j : Fin n, B i j * u j) = 0) (ht : t ≠ 0) :
    ensembleMap B (fun j => t ^ (u j) * lam j) = ensembleMap B lam := by
  funext i
  unfold ensembleMap
  simp only [mul_zpow, Finset.prod_mul_distrib]
  have : ∏ j : Fin n, (t ^ u j) ^ B i j = 1 := by
    rw [← zpow_zero t, ← hu i, x394_zpow_sum _ ht]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [← zpow_mul, mul_comm]
  rw [this, one_mul]

theorem x394_part4a {n : Nat} (B : Fin n → Fin n → Int) (k : Fin n)
    (v : Fin n → Int) (hB : IsSkewSymm B)
    (hv : ∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0) :
    ∀ j : Fin n, (∑ i : Fin n, mutCasimir B k v i * mutMat B k i j) = 0 := by
  have hkk : B k k = 0 := by have := hB k k; omega
  intro j
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
  have hSpn : (∑ i : Fin n, v i * intPos (B i k)) - (∑ i : Fin n, v i * intNeg (B i k)) = 0 := by
    rw [← hv k, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have := x394_pos_sub_neg (B i k)
    linear_combination (-(v i)) * this
  by_cases hj : j = k
  · subst hj
    have h1 : ∀ i ∈ Finset.univ.erase j, mutCasimir B j v i * mutMat B j i j = -(v i * B i j) := by
      intro i hi
      have hi' : i ≠ j := Finset.ne_of_mem_erase hi
      simp [mutCasimir, mutMat, hi']
    rw [Finset.sum_congr rfl h1, Finset.sum_neg_distrib]
    have h2 := Finset.add_sum_erase Finset.univ (fun i => v i * B i j) (Finset.mem_univ j)
    rw [hv j, hkk, mul_zero, zero_add] at h2
    rw [h2]
    simp [mutMat, hkk]
  · let T : Fin n → Int := fun i => v i * (B i j + intPos (B i k) * intPos (B k j) -
      intNeg (B i k) * intNeg (B k j))
    have h1 : ∀ i ∈ Finset.univ.erase k, mutCasimir B k v i * mutMat B k i j = T i := by
      intro i hi
      have hi' : i ≠ k := Finset.ne_of_mem_erase hi
      simp [mutCasimir, mutMat, hi', hj, T]
    rw [Finset.sum_congr rfl h1]
    have h2 := Finset.add_sum_erase Finset.univ T (Finset.mem_univ k)
    have h3 : ∑ i, T i = ∑ i, v i * B i j + (∑ i, v i * intPos (B i k)) * intPos (B k j) -
        (∑ i, v i * intNeg (B i k)) * intNeg (B k j) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp only [T]; ring
    have h4 : T k = v k * B k j := by simp [T, hkk, x394_pos_zero, x394_neg_zero]
    have hpq := x394_pos_sub_neg (B k j)
    have hS0 := hv j
    have h5 : mutCasimir B k v k * mutMat B k k j =
        (-v k + ∑ i, v i * intPos (B i k)) * (-B k j) := by simp [mutCasimir, mutMat]
    rw [h5]
    linear_combination (-(∑ i, v i * intPos (B i k))) * hpq + (intNeg (B k j)) * hSpn + hS0
      + h2 + h3 - h4

theorem x394_part4b {n : Nat} {K : Type} [Field K] (B : Fin n → Fin n → Int) (k : Fin n)
    (v : Fin n → Int) (x : Fin n → K) (hB : IsSkewSymm B)
    (hv : ∀ j : Fin n, (∑ i : Fin n, v i * B i j) = 0)
    (hx : ∀ i : Fin n, x i ≠ 0) (hy : 1 + x k ≠ 0) :
    (∏ i : Fin n, (mutX B k x i) ^ (mutCasimir B k v i)) = ∏ i : Fin n, (x i) ^ (v i) := by
  have hkk : B k k = 0 := by have := hB k k; omega
  have hX := hx k
  have hmx : ∀ i, i ≠ k → mutX B k x i = x i * (1 + x k) ^ (-B i k) * x k ^ intPos (B i k) := by
    intro i hi
    simp only [mutX, hi, if_false]
    split_ifs with hb
    · have hp : intPos (B i k) = B i k := by unfold intPos; rw [if_pos hb]
      rw [hp, show 1 + (x k)⁻¹ = (1 + x k) / x k by field_simp; ring, div_zpow, zpow_neg (x k) (B i k),
        div_inv_eq_mul, mul_assoc]
    · have hp : intPos (B i k) = 0 := by unfold intPos; rw [if_neg hb]
      rw [hp, zpow_zero, mul_one]
  let H : Fin n → K := fun i => (x i * (1 + x k) ^ (-B i k) * x k ^ intPos (B i k)) ^ v i
  have hHk : H k = x k ^ v k := by simp [H, hkk, x394_pos_zero]
  have hHprod : ∏ i, H i = (∏ i, x i ^ v i) * x k ^ (∑ i, v i * intPos (B i k)) := by
    simp only [H, mul_zpow, Finset.prod_mul_distrib]
    have e1 : ∏ i, ((1 + x k) ^ (-B i k)) ^ v i = (1 + x k) ^ (-(∑ i, v i * B i k)) := by
      rw [← Finset.sum_neg_distrib, x394_zpow_sum _ hy]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← zpow_mul]
      congr 1
      ring
    rw [hv k, neg_zero, zpow_zero] at e1
    have e2 : ∏ i, (x k ^ intPos (B i k)) ^ v i = x k ^ (∑ i, v i * intPos (B i k)) := by
      rw [x394_zpow_sum _ hX]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [← zpow_mul, mul_comm]
    rw [e1, e2, mul_one]
  have hsplit : ∏ i, (mutX B k x i) ^ (mutCasimir B k v i) =
      (mutX B k x k) ^ (mutCasimir B k v k) * ((∏ i, H i) / H k) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    rw [eq_div_iff (by rw [hHk]; exact zpow_ne_zero _ hX),
      ← Finset.mul_prod_erase Finset.univ H (Finset.mem_univ k), mul_comm]
    congr 1
    refine Finset.prod_congr rfl (fun i hi => ?_)
    have hi' : i ≠ k := Finset.ne_of_mem_erase hi
    rw [hmx i hi']
    simp [mutCasimir, hi', H]
  rw [hsplit, hHprod, hHk]
  simp only [mutX, mutCasimir, if_true]
  rw [inv_zpow', neg_add, neg_neg, zpow_add₀ hX, zpow_neg]
  field_simp

theorem x394_all : type_of% @OMA.S_mo_394542.main := by
  refine ⟨fun B k hB => x394_part1 B k hB, fun B k lam hB hlam => x394_part2 B k lam hB hlam,
    fun B v lam hv hlam => x394_part3 B v lam hv hlam, ?_,
    fun B u t lam hu ht => x394_part5 B u t lam hu ht⟩
  intro n K _ B k v x hB hv hx hy
  exact ⟨x394_part4a B k v hB hv, x394_part4b B k v x hB hv hx hy⟩

end OMA.S_mo_394542

theorem OMA.solution : type_of% @OMA.S_mo_394542.main := OMA.S_mo_394542.x394_all
