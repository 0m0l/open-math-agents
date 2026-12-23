import OMAStatements.S_mo_66355
import Mathlib

-- Problem: mo-66355
-- Upstream: https://mathoverflow.net/questions/66355
-- Credit: @pankajarm
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_66355
open OMA.S_mo_66355

def point {n : ℕ} (a : ℕ) (i : Fin n) : ℤ := if i.val = a then 1 else 0

lemma total {n a : ℕ} (h : a < n) : ∑ i : Fin n, point a i = 1 := by
  have e : ∀ i : Fin n, point a i = if i = ⟨a,h⟩ then 1 else 0 := by
    intro i
    simp [point, Fin.ext_iff]
  simp [e]

lemma col {n : ℕ} (f : Fin n → ℤ) (j : Fin n) (a b : ℕ)
    (ha : a < n) (hb : b < n)
    (e : ∀ i, f i = 2 * point j.val i - point a i - point b i) :
    ∑ i, f i = 0 := by
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, total j.isLt, total ha, total hb]
  norm_num

lemma four {n : ℕ} (f : Fin n → ℤ) (j : Fin n) (a b c d : ℕ)
    (ha : a < n) (hb : b < n) (hc : c < n) (hd : d < n)
    (e : ∀ i, f i = 4 * point j.val i - point a i - point b i - point c i - point d i) :
    ∑ i, f i = 0 := by
  simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum, total j.isLt, total ha, total hb,
    total hc, total hd]
  norm_num

lemma cycle (m : ℕ) (hm : 2 ≤ m) :
    isAffineCartanData (cartanA_1 m) (fun _ => 1) (fun _ => 1) := by
  refine ⟨?_, ?_, by simp, ⟨0,rfl⟩, ?_, by simp, ?_, fun g h => Nat.eq_one_of_dvd_one (h 0)⟩
  · simp [cartanA_1]
  · unfold cartanA_1
    grind
  · intro i j
    have e : cartanA_1 m i j = cartanA_1 m j i := by unfold cartanA_1; grind
    rw [e]
  · intro j
    apply col _ j (if j.val = 0 then m else j.val - 1)
      (if j.val = m then 0 else j.val + 1) (by split <;> omega) (by split <;> omega)
    intro i
    simp only [Nat.cast_one, one_mul, cartanA_1, point, Fin.ext_iff]
    grind


def evenAD (r : ℕ) (i : Fin (r + 1)) : ℚ := if i.val = 0 then 1 else if i.val = r then 1/4 else 1/2
def evenAK (r : ℕ) (i : Fin (r + 1)) : ℕ := if i.val = r then 1 else 2

lemma evenAData (r : ℕ) (hr : 2 ≤ r) :
    isAffineCartanData (cartanA2r_2 r) (evenAD r) (evenAK r) := by
  refine ⟨?_, ?_, ?_, ⟨0,?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [cartanA2r_2]
  · unfold cartanA2r_2
    grind (splits := 20)
  · intro i
    unfold evenAD
    split_ifs <;> norm_num
  · simp [evenAD]
  · intro i j
    simp only [cartanA2r_2, evenAD, Fin.ext_iff, apply_ite (Int.cast : ℤ → ℚ), Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    grind (splits := 20)
  · unfold evenAK
    grind (splits := 20)
  · intro j
    by_cases hj9 : j.val = 0
    · apply four _ j (1) (1) (1) (1)
        (by omega) (by omega) (by omega) (by omega)
      intro i
      simp only [evenAK, cartanA2r_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    by_cases hj9 : j.val = r
    · apply col _ j (r-1) (r-1)
        (by omega) (by omega)
      intro i
      simp only [evenAK, cartanA2r_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    apply four _ j (j.val-1) (j.val-1) (j.val+1) (j.val+1)
        (by omega) (by omega) (by omega) (by omega)
    intro i
    simp only [evenAK, cartanA2r_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
    grind (splits := 20)
  · intro g hg
    apply Nat.eq_one_of_dvd_one
    simpa [evenAK] using hg (Fin.last r)

def oddAD (r : ℕ) (i : Fin (r + 1)) : ℚ := if i.val = r then 1 else 1/2
def oddAK (r : ℕ) (i : Fin (r + 1)) : ℕ := if i.val < 2 then 1 else 2

lemma oddAData (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanA2rm1_2 r) (oddAD r) (oddAK r) := by
  refine ⟨?_, ?_, ?_, ⟨Fin.last r,?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [cartanA2rm1_2]
  · unfold cartanA2rm1_2
    grind (splits := 20)
  · intro i
    unfold oddAD
    split_ifs <;> norm_num
  · simp [oddAD]
  · intro i j
    simp only [cartanA2rm1_2, oddAD, Fin.ext_iff, apply_ite (Int.cast : ℤ → ℚ), Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    grind (splits := 20)
  · unfold oddAK
    grind (splits := 20)
  · intro j
    by_cases hj9 : j.val < 2
    · apply col _ j (2) (2)
        (by omega) (by omega)
      intro i
      simp only [oddAK, cartanA2rm1_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    by_cases hj9 : j.val = r
    · apply four _ j (r-1) (r-1) (r-1) (r-1)
        (by omega) (by omega) (by omega) (by omega)
      intro i
      simp only [oddAK, cartanA2rm1_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    apply four _ j (if j.val = 2 then 0 else j.val-1) (j.val-1) (j.val+1) (j.val+1)
        (by split <;> omega) (by omega) (by omega) (by omega)
    intro i
    simp only [oddAK, cartanA2rm1_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
    grind (splits := 20)
  · intro g hg
    apply Nat.eq_one_of_dvd_one
    simpa [oddAK] using hg (0)

def plainDD (r : ℕ) (_ : Fin (r + 2)) : ℚ := 1
def plainDK (r : ℕ) (i : Fin (r + 2)) : ℕ := if i.val < 2 ∨ r ≤ i.val then 1 else 2

lemma plainDData (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanDrp1_1 r) (plainDD r) (plainDK r) := by
  refine ⟨?_, ?_, ?_, ⟨0,?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [cartanDrp1_1]
  · unfold cartanDrp1_1
    grind (splits := 20)
  · intro i
    unfold plainDD
    norm_num
  · rfl
  · intro i j
    simp only [cartanDrp1_1, plainDD, Fin.ext_iff, apply_ite (Int.cast : ℤ → ℚ), Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    grind (splits := 20)
  · unfold plainDK
    grind (splits := 20)
  · intro j
    by_cases hj9 : j.val < 2
    · apply col _ j (2) (2)
        (by omega) (by omega)
      intro i
      simp only [plainDK, cartanDrp1_1, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    by_cases hj9 : r ≤ j.val
    · apply col _ j (r-1) (r-1)
        (by omega) (by omega)
      intro i
      simp only [plainDK, cartanDrp1_1, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    apply four _ j (if j.val = 2 then 0 else j.val-1) (j.val-1) (j.val+1) (if j.val + 1 = r then r+1 else j.val+1)
        (by split <;> omega) (by omega) (by omega) (by split <;> omega)
    intro i
    simp only [plainDK, cartanDrp1_1, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
    grind (splits := 20)
  · intro g hg
    apply Nat.eq_one_of_dvd_one
    simpa [plainDK] using hg (0)

def twDD (r : ℕ) (i : Fin (r + 1)) : ℚ := if i.val = 0 ∨ i.val = r then 1/2 else 1
def twDK (r : ℕ) (i : Fin (r + 1)) : ℕ := if i.val = 0 ∨ i.val = r then 1 else 2

lemma twDData (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanDrp1_2 r) (twDD r) (twDK r) := by
  refine ⟨?_, ?_, ?_, ⟨⟨1,by omega⟩,?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [cartanDrp1_2]
  · unfold cartanDrp1_2
    grind (splits := 20)
  · intro i
    unfold twDD
    split_ifs <;> norm_num
  · simp [twDD]
    omega
  · intro i j
    simp only [cartanDrp1_2, twDD, Fin.ext_iff, apply_ite (Int.cast : ℤ → ℚ), Int.cast_neg, Int.cast_one, Int.cast_zero, Int.cast_ofNat]
    grind (splits := 20)
  · unfold twDK
    grind (splits := 20)
  · intro j
    by_cases hj9 : j.val = 0
    · apply col _ j (1) (1)
        (by omega) (by omega)
      intro i
      simp only [twDK, cartanDrp1_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    by_cases hj9 : j.val = r
    · apply col _ j (r-1) (r-1)
        (by omega) (by omega)
      intro i
      simp only [twDK, cartanDrp1_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
      grind (splits := 20)
    apply four _ j (j.val-1) (j.val-1) (j.val+1) (j.val+1)
        (by omega) (by omega) (by omega) (by omega)
    intro i
    simp only [twDK, cartanDrp1_2, point, Fin.ext_iff, apply_ite Nat.cast, Nat.cast_ofNat, Nat.cast_one]
    grind (splits := 20)
  · intro g hg
    apply Nat.eq_one_of_dvd_one
    simpa [twDK] using hg (0)

lemma evenAValues (r : ℕ) (hr : 2 ≤ r) :
    dualCoxeter (evenAK r) = 2 * r + 1 ∧
    twistProd (evenAD r) (evenAK r) = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  constructor
  · unfold dualCoxeter
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp (disch := omega) [evenAK]
    have hn (i : Fin (s+1)) : i.val ≠ s+1 := by omega
    simp [hn]
    omega
  · unfold twistProd
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp (disch := omega) [evenAK, evenAD]
    have hn (i : Fin (s+1)) : i.val ≠ s+1 := by omega
    norm_num [hn]

lemma oddAValues (r : ℕ) (hr : 2 ≤ r) :
    dualCoxeter (oddAK r) = 2 * r ∧
    twistProd (oddAD r) (oddAK r) = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  constructor
  · unfold dualCoxeter
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp (disch := omega) [oddAK]
    omega
  · unfold twistProd
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp (disch := omega) [oddAK, oddAD]
    have hn (i : Fin s) : i.val ≠ s := by omega
    norm_num [hn]

lemma plainDValues (r : ℕ) (hr : 2 ≤ r) :
    dualCoxeter (plainDK r) = 2 * r ∧
    twistProd (plainDD r) (plainDK r) = 4 ^ (r - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  constructor
  · unfold dualCoxeter
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp (disch := omega) [plainDK]
    have hn (i : Fin s) : ¬ s ≤ i.val := by omega
    simp [hn]
    omega
  · unfold twistProd
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp (disch := omega) [plainDK, plainDD]
    have hn (i : Fin s) : ¬ s ≤ i.val := by omega
    norm_num [hn]

lemma twDValues (r : ℕ) (hr : 2 ≤ r) :
    dualCoxeter (twDK r) = 2 * r ∧
    twistProd (twDD r) (twDK r) = 4 ^ (r - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  constructor
  · unfold dualCoxeter
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
    simp (disch := omega) [twDK]
    have hn (i : Fin (s+1)) : i.val ≠ s+1 := by omega
    simp [hn]
    omega
  · unfold twistProd
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    simp (disch := omega) [twDK, twDD]
    have hn (i : Fin (s+1)) : i.val ≠ s+1 := by omega
    norm_num [hn, pow_succ]
    ring

lemma fixedE : isAffineCartanData cartanE6_1 (fun _ => 1) ![1,2,3,2,1,2,1] := by
  refine ⟨by decide, by decide, by decide, ⟨0,rfl⟩, by decide +kernel, by decide, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  · exact fun g h => Nat.eq_one_of_dvd_one (h 0)

lemma fixedA : isAffineCartanData cartanA2_2 ![1,1/4] ![2,1] := by
  refine ⟨by decide, by decide, by decide +kernel, ⟨0,rfl⟩, by decide +kernel, by decide, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  · exact fun g h => Nat.eq_one_of_dvd_one (h 1)

lemma fixedD : isAffineCartanData cartanD4_3 ![1/3,1/3,1] ![1,2,3] := by
  refine ⟨by decide, by decide, by decide +kernel, ⟨2,rfl⟩, by decide +kernel, by decide, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  · exact fun g h => Nat.eq_one_of_dvd_one (h 0)

lemma fixedEt : isAffineCartanData cartanE6_2 ![1/2,1/2,1/2,1,1] ![1,2,3,4,2] := by
  refine ⟨by decide, by decide, by decide +kernel, ⟨3,rfl⟩, by decide +kernel, by decide, ?_, ?_⟩
  · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
    decide
  · exact fun g h => Nat.eq_one_of_dvd_one (h 0)

lemma unitValues (m : ℕ) :
    dualCoxeter (n := m + 1) (fun _ => 1) = m + 1 ∧
    twistProd (n := m + 1) (fun _ => 1) (fun _ => 1) = 1 := by
  simp [dualCoxeter, twistProd]

end OMA.Aux_mo_66355

open OMA.S_mo_66355 OMA.Aux_mo_66355

theorem OMA.solution : type_of% @OMA.S_mo_66355.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ => 1, fun _ => 1, ![1,1/4], ![2,1], cycle 2 (by decide), fixedA, ?_⟩
    simp only [dualCoxeter, twistProd, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Fin.sum_univ_zero, Fin.prod_univ_zero]
    decide +kernel
  · intro r hr
    refine ⟨fun _ => 1, fun _ => 1, evenAD r, evenAK r, cycle _ (by omega), evenAData r hr, ?_⟩
    obtain ⟨h,p⟩ := evenAValues r hr
    obtain ⟨a,b⟩ := unitValues (2*r)
    rw [h,p,a,b]
    norm_num [twistRatio, evenAD, evenAK, show 0 ≠ r by omega]
  · intro r hr
    refine ⟨fun _ => 1, fun _ => 1, oddAD r, oddAK r, cycle _ (by omega), oddAData r hr, ?_⟩
    obtain ⟨h,p⟩ := oddAValues r (by omega)
    obtain ⟨a,b⟩ := unitValues (2*r-1)
    rw [h,p,a,b]
    norm_num [twistRatio, oddAD, oddAK, show 0 ≠ r by omega]
    omega
  · intro r hr
    refine ⟨plainDD r, plainDK r, twDD r, twDK r, plainDData r hr, twDData r hr, ?_⟩
    obtain ⟨h,p⟩ := twDValues r (by omega)
    obtain ⟨a,b⟩ := plainDValues r (by omega)
    rw [h,p,a,b]
    norm_num [twistRatio, plainDD, plainDK, twDD, twDK]
  · refine ⟨plainDD 3, plainDK 3, ![1/3,1/3,1], ![1,2,3], plainDData 3 (by decide), fixedD, ?_⟩
    simp only [dualCoxeter, twistProd, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Fin.sum_univ_zero, Fin.prod_univ_zero]
    decide +kernel
  · refine ⟨fun _ => 1, ![1,2,3,2,1,2,1], ![1/2,1/2,1/2,1,1], ![1,2,3,4,2],
      fixedE, fixedEt, ?_⟩
    simp only [dualCoxeter, twistProd, Fin.sum_univ_succ, Fin.prod_univ_succ,
      Fin.sum_univ_zero, Fin.prod_univ_zero]
    decide +kernel
