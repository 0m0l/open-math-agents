import OMAReductions.R_oeis_a282570_R1

-- Step oeis-a282570.R1.H1: hypothesis H1 of reduction oeis-a282570.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 51 < n → n ≤ 1000 → 0 < a n
-- Method: bit k of `mask` is set exactly for the multiplicatively perfect k ≤ 1000; every set bit is checked against the
-- definition `MP` by kernel evaluation. Every n in 52..1000 is then i + (n - i) with i in `tList` and both bits set.

namespace OMA.A282570H1Proof

open OMA.S_oeis_a282570

/-- Boolean form of `MP`. -/
def mpb (k : ℕ) : Bool := decide (0 < k ∧ ∏ d ∈ k.divisors, d = k ^ 2)

/-- Bit k is set exactly when k ≤ 1000 is multiplicatively perfect (A007422). -/
def mask : ℕ :=
  0x4a22486020c8a088604e26022ca240c0a6400a0c488006a08c86a22c08c84a2602480a620c8ec2a284a84082000e24c0480020a4a820648682c6a0c0ac8262222642a40468e0200842a8884e846208244804a8c2ca8422ec8880440a48628028042ee26e040a860042c806e0622cc88400e8e42422468840ce0c60c542

/-- Every set bit of `mask` below `s + m` and at least `s` is a multiplicatively perfect number. -/
def maskOk (s m : ℕ) : Bool := (List.range' s m).all fun k => !mask.testBit k || mpb k

theorem maskOk1 : maskOk 0 500 = true := by decide +kernel
theorem maskOk2 : maskOk 500 205 = true := by decide +kernel
theorem maskOk3 : maskOk 705 165 = true := by decide +kernel
theorem maskOk4 : maskOk 870 131 = true := by decide +kernel

theorem mp_of_maskOk {s m k : ℕ} (h : maskOk s m = true) (h1 : s ≤ k) (h2 : k < s + m) (hb : mask.testBit k = true) :
    MP k := by
  have hk := List.all_eq_true.1 h k (by simp only [List.mem_range'_1]; omega)
  rw [hb] at hk
  have hm : mpb k = true := by simpa using hk
  exact (of_decide_eq_true hm : 0 < k ∧ ∏ d ∈ k.divisors, d = k ^ 2)

theorem mp_of_bit {k : ℕ} (hk : k ≤ 1000) (hb : mask.testBit k = true) : MP k := by
  by_cases c1 : k < 500
  · exact mp_of_maskOk maskOk1 (by omega) (by omega) hb
  by_cases c2 : k < 705
  · exact mp_of_maskOk maskOk2 (by omega) (by omega) hb
  by_cases c3 : k < 870
  · exact mp_of_maskOk maskOk3 (by omega) (by omega) hb
  · exact mp_of_maskOk maskOk4 (by omega) (by omega) hb

/-- First parts used for the decompositions. -/
def tList : List ℕ := [38, 1, 143, 8, 33, 27, 106, 65, 26, 51, 129, 10, 35, 39]

/-- n has a decomposition i + (n - i) with i in `tList` and both bits of `mask` set. -/
def goodN (n : ℕ) : Bool := tList.any (fun i => decide (i ≤ n) && mask.testBit i && mask.testBit (n - i))

theorem cover1 : (List.range' 52 475).all goodN = true := by decide +kernel
theorem cover2 : (List.range' 527 474).all goodN = true := by decide +kernel

theorem good_of {n : ℕ} (h1 : 51 < n) (h2 : n ≤ 1000) : goodN n = true := by
  by_cases h : n < 527
  · exact List.all_eq_true.1 cover1 n (by simp only [List.mem_range'_1]; omega)
  · exact List.all_eq_true.1 cover2 n (by simp only [List.mem_range'_1]; omega)

end OMA.A282570H1Proof

open OMA.A282570H1Proof in
theorem OMA.solution : OMA.R_oeis_a282570_R1.H1 := by
  intro n h1 h2
  have hg := good_of h1 h2
  simp only [goodN, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨i, -, ⟨hin, hib⟩, hjb⟩ := hg
  have hfin : {t : ℕ × ℕ | OMA.S_oeis_a282570.P n t.1 t.2}.Finite := by
    refine Set.Finite.subset (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).finite_toSet ?_
    intro t ht
    simp only [Set.mem_ofPred_eq, OMA.S_oeis_a282570.P] at ht
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range]
    omega
  unfold OMA.S_oeis_a282570.a
  rw [Set.ncard_pos hfin]
  exact ⟨(i, n - i), by omega, mp_of_bit (by omega) hib, mp_of_bit (by omega) hjb⟩
