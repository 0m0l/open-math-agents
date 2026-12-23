import OMAStatements.S_oeis_a226115

/-!
# Exact alternating-prime mex through the 32nd prime

Find the least missing positive value by checking both sides: every
smaller positive value has an interval witness, and no interval gives the
claimed missing value. The prime prefix is independently certified.
Source: https://oeis.org/A226115
Credit: @kimihiro64
-/

namespace OMA.R_oeis_a226115_R1

open OMA.S_oeis_a226115

private def qp (k : ℕ) : ℕ := ([0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131] : List ℕ)[k]!

private def mex (k : ℕ) : ℕ := ([0,1,2,3,6,7,10,11,14,18,18,20,20,24,24,28,28,34,34,40,40,42,42,46,46,46,54,56,56,58,58,60,64] : List ℕ)[k]!

private def pairFor (v : ℕ) : ℕ × ℕ :=
  ([(0,0), (1,2), (2,3), (1,4), (1,3), (2,4), (2,5), (2,6), (1,5), (3,5), (2,7), (4,8), (1,7), (3,7), (2,9), (5,7), (1,9), (3,9), (1,11), (5,9), (2,13), (7,9), (1,13), (7,11), (2,15), (8,10), (1,15), (6,12), (4,17), (9,13), (2,17), (8,12), (1,17), (8,14), (4,19), (10,12), (2,19), (10,14), (1,19), (12,14), (1,21), (8,18), (2,23), (10,16), (1,23), (13,15), (5,26), (12,18), (4,25), (14,16), (2,25), (13,17), (1,25), (15,17), (1,27), (16,18), (1,29), (13,19), (8,31), (15,19), (3,32), (15,21), (6,31), (13,23)] : List (ℕ × ℕ))[v]!

private def alt (k m : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc k m, (-1) ^ (m-j) * (qp j : ℤ)

private def gap (u v : ℕ) : Prop :=
  ∀ i : Fin (v-u-1), ¬ Nat.Prime (u+1+i.val)

private instance (u v : ℕ) : Decidable (gap u v) := by unfold gap; infer_instance

private theorem next_prime {u v k : ℕ} (h : Nat.nth Nat.Prime k = u)
    (hp : v.Prime) (hlt : u < v) (hg : gap u v) :
    Nat.nth Nat.Prime (k+1) = v := by
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have ha : u < Nat.nth Nat.Prime (k+1) := by
    rw [← h]
    exact (Nat.nth_lt_nth hi).mpr (by omega)
  have hb : Nat.nth Nat.Prime (k+1) ≤ v := by
    by_contra! no
    have bb := Nat.le_nth_of_lt_nth_succ no hp
    omega
  by_contra! ne
  let z := Nat.nth Nat.Prime (k+1)
  have hz : z.Prime := Nat.nth_mem_of_infinite hi _
  have hd : z < v := lt_of_le_of_ne hb ne
  let i : Fin (v-u-1) := ⟨z-u-1,by dsimp [z]; omega⟩
  have he : u+1+i.val = z := by dsimp [i,z]; omega
  exact hg i (he.symm ▸ hz)

set_option maxHeartbeats 2000000 in
private theorem primeCert :
    ∀ j : Fin 31, (qp (j.val+2)).Prime ∧ qp (j.val+1) < qp (j.val+2) ∧
      gap (qp (j.val+1)) (qp (j.val+2)) := by decide +kernel

private theorem nth_cert (j : ℕ) (hj : j < 32) : Nat.nth Nat.Prime j = qp (j+1) := by
  induction j with
  | zero => exact Nat.nth_prime_zero_eq_two
  | succ j ih =>
    obtain ⟨hp,hl,hg⟩ := primeCert ⟨j,by omega⟩
    exact next_prime (ih (by omega)) hp hl hg

private theorem prime_table {j : ℕ} (h0 : 0 < j) (h1 : j ≤ 32) : pr j = qp j := by
  unfold pr
  simpa only [show j-1+1=j by omega] using nth_cert (j-1) (by omega)

private theorem alt_eq {k m : ℕ} (hk : 0 < k) (hm : m ≤ 32) :
    (∑ j ∈ Finset.Icc k m, (-1) ^ (m - j) * (pr j : ℤ)) = alt k m := by
  unfold alt
  apply Finset.sum_congr rfl
  intro j hj
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hj
  rw [prime_table (by omega) (by omega)]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
private theorem coverCert :
    ∀ v : Fin 64, 0 < v.val →
      let km := pairFor v.val
      0 < km.1 ∧ km.1 < km.2 ∧ (v.val : ℤ) = alt km.1 km.2 := by decide +kernel

set_option maxRecDepth 3000 in
set_option maxHeartbeats 4000000 in
private theorem horizonCert :
    ∀ n : Fin 33, 0 < n.val →
      0 < mex n.val ∧ mex n.val ≤ 64 ∧
      ∀ v : Fin (mex n.val), 0 < v.val → (pairFor v.val).2 ≤ n.val := by decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent1 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 4) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent5 (n : ℕ) (hl : 5 ≤ n) (hu : n ≤ 8) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent9 (n : ℕ) (hl : 9 ≤ n) (hu : n ≤ 12) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent13 (n : ℕ) (hl : 13 ≤ n) (hu : n ≤ 16) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent17 (n : ℕ) (hl : 17 ≤ n) (hu : n ≤ 20) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent21 (n : ℕ) (hl : 21 ≤ n) (hu : n ≤ 24) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent25 (n : ℕ) (hl : 25 ≤ n) (hu : n ≤ 28) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private theorem absent29 (n : ℕ) (hl : 29 ≤ n) (hu : n ≤ 32) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  interval_cases n <;> decide +kernel

private theorem absent (n : ℕ) (hn : 0 < n) (hu : n ≤ 32) :
    ∀ k m : Fin (n+1), 0 < k.val → k.val < m.val → (mex n : ℤ) ≠ alt k.val m.val := by
  by_cases h1 : n ≤ 4
  · exact absent1 n (by omega) h1
  by_cases h5 : n ≤ 8
  · exact absent5 n (by omega) h5
  by_cases h9 : n ≤ 12
  · exact absent9 n (by omega) h9
  by_cases h13 : n ≤ 16
  · exact absent13 n (by omega) h13
  by_cases h17 : n ≤ 20
  · exact absent17 n (by omega) h17
  by_cases h21 : n ≤ 24
  · exact absent21 n (by omega) h21
  by_cases h25 : n ≤ 28
  · exact absent25 n (by omega) h25
  exact absent29 n (by omega) hu

private theorem actual (n : ℕ) (hn : 0 < n) (hu : n ≤ 32) : a n = mex n := by
  obtain ⟨hp,hcap,hw⟩ := horizonCert ⟨n,by omega⟩ hn
  change 0 < mex n at hp
  change mex n ≤ 64 at hcap
  change (∀ v : Fin (mex n), 0 < v.val → (pairFor v.val).2 ≤ n) at hw
  unfold a
  have missing : mex n ∈ {v : ℕ | 0 < v ∧ ¬ ∃ k m : ℕ, 0 < k ∧ k < m ∧ m ≤ n ∧
      (v : ℤ) = ∑ j ∈ Finset.Icc k m, (-1) ^ (m - j) * (pr j : ℤ)} := by
    refine ⟨hp,?_⟩
    rintro ⟨k,m,hk,hkm,hm,he⟩
    rw [alt_eq hk (by omega)] at he
    exact absent n hn hu ⟨k,by omega⟩ ⟨m,by omega⟩ hk hkm he
  refine le_antisymm (Nat.sInf_le missing) (le_csInf ⟨_,missing⟩ ?_)
  intro v hv
  by_contra! hlt
  change 0 < v ∧ _ at hv
  obtain ⟨hk,hkm,he⟩ := coverCert ⟨v,by omega⟩ hv.1
  have hm := hw ⟨v,hlt⟩ hv.1
  apply hv.2
  refine ⟨_,_,hk,hkm,hm,?_⟩
  rw [alt_eq hk (le_trans hm hu)]
  exact he

private theorem sqrt_cert (l u b q : ℕ)
    (hl : ((l : ℝ)/100)^2 ≤ 2*(b : ℝ)) (hu : (q : ℝ) ≤ ((u : ℝ)/100)^2)
    (hgap : (u : ℝ)/100 - 7/10 < (l : ℝ)/100) :
    Real.sqrt (2*(b : ℝ)) > Real.sqrt q - 7/10 := by
  have low := (Real.le_sqrt (by positivity : 0 ≤ (l : ℝ)/100)
    (by positivity : 0 ≤ 2*(b : ℝ))).mpr hl
  have high := (Real.sqrt_le_left (by positivity : 0 ≤ (u : ℝ)/100)).mpr hu
  linarith

private theorem small_sqrt (n : ℕ) (hn : 0 < n) (hu : n ≤ 32) :
    Real.sqrt (2*(a n : ℝ)) > Real.sqrt (pr n) - 7/10 := by
  rw [actual n hn hu, prime_table hn hu]
  interval_cases n
  · exact sqrt_cert 141 142 1 2 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 200 174 2 3 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 244 224 3 5 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 346 265 6 7 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 374 332 7 11 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 447 361 10 13 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 469 413 11 17 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 529 436 14 19 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 600 480 18 23 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 600 539 18 29 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 632 557 20 31 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 632 609 20 37 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 692 641 24 41 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 692 656 24 43 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 748 686 28 47 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 748 729 28 53 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 824 769 34 59 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 824 782 34 61 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 894 819 40 67 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 894 843 40 71 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 916 855 42 73 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 916 889 42 79 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 959 912 46 83 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 959 944 46 89 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 959 985 46 97 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 1039 1005 54 101 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 1058 1015 56 103 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 1058 1035 56 107 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 1077 1045 58 109 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 1077 1064 58 113 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 1095 1127 60 127 (by norm_num) (by norm_num) (by norm_num)
  · exact sqrt_cert 1131 1145 64 131 (by norm_num) (by norm_num) (by norm_num)

private theorem small_even (n : ℕ) (hn : 7 < n) (hu : n ≤ 32) : Even (a n) := by
  rw [actual n (by omega) hu]
  interval_cases n <;> decide +kernel

def H1 : Prop := ∀ n : ℕ, 32 < n →
  Real.sqrt (2 * (a n : ℝ)) > Real.sqrt (pr n) - 7 / 10

def H2 : Prop := ∀ n : ℕ, 32 < n → Even (a n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a226115.main := by
  intro h1 h2
  constructor
  · intro n hn
    by_cases ht : n ≤ 32
    · exact small_sqrt n hn ht
    · exact h1 n (by omega)
  · intro n hn
    by_cases ht : n ≤ 32
    · exact small_even n hn ht
    · exact h2 n (by omega)

end OMA.R_oeis_a226115_R1
