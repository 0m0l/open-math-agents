import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1

namespace Erdos470Step

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

private lemma propsum {N : ℕ} (hN : 0 < N) :
    ∑ d ∈ N.properDivisors, d + N = ∑ d ∈ N.divisors, d := by
  rw [← Nat.insert_self_properDivisors hN.ne', Finset.sum_insert Nat.self_notMem_properDivisors]
  ring

private lemma def_sig {d : ℕ} (hd0 : 0 < d) (h : d.Deficient) :
    ∑ x ∈ d.divisors, x < 2 * d := by
  have := propsum hd0
  unfold Nat.Deficient at h
  omega

private lemma mem_prop_mul {m k : ℕ} (hm : 0 < m) (hk : 2 ≤ k) :
    m ∈ (m * k).properDivisors := by
  rw [Nat.mem_properDivisors]
  exact ⟨dvd_mul_right m k, by nlinarith⟩

private lemma pow_ge_self {p e : ℕ} (hp : 1 ≤ p) (he : 1 ≤ e) : p ≤ p ^ e := by
  calc p = p ^ 1 := (pow_one p).symm
    _ ≤ p ^ e := Nat.pow_le_pow_right hp he

private lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = (∑ d ∈ n.divisors, d) - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

-- Subset-sum interval coverage
private def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

private lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

private lemma covered_mul_step {D E : Finset ℕ} {m hi bE : ℕ}
    (hm : 2 ≤ m) (hdisj : Disjoint D (E.image (m * ·)))
    (hcovD : Covered D 31 hi)
    (hcovE : Covered E 31 bE) (hbE : 31 ≤ bE)
    (hstep : 31 * m + 31 ≤ hi + 1) :
    Covered (D ∪ E.image (m * ·)) 31 (hi + m * bE) := by
  have hm_pos : 0 < m := by omega
  have hmul_inj : Function.Injective (m * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hm_pos h
  intro x hxlo hxhi
  by_cases h1 : x ≤ hi
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  · set y := min bE ((x - 31) / m)
    have hy_lo : 31 ≤ y := by
      apply le_min hbE
      exact (Nat.le_div_iff_mul_le hm_pos).mpr (by omega)
    have hy_hi : y ≤ bE := min_le_left _ _
    have hmy_le : m * y ≤ x - 31 :=
      (Nat.mul_le_mul_left m (min_le_right _ _)).trans (Nat.mul_div_le (x - 31) m)
    set z := x - m * y
    have hz_hi : z ≤ hi := by
      by_cases hmin : (x - 31) / m ≤ bE
      · have hy_eq : y = (x - 31) / m := min_eq_right hmin
        have hmod : (x - 31) - m * ((x - 31) / m) < m := by
          have := Nat.div_add_mod (x - 31) m
          have := Nat.mod_lt (x - 31) hm_pos
          omega
        have hm_le : m ≤ 31 * m := Nat.le_mul_of_pos_left m (by omega)
        change x - m * y ≤ hi
        rw [hy_eq]
        omega
      · have hy_eq : y = bE := min_eq_left (by omega)
        change x - m * y ≤ hi
        rw [hy_eq]
        omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (m * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (m * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, Finset.sum_image (fun a _ b _ h => hmul_inj h),
      ← Finset.mul_sum, hts2]
    omega

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

private lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨_, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

private def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

private lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

private lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

private def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

private lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

private def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

private lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

private def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

private def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

private def baseM : ℕ := 113591595
private def sigBaseM : ℕ := 227082240

private def baseDivs : List ℕ :=
  let all := [3, 5, 13, 19, 23, 31, 43].foldl
    (fun acc p => acc.flatMap fun x => [x, x * p]) [1]
  insSort (all.filter (· < baseM))

private def checkBaseM : Bool :=
  let pref := baseDivs.take 8
  let rest := baseDivs.drop 8
  strictlyInc baseDivs &&
  baseDivs.all (fun d => baseM % d == 0 && decide (d < baseM)) &&
  decide (31 ≤ pref.sum) &&
  checkBitsRange (subsetMask pref) 31 (pref.sum - 31) &&
  checkGreedy 31 pref.sum rest &&
  decide (baseDivs.sum = 113490645)

private lemma base_covered :
    ∃ D : Finset ℕ, (∀ d ∈ D, d ∣ baseM ∧ d < baseM) ∧ Covered D 31 113490614 := by
  have hchk : checkBaseM = true := by decide +kernel
  unfold checkBaseM at hchk
  set pref := baseDivs.take 8 with hpref
  set rest := baseDivs.drop 8 with hrest
  dsimp only at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hpsum⟩, hbits⟩, hgreedy⟩, hsum⟩ := hchk
  have hnd : baseDivs.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = baseDivs := List.take_append_drop 8 baseDivs
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hpnd := (List.nodup_append.mp hnd_split).1
  have hrnd := (List.nodup_append.mp hnd_split).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset 31 (pref.sum - 31) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hpnd (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) 31 (pref.sum + rest.sum - 31) :=
    checkGreedy_sound hgreedy hrnd hdisj hpsum hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = baseDivs.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = baseDivs.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨baseDivs.toFinset, fun d hd => ?_, hcov_all⟩
  have h := hdvd d (List.mem_toFinset.mp hd)
  exact ⟨Nat.dvd_of_mod_eq_zero h.1, h.2⟩

-- Eliminating excess = 30 via prime lists
private def C0 : ℕ := 7569408
private def D0 : ℕ := 7572773

private def primes1 : List ℕ := [
  3361, 3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499,
  3511, 3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613,
  3617, 3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733,
  3739, 3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877,
  3881, 3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007,
  4013, 4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133,
  4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261,
  4271, 4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421,
  4423, 4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549,
  4561, 4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679,
  4691, 4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817,
  4831, 4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969,
  4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099,
  5101, 5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237,
  5261, 5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407,
  5413, 5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519,
  5521, 5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657,
  5659, 5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801,
  5807, 5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903,
  5923, 5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079,
  6089, 6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217,
  6221, 6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337,
  6343, 6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481,
  6491, 6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653,
  6659, 6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737
]

private def primes2 : List ℕ := [
  3371, 3373, 3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511,
  3517, 3527, 3529, 3533, 3539, 3541, 3547, 3557, 3559, 3571, 3581, 3583, 3593, 3607, 3613, 3617,
  3623, 3631, 3637, 3643, 3659, 3671, 3673, 3677, 3691, 3697, 3701, 3709, 3719, 3727, 3733, 3739,
  3761, 3767, 3769, 3779, 3793, 3797, 3803, 3821, 3823, 3833, 3847, 3851, 3853, 3863, 3877, 3881,
  3889, 3907, 3911, 3917, 3919, 3923, 3929, 3931, 3943, 3947, 3967, 3989, 4001, 4003, 4007, 4013,
  4019, 4021, 4027, 4049, 4051, 4057, 4073, 4079, 4091, 4093, 4099, 4111, 4127, 4129, 4133, 4139,
  4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241, 4243, 4253, 4259, 4261, 4271,
  4273, 4283, 4289, 4297, 4327, 4337, 4339, 4349, 4357, 4363, 4373, 4391, 4397, 4409, 4421, 4423,
  4441, 4447, 4451, 4457, 4463, 4481, 4483, 4493, 4507, 4513, 4517, 4519, 4523, 4547, 4549, 4561,
  4567, 4583, 4591, 4597, 4603, 4621, 4637, 4639, 4643, 4649, 4651, 4657, 4663, 4673, 4679, 4691,
  4703, 4721, 4723, 4729, 4733, 4751, 4759, 4783, 4787, 4789, 4793, 4799, 4801, 4813, 4817, 4831,
  4861, 4871, 4877, 4889, 4903, 4909, 4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973,
  4987, 4993, 4999, 5003, 5009, 5011, 5021, 5023, 5039, 5051, 5059, 5077, 5081, 5087, 5099, 5101,
  5107, 5113, 5119, 5147, 5153, 5167, 5171, 5179, 5189, 5197, 5209, 5227, 5231, 5233, 5237, 5261,
  5273, 5279, 5281, 5297, 5303, 5309, 5323, 5333, 5347, 5351, 5381, 5387, 5393, 5399, 5407, 5413,
  5417, 5419, 5431, 5437, 5441, 5443, 5449, 5471, 5477, 5479, 5483, 5501, 5503, 5507, 5519, 5521,
  5527, 5531, 5557, 5563, 5569, 5573, 5581, 5591, 5623, 5639, 5641, 5647, 5651, 5653, 5657, 5659,
  5669, 5683, 5689, 5693, 5701, 5711, 5717, 5737, 5741, 5743, 5749, 5779, 5783, 5791, 5801, 5807,
  5813, 5821, 5827, 5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923,
  5927, 5939, 5953, 5981, 5987, 6007, 6011, 6029, 6037, 6043, 6047, 6053, 6067, 6073, 6079, 6089,
  6091, 6101, 6113, 6121, 6131, 6133, 6143, 6151, 6163, 6173, 6197, 6199, 6203, 6211, 6217, 6221,
  6229, 6247, 6257, 6263, 6269, 6271, 6277, 6287, 6299, 6301, 6311, 6317, 6323, 6329, 6337, 6343,
  6353, 6359, 6361, 6367, 6373, 6379, 6389, 6397, 6421, 6427, 6449, 6451, 6469, 6473, 6481, 6491,
  6521, 6529, 6547, 6551, 6553, 6563, 6569, 6571, 6577, 6581, 6599, 6607, 6619, 6637, 6653, 6659,
  6661, 6673, 6679, 6689, 6691, 6701, 6703, 6709, 6719, 6733, 6737, 6761, 6763, 6779, 6781, 6791,
  6793, 6803, 6823, 6827, 6829, 6833, 6841, 6857, 6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917,
  6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991, 6997, 7001, 7013, 7019, 7027, 7039, 7043,
  7057, 7069, 7079, 7103, 7109, 7121, 7127, 7129, 7151, 7159, 7177, 7187, 7193, 7207, 7211, 7213,
  7219, 7229, 7237, 7243, 7247, 7253, 7283, 7297, 7307, 7309, 7321, 7331, 7333, 7349, 7351, 7369,
  7393, 7411, 7417, 7433, 7451, 7457, 7459, 7477, 7481, 7487, 7489, 7499, 7507, 7517, 7523, 7529,
  7537, 7541, 7547, 7549, 7559, 7561, 7573, 7577, 7583, 7589, 7591, 7603, 7607, 7621, 7639, 7643,
  7649, 7669, 7673, 7681, 7687, 7691, 7699, 7703, 7717, 7723, 7727, 7741, 7753, 7757, 7759, 7789,
  7793, 7817, 7823, 7829, 7841, 7853, 7867, 7873, 7877, 7879, 7883, 7901, 7907, 7919, 7927, 7933,
  7937, 7949, 7951, 7963, 7993, 8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093,
  8101, 8111, 8117, 8123, 8147, 8161, 8167, 8171, 8179, 8191, 8209, 8219, 8221, 8231, 8233, 8237,
  8243, 8263, 8269, 8273, 8287, 8291, 8293, 8297, 8311, 8317, 8329, 8353, 8363, 8369, 8377, 8387,
  8389, 8419, 8423, 8429, 8431, 8443, 8447, 8461, 8467, 8501, 8513, 8521, 8527, 8537, 8539, 8543,
  8563, 8573, 8581, 8597, 8599, 8609, 8623, 8627, 8629, 8641, 8647, 8663, 8669, 8677, 8681, 8689,
  8693, 8699, 8707, 8713, 8719, 8731, 8737, 8741, 8747, 8753, 8761, 8779, 8783, 8803, 8807, 8819,
  8821, 8831, 8837, 8839, 8849, 8861, 8863, 8867, 8887, 8893, 8923, 8929, 8933, 8941, 8951, 8963,
  8969, 8971, 8999, 9001, 9007, 9011, 9013, 9029, 9041, 9043, 9049, 9059, 9067, 9091, 9103, 9109,
  9127, 9133, 9137, 9151, 9157, 9161, 9173, 9181, 9187, 9199, 9203, 9209, 9221, 9227, 9239, 9241,
  9257, 9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397,
  9403, 9413, 9419, 9421, 9431, 9433, 9437, 9439, 9461, 9463, 9467, 9473, 9479, 9491, 9497, 9511,
  9521, 9533, 9539, 9547, 9551, 9587, 9601, 9613, 9619, 9623, 9629, 9631, 9643, 9649, 9661, 9677,
  9679, 9689, 9697, 9719, 9721, 9733, 9739, 9743, 9749, 9767, 9769, 9781, 9787, 9791, 9803, 9811,
  9817, 9829, 9833, 9839, 9851, 9857, 9859, 9871, 9883, 9887, 9901, 9907, 9923, 9929, 9931, 9941,
  9949, 9967, 9973, 10007, 10009, 10037, 10039, 10061, 10067, 10069, 10079, 10091, 10093, 10099, 10103, 10111,
  10133, 10139, 10141, 10151, 10159, 10163, 10169, 10177, 10181, 10193, 10211, 10223, 10243, 10247, 10253, 10259,
  10267, 10271, 10273, 10289, 10301, 10303, 10313, 10321, 10331, 10333, 10337, 10343, 10357, 10369, 10391, 10399,
  10427, 10429, 10433, 10453, 10457, 10459, 10463, 10477, 10487, 10499, 10501, 10513, 10529, 10531, 10559, 10567,
  10589, 10597, 10601, 10607, 10613, 10627, 10631, 10639, 10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711,
  10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799, 10831, 10837, 10847, 10853, 10859, 10861, 10867,
  10883, 10889, 10891, 10903, 10909, 10937, 10939, 10949, 10957, 10973, 10979, 10987, 10993, 11003, 11027, 11047,
  11057, 11059, 11069, 11071, 11083, 11087, 11093, 11113, 11117, 11119, 11131, 11149, 11159, 11161, 11171, 11173,
  11177, 11197, 11213, 11239, 11243, 11251, 11257, 11261, 11273, 11279, 11287, 11299, 11311, 11317, 11321, 11329,
  11351, 11353, 11369, 11383, 11393, 11399, 11411, 11423, 11437, 11443, 11447, 11467, 11471, 11483, 11489, 11491,
  11497, 11503, 11519, 11527, 11549, 11551, 11579, 11587, 11593, 11597, 11617, 11621, 11633, 11657, 11677, 11681,
  11689, 11699, 11701, 11717, 11719, 11731, 11743, 11777, 11779, 11783, 11789, 11801, 11807, 11813, 11821, 11827,
  11831, 11833, 11839, 11863, 11867, 11887, 11897, 11903, 11909, 11923, 11927, 11933, 11939, 11941, 11953, 11959,
  11969, 11971, 11981, 11987, 12007, 12011, 12037, 12041, 12043, 12049, 12071, 12073, 12097, 12101, 12107, 12109,
  12113, 12119, 12143, 12149, 12157, 12161, 12163, 12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263,
  12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343, 12347, 12373, 12377, 12379, 12391, 12401, 12409, 12413,
  12421, 12433, 12437, 12451, 12457, 12473, 12479, 12487, 12491, 12497, 12503, 12511, 12517, 12527, 12539, 12541,
  12547, 12553, 12569, 12577, 12583, 12589, 12601, 12611, 12613, 12619, 12637, 12641, 12647, 12653, 12659, 12671,
  12689, 12697, 12703, 12713, 12721, 12739, 12743, 12757, 12763, 12781, 12791, 12799, 12809, 12821, 12823, 12829,
  12841, 12853, 12889, 12893, 12899, 12907, 12911, 12917, 12919, 12923, 12941, 12953, 12959, 12967, 12973, 12979,
  12983, 13001, 13003, 13007, 13009, 13033, 13037, 13043, 13049, 13063, 13093, 13099, 13103, 13109, 13121, 13127,
  13147, 13151, 13159, 13163, 13171, 13177, 13183, 13187, 13217, 13219, 13229, 13241, 13249, 13259, 13267, 13291,
  13297, 13309, 13313, 13327, 13331, 13337, 13339, 13367, 13381, 13397, 13399, 13411, 13417, 13421, 13441, 13451,
  13457, 13463, 13469, 13477, 13487, 13499, 13513, 13523, 13537, 13553, 13567, 13577, 13591, 13597
]

private def hasSmallDiv (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if p < d * d then false
    else if p % d == 0 then true
    else hasSmallDiv p fuel (d + 2)

private lemma hasSmallDiv_sound {p fuel d : ℕ} (hd3 : 3 ≤ d)
    (h : hasSmallDiv p fuel d = true) : ¬ p.Prime := by
  induction fuel generalizing d with
  | zero => simp [hasSmallDiv] at h
  | succ fuel ih =>
    unfold hasSmallDiv at h
    split_ifs at h with h1 h2
    · simp only [beq_iff_eq] at h2
      intro hp
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h2
      have hle : d * d ≤ p := Nat.le_of_not_lt h1
      have hlt : d < p := by
        calc d < 3 * d := by omega
          _ ≤ d * d := Nat.mul_le_mul_right d hd3
          _ ≤ p := hle
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1' | heq <;> omega
    · exact ih (by omega) h

private def coversOdd (next : ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | cnt + 1, ps =>
    match ps with
    | p :: rest =>
      if next == p then coversOdd (next + 2) cnt rest
      else hasSmallDiv next 65 3 && coversOdd (next + 2) cnt ps
    | [] => hasSmallDiv next 65 3 && coversOdd (next + 2) cnt []

private lemma coversOdd_sound : ∀ {cnt next : ℕ} {ps : List ℕ},
    coversOdd next cnt ps = true →
    ∀ q, next ≤ q → q < next + 2 * cnt → (q - next) % 2 = 0 → q.Prime → q ∈ ps
  | 0, _, _, _, q, hlo, hhi, _, _ => by omega
  | cnt + 1, next, ps, hchk, q, hlo, hhi, hpar, hq => by
    cases ps with
    | nil =>
      simp only [coversOdd, Bool.and_eq_true] at hchk
      by_cases hqn : q = next
      · subst hqn
        exact False.elim (hasSmallDiv_sound (by decide) hchk.1 hq)
      · exact coversOdd_sound hchk.2 q (by omega) (by omega) (by omega) hq
    | cons p rest =>
      simp only [coversOdd] at hchk
      split_ifs at hchk with heq
      · simp only [beq_iff_eq] at heq
        by_cases hqn : q = next
        · subst hqn heq
          exact List.mem_cons_self ..
        · have hin := coversOdd_sound hchk q (by omega) (by omega) (by omega) hq
          exact List.mem_cons_of_mem _ hin
      · simp only [Bool.and_eq_true] at hchk
        by_cases hqn : q = next
        · subst hqn
          exact False.elim (hasSmallDiv_sound (by decide) hchk.1 hq)
        · exact coversOdd_sound hchk.2 q (by omega) (by omega) (by omega) hq

private def checkQ2List (A B lo hi : ℕ) : List ℕ → Bool
  | [] => true
  | q2 :: rest =>
    if q2 < lo then checkQ2List A B lo hi rest
    else if hi < q2 then true
    else
      let denom := A * q2 - B
      let num := B * q2 + B - 1
      if num % denom == 0 then false
      else checkQ2List A B lo hi rest

private lemma checkQ2List_sound {A B lo hi : ℕ} : ∀ {ps : List ℕ},
    ps.Pairwise (· < ·) →
    checkQ2List A B lo hi ps = true →
    ∀ q2 ∈ ps, lo ≤ q2 → q2 ≤ hi → (B * q2 + B - 1) % (A * q2 - B) ≠ 0
  | [], _, _, _, hm, _, _ => by simp at hm
  | p :: rest, hpw, hchk, q2, hm, hlo, hhi => by
    have hpw' := List.pairwise_cons.mp hpw
    unfold checkQ2List at hchk
    by_cases h1 : p < lo
    · rw [if_pos h1] at hchk
      rcases List.mem_cons.mp hm with rfl | hmem
      · omega
      · exact checkQ2List_sound hpw'.2 hchk q2 hmem hlo hhi
    · rw [if_neg h1] at hchk
      by_cases h2 : hi < p
      · rcases List.mem_cons.mp hm with rfl | hmem
        · omega
        · have hlt := hpw'.1 q2 hmem
          omega
      · rw [if_neg h2] at hchk
        dsimp only at hchk
        by_cases h3 : (B * p + B - 1) % (A * p - B) = 0
        · rw [if_pos (by simp [h3])] at hchk
          simp at hchk
        · rw [if_neg (by simp [h3])] at hchk
          rcases List.mem_cons.mp hm with rfl | hmem
          · exact h3
          · exact checkQ2List_sound hpw'.2 hchk q2 hmem hlo hhi

private def checkQ1Item (q1 : ℕ) : Bool :=
  let A := 3365 * q1 - C0
  let B := C0 * (q1 + 1)
  let lo := max (B / A + 1) (q1 + 2)
  let hi := (2 * B) / A
  checkQ2List A B lo hi primes2

private def checkAllPrimes : List ℕ → Bool
  | [] => true
  | q1 :: rest => checkQ1Item q1 && checkAllPrimes rest

private lemma checkAllPrimes_sound : ∀ {ps : List ℕ},
    checkAllPrimes ps = true → ∀ q1 ∈ ps, checkQ1Item q1 = true
  | [], _, _, hm => by simp at hm
  | p :: rest, hchk, q1, hm => by
    simp only [checkAllPrimes, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hm with rfl | hmem
    · exact hchk.1
    · exact checkAllPrimes_sound hchk.2 q1 hmem

private lemma primes1_complete :
    ∀ q1, 3361 ≤ q1 → q1 ≤ 6747 → Odd q1 → q1.Prime → q1 ∈ primes1 := by
  have hchk : coversOdd 3361 ((6747 - 3361) / 2 + 1) primes1 = true := by decide +kernel
  intro q1 hlo hhi ho hq
  rcases ho with ⟨k, rfl⟩
  exact coversOdd_sound hchk (2 * k + 1) hlo (by omega) (by omega) hq

private lemma primes2_complete :
    ∀ q2, 3363 ≤ q2 → q2 ≤ 13607 → Odd q2 → q2.Prime → q2 ∈ primes2 := by
  have hchk : coversOdd 3363 ((13607 - 3363) / 2 + 1) primes2 = true := by decide +kernel
  intro q2 hlo hhi ho hq
  rcases ho with ⟨k, rfl⟩
  exact coversOdd_sound hchk (2 * k + 1) hlo (by omega) (by omega) hq

private lemma primes2_pairwise : primes2.Pairwise (· < ·) :=
  strictlyInc_pairwise (by decide +kernel)

private lemma all_primes_ok : checkAllPrimes primes1 = true := by decide +kernel

private lemma no_excess_30 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime)
    (ho1 : Odd q1) (ho2 : Odd q2)
    (h3361 : 3361 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3)
    (heq : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3 = 1) : False := by
  have hgt : D0 * q1 * q2 * q3 < C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by omega
  have hq1_le : q1 ≤ 6747 := by
    by_contra hnot
    have h6748 : 6748 ≤ q1 := by omega
    have h6750 : 6750 ≤ q2 := by omega
    have h6752 : 6752 ≤ q3 := by omega
    have m1 : (q1 + 1) * 6748 ≤ 6749 * q1 := by nlinarith
    have m2 : (q2 + 1) * 6750 ≤ 6751 * q2 := by nlinarith
    have m3 : (q3 + 1) * 6752 ≤ 6753 * q3 := by nlinarith
    have hm : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (6748 * 6750 * 6752) ≤
        (C0 * 6749 * 6751 * 6753) * (q1 * q2 * q3) := by
      calc C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (6748 * 6750 * 6752)
          = C0 * ((q1 + 1) * 6748) * ((q2 + 1) * 6750) * ((q3 + 1) * 6752) := by ring
        _ ≤ C0 * (6749 * q1) * (6751 * q2) * (6753 * q3) := by gcongr
        _ = (C0 * 6749 * 6751 * 6753) * (q1 * q2 * q3) := by ring
    have hc : C0 * 6749 * 6751 * 6753 ≤ D0 * 6748 * 6750 * 6752 := by decide
    have hm2 : (C0 * 6749 * 6751 * 6753) * (q1 * q2 * q3) ≤
        (D0 * q1 * q2 * q3) * (6748 * 6750 * 6752) := by
      calc (C0 * 6749 * 6751 * 6753) * (q1 * q2 * q3)
          ≤ (D0 * 6748 * 6750 * 6752) * (q1 * q2 * q3) := Nat.mul_le_mul_right _ hc
        _ = (D0 * q1 * q2 * q3) * (6748 * 6750 * 6752) := by ring
    have hle : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) ≤ D0 * q1 * q2 * q3 :=
      Nat.le_of_mul_le_mul_right (hm.trans hm2) (by decide)
    omega
  have hmem1 : q1 ∈ primes1 := primes1_complete q1 h3361 hq1_le ho1 hq1
  have hsum_eq : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) = D0 * q1 * q2 * q3 + 1 := by omega
  have h3365 : C0 < 3365 * q1 := by dsimp [C0]; omega
  set A := 3365 * q1 - C0
  set B := C0 * (q1 + 1)
  have hposA : 0 < A := by omega
  have hposB : 0 < B := by dsimp [B, C0]; positivity
  have hz : (C0 : ℤ) * (q1 + 1) * (q2 + 1) * (q3 + 1) = (D0 : ℤ) * q1 * q2 * q3 + 1 := by
    exact_mod_cast hsum_eq
  have hdz : (D0 : ℤ) = (C0 : ℤ) + 3365 := by decide
  rw [hdz] at hz
  have hident : (((3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1)) * q3) -
      (C0 * (q1 + 1) * q2 + C0 * (q1 + 1) - 1) =
      ((C0 : ℤ) + 3365) * q1 * q2 * q3 + 1 - C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) := by ring
  have hzeq : ((3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1)) * q3 =
      C0 * (q1 + 1) * q2 + C0 * (q1 + 1) - 1 := by linarith
  have hBA : B < A * q2 := by
    by_contra hnot
    have hle : (A : ℤ) * q2 ≤ B := by exact_mod_cast Nat.le_of_not_lt hnot
    have hAz : (A : ℤ) = 3365 * q1 - C0 := by dsimp [A]; omega
    have hBz : (B : ℤ) = C0 * (q1 + 1) := by simp [B]
    have hq3_nn : (0 : ℤ) ≤ q3 := Int.natCast_nonneg q3
    have hcoeff : (3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1) ≤ 0 := by
      rw [← hAz, ← hBz]; linarith
    have hnonpos : ((3365 * (q1 : ℤ) - C0) * q2 - C0 * (q1 + 1)) * q3 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcoeff hq3_nn
    have hpos_rhs : (0 : ℤ) < C0 * (q1 + 1) * q2 + C0 * (q1 + 1) - 1 := by
      have hC0z : (1 : ℤ) < C0 := by norm_num [C0]
      have hq1p : (1 : ℤ) ≤ (q1 : ℤ) + 1 := by linarith [Int.natCast_nonneg q1]
      have h1 : (C0 : ℤ) ≤ C0 * ((q1 : ℤ) + 1) := le_mul_of_one_le_right (by linarith) hq1p
      have h2 : (0 : ℤ) ≤ C0 * ((q1 : ℤ) + 1) * q2 :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Int.natCast_nonneg q2)
      linarith
    linarith
  have hmul : (A * q2 - B) * q3 = B * q2 + B - 1 := by
    zify [h3365.le, hBA.le, show 1 ≤ B * q2 + B by omega]
    dsimp [A, B]
    zify [h3365.le]
    exact hzeq
  have hmod0 : (B * q2 + B - 1) % (A * q2 - B) = 0 := by
    rw [← hmul, Nat.mul_mod_right]
  have hdiv_le : B / A + 1 ≤ q2 := by
    have hdiv : B / A * A ≤ B := Nat.div_mul_le_self B A
    have hlt : B / A * A < q2 * A := by rw [Nat.mul_comm q2 A]; omega
    have hlt2 := Nat.lt_of_mul_lt_mul_right hlt
    omega
  have hB_lt : B * q2 + B - 1 < B * (q2 + 2) := by
    have h2 : B * (q2 + 2) = B * q2 + 2 * B := by ring
    omega
  have hAB2 : A * q2 < 2 * B := by
    have hlt1 : (A * q2 - B) * (q2 + 2) ≤ (A * q2 - B) * q3 :=
      Nat.mul_le_mul_left _ h23
    have hlt3 : (A * q2 - B) * (q2 + 2) < B * (q2 + 2) := by omega
    have hlt4 := Nat.lt_of_mul_lt_mul_right hlt3
    omega
  have hq2_hiA : q2 ≤ (2 * B) / A := by
    have hle5 : q2 * A ≤ 2 * B := by rw [Nat.mul_comm q2 A]; omega
    exact (Nat.le_div_iff_mul_le hposA).mpr hle5
  have hq2_13607 : q2 ≤ 13607 := by
    by_contra hnot
    have h13608 : 13608 ≤ q2 := by omega
    have hA1 : A * 13608 ≤ A * q2 := Nat.mul_le_mul_left A h13608
    have hle_sum : C0 * 13608 + 2 * B ≤ (3365 * q1) * 13608 := by
      calc C0 * 13608 + 2 * B
          = 15138816 * q1 + 103019642880 := by dsimp [B, C0]; ring
        _ ≤ 15138816 * q1 + 30652104 * 3361 := by norm_num
        _ ≤ 15138816 * q1 + 30652104 * q1 := Nat.add_le_add_left (Nat.mul_le_mul_left _ h3361) _
        _ = (3365 * q1) * 13608 := by ring
    have hA2 : 2 * B ≤ A * 13608 := by
      dsimp [A]
      rw [Nat.sub_mul]
      exact Nat.le_sub_of_add_le' hle_sum
    omega
  have hmem2 : q2 ∈ primes2 := primes2_complete q2 (by omega) hq2_13607 ho2 hq2
  have hq1_item := checkAllPrimes_sound all_primes_ok q1 hmem1
  unfold checkQ1Item at hq1_item
  exact checkQ2List_sound primes2_pairwise hq1_item q2 hmem2 (max_le hdiv_le h12) hq2_hiA hmod0

private lemma coprime_baseM {q : ℕ} (hq : q.Prime) (h44 : 44 ≤ q) :
    Nat.Coprime baseM q := by
  refine (hq.coprime_iff_not_dvd.mpr ?_).symm
  intro hdvd
  rw [show baseM = 3 * 5 * 13 * 19 * 23 * 31 * 43 by decide] at hdvd
  have h1 : q ∣ 3 ∨ q ∣ 5 ∨ q ∣ 13 ∨ q ∣ 19 ∨ q ∣ 23 ∨ q ∣ 31 ∨ q ∣ 43 := by
    simp only [hq.dvd_mul] at hdvd
    tauto
  rcases h1 with h | h | h | h | h | h | h <;>
    exact absurd (Nat.le_of_dvd (by decide) h) (by omega)

private lemma covered_scale_step {D P : Finset ℕ} {M : List ℕ} {qprod hi sb : ℕ}
    (hD_dvd : ∀ d ∈ D, d ∣ baseM ∧ d < baseM)
    (hcop : Nat.Coprime baseM qprod)
    (hP_mem : ∀ x ∈ P, ∃ k ∈ M, k ∣ qprod ∧ ∃ d ∈ D, x = k * d)
    (hcovP : Covered P 31 hi)
    (hcovD : Covered D 31 sb) (hsb : 31 ≤ sb) (m : ℕ)
    (hm2 : 2 ≤ m) (hm_dvd : m ∣ qprod) (hm_not : m ∉ M)
    (hstep : 31 * m + 31 ≤ hi + 1) :
    ∃ P' : Finset ℕ,
      (∀ x ∈ P', ∃ k ∈ m :: M, k ∣ qprod ∧ ∃ d ∈ D, x = k * d) ∧
      Covered P' 31 (hi + m * sb) := by
  have hdisj : Disjoint P (D.image (m * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxP hxE
    obtain ⟨k, hkM, hkdvd, d1, hd1, rfl⟩ := hP_mem x hxP
    obtain ⟨d2, hd2, heq⟩ := Finset.mem_image.mp hxE
    have hkm : k ≠ m := fun h => hm_not (h ▸ hkM)
    have hc1 : Nat.Coprime d1 m := (hcop.coprime_dvd_left (hD_dvd d1 hd1).1).coprime_dvd_right hm_dvd
    have hc2 : Nat.Coprime d2 k := (hcop.coprime_dvd_left (hD_dvd d2 hd2).1).coprime_dvd_right hkdvd
    have hk_m : k ∣ m := hc2.symm.dvd_of_dvd_mul_left ⟨d1, by linarith⟩
    have hm_k : m ∣ k := hc1.symm.dvd_of_dvd_mul_left ⟨d2, by linarith⟩
    exact hkm (Nat.dvd_antisymm hk_m hm_k)
  refine ⟨P ∪ D.image (m * ·), ?_, covered_mul_step hm2 hdisj hcovP hcovD hsb hstep⟩
  intro x hx
  rcases Finset.mem_union.mp hx with hxP | hxE
  · obtain ⟨k, hkM, hkdvd, d, hd, rfl⟩ := hP_mem x hxP
    exact ⟨k, List.mem_cons_of_mem _ hkM, hkdvd, d, hd, rfl⟩
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hxE
    exact ⟨m, List.mem_cons_self .., hm_dvd, d, hd, rfl⟩

private lemma excess_subset_of_primes {q1 q2 q3 e : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h3361 : 3361 ≤ q1) (h12 : q1 + 2 ≤ q2) (h23 : q2 + 2 ≤ q3) (hq3_le : q3 ≤ 778858)
    (he_ge31 : 31 ≤ e) (he_lt : e < 2 * (baseM * q1 * q2)) :
    ∃ t ⊆ (baseM * q1 * q2 * q3).properDivisors, ∑ d ∈ t, d = e := by
  set n := baseM * q1 * q2 * q3
  set d2 := baseM * q1 * q2
  have hd2_pos : 0 < d2 := Nat.mul_pos (Nat.mul_pos (by norm_num [baseM] : 0 < baseM) hq1.pos) hq2.pos
  have md2 : d2 ∈ n.properDivisors := by
    rw [show n = d2 * q3 by dsimp [n, d2]]
    exact mem_prop_mul hd2_pos (by omega)
  obtain ⟨D, hD_spec, hcovD⟩ := base_covered
  let SB : ℕ := 113490614
  have hSB_ge : 31 ≤ SB := by norm_num [SB]
  have hcop : Nat.Coprime baseM (q1 * q2 * q3) :=
    ((coprime_baseM hq1 (by omega)).mul_right (coprime_baseM hq2 (by omega))).mul_right
      (coprime_baseM hq3 (by omega))
  have h31_q3 : 31 * q3 + 31 ≤ SB := by dsimp [SB]; omega
  have hq3_mul : q3 < q1 * q2 := by
    have hmul : 3361 * 3363 ≤ q1 * q2 := Nat.mul_le_mul h3361 (by omega)
    omega
  have h2_q12 : 2 ≤ q1 * q2 := by
    have : 3361 * 3363 ≤ q1 * q2 := Nat.mul_le_mul h3361 (by omega)
    omega
  have h2_q13 : 2 ≤ q1 * q3 := by
    have : 3361 * 3365 ≤ q1 * q3 := Nat.mul_le_mul h3361 (by omega)
    omega
  have h_q12_q13 : q1 * q2 < q1 * q3 := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have h_q3_q13 : q3 < q1 * q3 := lt_mul_of_one_lt_left (by omega) (by omega)
  have h_q2_q13 : q2 < q1 * q3 := lt_trans (by omega) h_q3_q13
  have h_q1_q13 : q1 < q1 * q3 := lt_mul_of_one_lt_right (by omega) (by omega)
  have h_1_q13 : 1 < q1 * q3 := by omega
  have hP0 : ∀ x ∈ D, ∃ k ∈ ([1] : List ℕ), k ∣ q1 * q2 * q3 ∧ ∃ d ∈ D, x = k * d :=
    fun x hx => ⟨1, List.mem_cons_self .., one_dvd _, x, hx, by ring⟩
  have hstep1 : 31 * q1 + 31 ≤ SB + 1 := by omega
  obtain ⟨P1, hP1, hcov1⟩ := covered_scale_step hD_spec hcop hP0 hcovD hcovD hSB_ge q1
    (by omega) ⟨q2 * q3, by ring⟩ (by simp; omega) hstep1
  have hstep2 : 31 * q2 + 31 ≤ SB + q1 * SB + 1 :=
    Nat.le_trans (by omega : 31 * q2 + 31 ≤ SB) (Nat.le_trans (Nat.le_add_right SB _) (Nat.le_add_right _ 1))
  obtain ⟨P2, hP2, hcov2⟩ := covered_scale_step hD_spec hcop hP1 hcov1 hcovD hSB_ge q2
    (by omega) ⟨q1 * q3, by ring⟩ (by simp; omega) hstep2
  have hstep3 : 31 * q3 + 31 ≤ SB + q1 * SB + q2 * SB + 1 :=
    Nat.le_trans h31_q3 (Nat.le_trans (Nat.le_add_right SB (q1 * SB))
      (Nat.le_trans (Nat.le_add_right _ (q2 * SB)) (Nat.le_add_right _ 1)))
  obtain ⟨P3, hP3, hcov3⟩ := covered_scale_step hD_spec hcop hP2 hcov2 hcovD hSB_ge q3
    (by omega) ⟨q1 * q2, by ring⟩ (by simp; omega) hstep3
  have hstep4 : 31 * (q1 * q2) + 31 ≤ (SB + q1 * SB + q2 * SB + q3 * SB) + 1 := by
    have hq1_q3 : q1 ≤ q3 := by omega
    have h31_q2 : 31 ≤ 31 * q2 := Nat.le_mul_of_pos_right 31 hq2.pos
    have h1 : 31 * (q1 * q2) + 31 ≤ (31 * q3 + 31) * q2 := by
      calc 31 * (q1 * q2) + 31 ≤ 31 * (q3 * q2) + 31 * q2 :=
            Nat.add_le_add (Nat.mul_le_mul_left 31 (Nat.mul_le_mul_right q2 hq1_q3)) h31_q2
        _ = (31 * q3 + 31) * q2 := by ring
    have h2 : (31 * q3 + 31) * q2 ≤ SB * q2 := Nat.mul_le_mul_right q2 h31_q3
    have h3 : SB * q2 = q2 * SB := Nat.mul_comm _ _
    calc 31 * (q1 * q2) + 31 ≤ q2 * SB := by omega
      _ ≤ (SB + q1 * SB) + q2 * SB := Nat.le_add_left _ _
      _ ≤ ((SB + q1 * SB) + q2 * SB) + q3 * SB := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ 1
  have hm4_not : q1 * q2 ∉ [q3, q2, q1, 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    have hq2_q12 : q2 < q1 * q2 := lt_mul_of_one_lt_left (by omega) (by omega)
    have hq1_q12 : q1 < q1 * q2 := lt_mul_of_one_lt_right (by omega) (by omega)
    exact ⟨hq3_mul.ne', hq2_q12.ne', hq1_q12.ne', by omega⟩
  obtain ⟨P4, hP4, hcov4⟩ := covered_scale_step hD_spec hcop hP3 hcov3 hcovD hSB_ge (q1 * q2)
    h2_q12 ⟨q3, by ring⟩ hm4_not hstep4
  have hstep5 : 31 * (q1 * q3) + 31 ≤ (SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB) + 1 := by
    have hq1_q3 : q1 ≤ q3 := by omega
    have h31_q3' : 31 ≤ 31 * q3 := Nat.le_mul_of_pos_right 31 hq3.pos
    have h1 : 31 * (q1 * q3) + 31 ≤ (31 * q3 + 31) * q3 := by
      calc 31 * (q1 * q3) + 31 ≤ 31 * (q3 * q3) + 31 * q3 :=
            Nat.add_le_add (Nat.mul_le_mul_left 31 (Nat.mul_le_mul_right q3 hq1_q3)) h31_q3'
        _ = (31 * q3 + 31) * q3 := by ring
    have h2 : (31 * q3 + 31) * q3 ≤ SB * q3 := Nat.mul_le_mul_right q3 h31_q3
    have h3 : SB * q3 = q3 * SB := Nat.mul_comm _ _
    calc 31 * (q1 * q3) + 31 ≤ q3 * SB := by omega
      _ ≤ (SB + q1 * SB + q2 * SB) + q3 * SB := Nat.le_add_left _ _
      _ ≤ ((SB + q1 * SB + q2 * SB) + q3 * SB) + q1 * q2 * SB := Nat.le_add_right _ _
      _ ≤ _ := Nat.le_add_right _ 1
  have hm5_not : q1 * q3 ∉ [q1 * q2, q3, q2, q1, 1] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
    exact ⟨h_q12_q13.ne', h_q3_q13.ne', h_q2_q13.ne', h_q1_q13.ne', h_1_q13.ne'⟩
  obtain ⟨P5, hP5, hcov5⟩ := covered_scale_step hD_spec hcop hP4 hcov4 hcovD hSB_ge (q1 * q3)
    h2_q13 ⟨q2, by ring⟩ hm5_not hstep5
  have hd2_not : d2 ∉ P5 := by
    intro hm
    obtain ⟨k, _, hkdvd, d, hd, heq⟩ := hP5 d2 hm
    have hkc := hcop.coprime_dvd_right hkdvd
    have hbd : baseM ∣ d := hkc.dvd_of_dvd_mul_left ⟨q1 * q2, by dsimp [d2] at heq; linarith⟩
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos (hD_spec d hd).1 (by decide)
    have hle : baseM ≤ d := Nat.le_of_dvd hd_pos hbd
    exact absurd hle (not_le_of_gt (hD_spec d hd).2)
  have hd2_le_sum : d2 ≤ (q1 * q2) * SB + (q1 * q3) * SB := by
    have h2SB : baseM ≤ 2 * SB := by norm_num [baseM, SB]
    have hle1 : d2 ≤ 2 * (q1 * q2) * SB := by
      calc d2 = baseM * (q1 * q2) := by dsimp [d2]; ring
        _ ≤ (2 * SB) * (q1 * q2) := Nat.mul_le_mul_right _ h2SB
        _ = 2 * (q1 * q2) * SB := by ring
    have hle2 : 2 * (q1 * q2) * SB ≤ (q1 * q2) * SB + (q1 * q3) * SB := by
      have hle : (q1 * q2) * SB ≤ (q1 * q3) * SB := Nat.mul_le_mul_right SB h_q12_q13.le
      calc 2 * (q1 * q2) * SB = (q1 * q2) * SB + (q1 * q2) * SB := by ring
        _ ≤ (q1 * q2) * SB + (q1 * q3) * SB := Nat.add_le_add_left hle _
    exact hle1.trans hle2
  have hd2_step : 31 + d2 ≤ (SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB + (q1 * q3) * SB) + 1 := by
    linarith
  have hcov_final := subsetSumIntervalInsert hd2_not hcov5 hd2_step
  have hhi_ok : e ≤ SB + q1 * SB + q2 * SB + q3 * SB + (q1 * q2) * SB + (q1 * q3) * SB + d2 := by
    have he2 : e < d2 + d2 := by omega
    linarith
  obtain ⟨t, ht_sub, ht_sum⟩ := hcov_final e he_ge31 hhi_ok
  refine ⟨t, ?_, ht_sum⟩
  intro x hx
  have hx' := ht_sub hx
  rcases Finset.mem_insert.mp hx' with rfl | hxP5
  · exact md2
  · obtain ⟨k, _, hkdvd, d, hd, rfl⟩ := hP5 x hxP5
    have hd_dvd := (hD_spec d hd).1
    have hd_lt := (hD_spec d hd).2
    have hqprod_pos : 0 < q1 * q2 * q3 := Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos
    have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkdvd hqprod_pos
    have hk_le : k ≤ q1 * q2 * q3 := Nat.le_of_dvd hqprod_pos hkdvd
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · calc k * d ∣ (q1 * q2 * q3) * baseM := mul_dvd_mul hkdvd hd_dvd
        _ = n := by dsimp [n]; ring
    · calc k * d < k * baseM := Nat.mul_lt_mul_of_pos_left hd_lt hk_pos
        _ ≤ (q1 * q2 * q3) * baseM := Nat.mul_le_mul_right baseM hk_le
        _ = n := by dsimp [n]; ring

private lemma solve_H3 :
    let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>
      ∀ xs ys : List (ℕ × ℕ),
        List.Forall₂ (fun s x =>
          x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
        (ys.foldr (fun x rest cutoff =>
          cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
          (fun _ : ℕ => True) next) ∧ ys.length = remaining →
        ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
        let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
        n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False
    closes [(3, 1, true), (5, 1, true), (13, 1, true), (19, 1, true),
      (23, 1, true), (31, 1, true), (43, 1, true)] 3361 3 (10 ^ 21) := by
  dsimp only
  intro xs ys ⟨hxs, hys, hlen⟩ ⟨_, _⟩ hn hweird hdef
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p13', e13⟩, xs3, h13, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p19', e19⟩, xs4, h19, hxs4, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs4 with ⟨⟨p23', e23⟩, xs5, h23, hxs5, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs5 with ⟨⟨p31', e31⟩, xs6, h31, hxs6, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs6 with ⟨⟨p43', e43⟩, xs7, h43, hxs7, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs7 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h13 with ⟨_, rfl, _, he13_eq⟩
  rcases h19 with ⟨_, rfl, _, he19_eq⟩
  rcases h23 with ⟨_, rfl, _, he23_eq⟩
  rcases h31 with ⟨_, rfl, _, he31_eq⟩
  rcases h43 with ⟨_, rfl, _, he43_eq⟩
  dsimp only at he3_eq he5_eq he13_eq he19_eq he23_eq he31_eq he43_eq
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he13 : e13 = 1 := (he13_eq rfl).symm
  have he19 : e19 = 1 := (he19_eq rfl).symm
  have he23 : e23 = 1 := (he23_eq rfl).symm
  have he31 : e31 = 1 := (he31_eq rfl).symm
  have he43 : e43 = 1 := (he43_eq rfl).symm
  subst he3 he5 he13 he19 he23 he31 he43
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | _⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hys
  rcases hys with ⟨h3361, _, hq1, ho1, hf1, h12, _, hq2, ho2, hf2, h23, _, hq3, _, hf3, _⟩
  have hn_eq : ((List.map (fun x => x.1 ^ x.2)
      ([(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1)] ++
        [(q1, f1), (q2, f2), (q3, f3)])).prod) =
      baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, baseM]
    ring
  rw [hn_eq] at hn hdef hweird
  have gq1 : q1 ≤ q1 ^ f1 := pow_ge_self (by omega) hf1
  have gq2 : q2 ≤ q2 ^ f2 := pow_ge_self (by omega) hf2
  have gq3 : q3 ≤ q3 ^ f3 := pow_ge_self (by omega) hf3
  have hf1_eq : f1 = 1 := by
    by_contra hnot
    have hf1_2 : 2 ≤ f1 := by omega
    have hq1_2 : q1 ^ 2 ≤ q1 ^ f1 := Nat.pow_le_pow_right (by omega) hf1_2
    have hmul : baseM * 3361 ^ 2 * 3363 * 3365 ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc baseM * 3361 ^ 2 * 3363 * 3365
          ≤ baseM * q1 ^ 2 * q2 * q3 := by gcongr <;> omega
        _ ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ baseM * 3361 ^ 2 * 3363 * 3365 := by decide
    omega
  have hf2_eq : f2 = 1 := by
    by_contra hnot
    have hf2_2 : 2 ≤ f2 := by omega
    have hq2_2 : q2 ^ 2 ≤ q2 ^ f2 := Nat.pow_le_pow_right (by omega) hf2_2
    have hmul : baseM * 3361 * 3363 ^ 2 * 3365 ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc baseM * 3361 * 3363 ^ 2 * 3365
          ≤ baseM * q1 * q2 ^ 2 * q3 := by gcongr <;> omega
        _ ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ baseM * 3361 * 3363 ^ 2 * 3365 := by decide
    omega
  have hf3_eq : f3 = 1 := by
    by_contra hnot
    have hf3_2 : 2 ≤ f3 := by omega
    have hq3_2 : q3 ^ 2 ≤ q3 ^ f3 := Nat.pow_le_pow_right (by omega) hf3_2
    have hmul : baseM * 3361 * 3363 * 3365 ^ 2 ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      calc baseM * 3361 * 3363 * 3365 ^ 2
          ≤ baseM * q1 * q2 * q3 ^ 2 := by gcongr <;> omega
        _ ≤ baseM * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by gcongr
    have hbig : 10 ^ 21 ≤ baseM * 3361 * 3363 * 3365 ^ 2 := by decide
    omega
  subst hf1_eq hf2_eq hf3_eq
  simp only [pow_one] at hn hdef hweird
  set n := baseM * q1 * q2 * q3
  have hq3_le : q3 ≤ 778858 := by
    by_contra hnot
    have h778859 : 778859 ≤ q3 := by omega
    have hmul : baseM * 3361 * 3363 * 778859 ≤ n := by
      dsimp [n]; gcongr; omega
    have hbig : 10 ^ 21 ≤ baseM * 3361 * 3363 * 778859 := by decide
    omega
  have hsn : ∑ d ∈ n.divisors, d = sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) := by
    let ln : List (ℕ × ℕ) :=
      [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q1, 1), (q2, 1), (q3, 1)]
    have hprod : (ln.map fun (p, e) => p ^ e).prod = n := by
      simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, n, baseM]
      ring
    have hpr : ∀ x ∈ ln, x.1.Prime := by
      simp only [ln, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | exact hq3 | norm_num
    have hpw : ln.Pairwise (fun x y => x.1 < y.1) := by simp [ln]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ln hpr hpw
    rw [hprod] at heq
    rw [heq]
    simp only [ln, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    simp only [hs1, sigBaseM]
    ring
  set d2 := baseM * q1 * q2
  have hd2_pos : 0 < d2 := Nat.mul_pos (Nat.mul_pos (by decide : 0 < baseM) hq1.pos) hq2.pos
  have md2 : d2 ∈ n.properDivisors := by
    rw [show n = d2 * q3 by dsimp [n, d2]]
    exact mem_prop_mul hd2_pos (by omega)
  have hsig_d2 := def_sig hd2_pos (hdef _ md2)
  have hsd2 : ∑ d ∈ d2.divisors, d = sigBaseM * (q1 + 1) * (q2 + 1) := by
    let ld2 : List (ℕ × ℕ) :=
      [(3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (31, 1), (43, 1), (q1, 1), (q2, 1)]
    have hprod : (ld2.map fun (p, e) => p ^ e).prod = d2 := by
      simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, d2, baseM]
      ring
    have hpr : ∀ x ∈ ld2, x.1.Prime := by
      simp only [ld2, List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
        first | exact hq1 | exact hq2 | norm_num
    have hpw : ld2.Pairwise (fun x y => x.1 < y.1) := by simp [ld2]; omega
    have heq := sum_divisors_eq_prod_sigmaPE ld2 hpr hpw
    rw [hprod] at heq
    rw [heq]
    simp only [ld2, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    have hs1 : ∀ p, sigmaPE p 1 = p + 1 := fun p => by simp [sigmaPE]; ring
    simp only [hs1, sigBaseM]
    ring
  rw [hsd2] at hsig_d2
  have habund : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hweird.1
  set e := (∑ d ∈ n.divisors, d) - 2 * n
  have he_lt : e < 2 * d2 := by
    have h1 : sigBaseM * (q1 + 1) * (q2 + 1) * (q3 + 1) < (2 * d2) * (q3 + 1) :=
      Nat.mul_lt_mul_of_pos_right hsig_d2 (by omega)
    have h2 : (2 * d2) * (q3 + 1) = 2 * n + 2 * d2 := by dsimp [n, d2]; ring
    omega
  have hsig30 : sigBaseM = 30 * C0 := by decide
  have hbase30 : 2 * baseM = 30 * D0 := by decide
  have h2n : 2 * n = 30 * (D0 * q1 * q2 * q3) := by
    calc 2 * n = (2 * baseM) * (q1 * q2 * q3) := by dsimp [n]; ring
      _ = 30 * (D0 * q1 * q2 * q3) := by rw [hbase30]; ring
  have hsn30 : ∑ d ∈ n.divisors, d = 30 * (C0 * (q1 + 1) * (q2 + 1) * (q3 + 1)) := by
    rw [hsn, hsig30]; ring
  have he_form : e = 30 * (C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3) := by
    dsimp [e]
    rw [hsn30, h2n, ← Nat.mul_sub_left_distrib]
  have he_ge31 : 31 ≤ e := by
    have hdiff_pos : 1 ≤ C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3 := by
      by_contra h0
      have hle : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) ≤ D0 * q1 * q2 * q3 := by omega
      have hmul : ∑ d ∈ n.divisors, d ≤ 2 * n := by
        rw [hsn30, h2n]
        exact Nat.mul_le_mul_left 30 hle
      omega
    by_cases h1 : C0 * (q1 + 1) * (q2 + 1) * (q3 + 1) - D0 * q1 * q2 * q3 = 1
    · exact False.elim (no_excess_30 hq1 hq2 ho1 ho2 h3361 h12 h23 h1)
    · rw [he_form]
      omega
  obtain ⟨t, ht_prop, ht_sum⟩ :=
    excess_subset_of_primes hq1 hq2 hq3 h3361 h12 h23 hq3_le he_ge31 he_lt
  exact hweird.2 (pseudoperfect_of_excess_subset hweird.1 ht_prop ht_sum)

end Erdos470Step

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1.H3 :=
  Erdos470Step.solve_H3
