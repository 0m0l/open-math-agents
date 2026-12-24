import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H4_R1_H4_R1_H2_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R2.H4.R1.H4.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1.R1.H2.R2.H4.R1.H4.R1.H2.R1.H4.R1
-- Credit: @sturdy4days
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1153,1,false),(1429,1,false)] 1431 2 (10^21)

/-!
The broad computational bound appears in Wenjie Fang, arXiv:2207.12906.
The bound permits just one extra prime factor, counted with
multiplicity. Absorb that factor into the base A if it is small.
For n = Arpq with r = 1 or p, write the excess as x + (p+q)y.
Take x from divisor sums of A and y from divisor sums of Ar,
so multiplication by p and q gives two disjoint further sets of
proper divisors. The excess is a multiple of six but
not a multiple of four, so it cannot lie in either small gap.
-/
namespace OddWeirdThreeLayers
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L6-L7 (via LTS Wiki)
private def isSubsetSum (S : Finset ℕ) (x : ℕ) : Prop :=
  ∃ s ⊆ S, ∑ i ∈ s, i = x

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L9-L12 (via LTS Wiki)
private lemma isSubsetSum_mono {S T : Finset ℕ} (h : S ⊆ T) {x : ℕ} (hx : isSubsetSum S x) :
    isSubsetSum T x := by
  rcases hx with ⟨s, hs, hsum⟩
  exact ⟨s, hs.trans h, hsum⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L14-L15 (via LTS Wiki)
private lemma isSubsetSum_zero (S : Finset ℕ) : isSubsetSum S 0 :=
  ⟨∅, Finset.empty_subset _, by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L17-L22 (via LTS Wiki)
private lemma isSubsetSum_add_disj {A B : Finset ℕ} (hdisj : Disjoint A B) {x y : ℕ}
    (hx : isSubsetSum A x) (hy : isSubsetSum B y) : isSubsetSum (A ∪ B) (x + y) := by
  rcases hx with ⟨sa, hsa, hxa⟩
  rcases hy with ⟨sb, hsb, hyb⟩
  refine ⟨sa ∪ sb, Finset.union_subset_union hsa hsb, ?_⟩
  rw [Finset.sum_union (Disjoint.mono hsa hsb hdisj), hxa, hyb]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L24-L28 (via LTS Wiki)
private lemma isSubsetSum_image_mul {S : Finset ℕ} {m : ℕ} (hm : 0 < m) {x : ℕ}
    (hx : isSubsetSum S x) : isSubsetSum (S.image (m * ·)) (m * x) := by
  rcases hx with ⟨s, hs, hsum⟩
  refine ⟨s.image (m * ·), Finset.image_subset_image hs, ?_⟩
  rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hm h), ← Finset.mul_sum, hsum]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L32-L36 (via LTS Wiki)
private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L38-L64 (via LTS Wiki)
private lemma subsetMask_sound (l : List ℕ) (hnd : l.Nodup) (x : ℕ)
    (h : (subsetMask l).testBit x = true) : isSubsetSum l.toFinset x := by
  induction l generalizing x with
  | nil =>
    simp only [subsetMask] at h
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_succ] at h
    subst hx0
    exact isSubsetSum_zero _
  | cons d ds ih =>
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h1 | h2
    · exact isSubsetSum_mono (by intro a ha; simp [List.toFinset_cons, ha]) (ih hnd.2 x h1)
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [ge_iff_le, decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases ih hnd.2 (x - d) h2.2 with ⟨s, hs, hsum⟩
      have hdnot : d ∉ s := fun hmem => hnd.1 (List.mem_toFinset.mp (hs hmem))
      refine ⟨insert d s, ?_, ?_⟩
      · intro a ha
        simp only [List.toFinset_cons, Finset.mem_insert] at ha ⊢
        rcases ha with rfl | ha
        · exact Or.inl rfl
        · exact Or.inr (hs ha)
      · rw [Finset.sum_insert hdnot, hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L82-L84 (via LTS Wiki)
private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L86-L99 (via LTS Wiki)
private lemma allPow2_sound (f : ℕ → Bool) (d lo : ℕ) (h : allPow2 f d lo = true) :
    ∀ x, lo ≤ x → x < lo + 2 ^ d → f x = true := by
  induction d generalizing lo with
  | zero =>
    intro x h1 h2
    have hxeq : x = lo := by omega
    rw [hxeq]; exact h
  | succ k ih =>
    intro x h1 h2
    simp only [allPow2, Bool.and_eq_true] at h
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
    by_cases hlt : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hlt
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by omega)

-- Adapted to start at 1158.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L405-L417 (via LTS Wiki)
private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 1158 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 1158) (hU : 1158 ≤ U) :
    ∀ x, 1158 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 1158 ≤ x - d := by omega
    have hxd2 : x - d ≤ U := by omega
    rcases hcov (x - d) hxd1 hxd2 with ⟨s, hs, hsum⟩
    have hdnot' : d ∉ s := fun hm => hdnot (hs hm)
    refine ⟨insert d s, Finset.insert_subset_insert d hs, ?_⟩
    rw [Finset.sum_insert hdnot', hsum]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H4.R1.H4.lean#L96-L107 (via LTS Wiki)
lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f7142fd8c9cd06565e35595c0c1803b7b9c96a9d/reductions/oeis-a377879.R1.lean#L73-L76 (via LTS Wiki)
lemma sum_divisors_prime_sq {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ 2).divisors, d = 1 + p + p ^ 2 := by
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  simp [Finset.sum_range_succ]

/-- Check new divisors in ascending order, updating the upper endpoint. -/
private def grows (A : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | last, U, d :: ds =>
    decide (last < d ∧ d ∣ A ∧ d ≤ U - 1158) && grows A d (U + d) ds

private lemma grow_interval {A : ℕ} (ds : List ℕ) {last U : ℕ} {S : Finset ℕ}
    (hs : ∀ d ∈ S, d ≤ last ∧ d ∣ A) (hA : 0 < A) (hU : 1158 ≤ U)
    (hcov : ∀ x, 1158 ≤ x → x ≤ U → isSubsetSum S x)
    (hg : grows A last U ds = true) :
    ∀ x, 1158 ≤ x → x ≤ U + ds.sum → isSubsetSum A.divisors x := by
  induction ds generalizing last U S with
  | nil =>
    simp only [List.sum_nil, add_zero]
    intro x hl hu
    exact isSubsetSum_mono (fun z hz => Nat.mem_divisors.mpr ⟨(hs z hz).2, hA.ne'⟩) (hcov x hl hu)
  | cons d ds ih =>
    simp only [grows, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨hd, hdv, hw⟩,hds⟩ := hg
    have hnew : ∀ z ∈ insert d S, z ≤ d ∧ z ∣ A := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | h
      · exact ⟨le_rfl, hdv⟩
      · exact ⟨(hs z h).1.trans hd.le, (hs z h).2⟩
    have h₁ := isSubsetSum_add_one (fun h => hd.not_ge (hs d h).1) hcov hw hU
    rw [List.sum_cons, ← add_assoc]
    exact ih hnew (by omega) h₁ hds

private def seed : List ℕ := [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155,1153,1429,3459,4287]

set_option maxHeartbeats 3000000 in
private lemma mask : allPow2 (subsetMask seed).testBit 13 1158 = true := by decide +kernel

private lemma seed_cover (n : ℕ) (h : 1158 ≤ n) (h' : n ≤ 9349) :
    isSubsetSum seed.toFinset n :=
  subsetMask_sound seed (by decide +kernel) n
    (allPow2_sound _ _ _ mask n h (by norm_num; omega))

private lemma tiny_cover (n : ℕ) (h : 0 < n) (h' : n < 1158) (hd : 6 ∣ n) (h4 : ¬ 4 ∣ n) :
    isSubsetSum seed.toFinset n := by
  have hm : allPow2 (subsetMask seed).testBit 10 3 = true := by decide +kernel
  have hm' : allPow2 (subsetMask seed).testBit 10 123 = true := by decide +kernel
  apply subsetMask_sound seed (by decide +kernel)
  by_cases hn : n ≤ 1026
  · exact allPow2_sound _ _ _ hm n (by omega) (by norm_num; omega)
  · exact allPow2_sound _ _ _ hm' n (by omega) (by norm_num; omega)

private structure Base (A S U : ℕ) : Prop where
  pos : 0 < A
  posS : 0 < S
  big : 10000000 ≤ U
  wide : 2 * S ≤ 5 * U
  deficient : 1001 * S ≤ 2000 * A
  da : 6 ∣ 2 * A
  ds : 12 ∣ S
  odd : Odd A
  factors : A ∣ 1903020735^2
  seed_dvd : ∀ d ∈ seed, d ≤ 4287 ∧ d ∣ A
  cover : ∀ n, 1158 ≤ n → n ≤ U → isSubsetSum A.divisors n
  sigma : (∑ d ∈ A.divisors, d) = S

private def rest0 : List ℕ :=
  [5765, 7145, 8071, 10003, 12683, 15719, 17295, 21435, 24213, 30009, 38049, 40355, 47157,
   50015, 63415, 78595, 88781, 110033, 121065, 150045, 190245, 235785, 266343, 330099, 443905,
   550165, 1331715, 1647637, 1650495, 4942911, 8238185, 11533459, 18124007, 24714555,
   34600377, 54372021, 57667295, 90620035, 126868049, 173001885, 271860105, 380604147,
   634340245]

set_option maxRecDepth 2000 in
private lemma data0 : Base 1903020735 3802106880 1899082862 := by
  have seed_dvd : ∀ d ∈ seed, d ≤ 4287 ∧ d ∣ 1903020735 := by decide +kernel
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    Nat.odd_iff.mpr (by decide), by decide, seed_dvd, ?_, ?_⟩
  · intro x hl hu
    have hsum : 9349 + rest0.sum = 1899082862 := by decide +kernel
    apply grow_interval (last := 4287) rest0 _ (by decide) (by decide) seed_cover _ x hl (hsum.symm ▸ hu)
    · exact fun d hd => seed_dvd d (List.mem_toFinset.mp hd)
    · decide +kernel
  · rw [show 1903020735 = 3^1 * 5^1 * 7^1 * 11^1 * 1153^1 * 1429^1 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1 * 1153^1) (1429^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1) (1153^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1) (11^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1) (7^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1) (5^1)),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1153),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1429)]
    decide

private def rest1 : List ℕ :=
  [5765, 7145, 8071, 10003, 12683, 15719, 17295, 21435, 24213, 30009, 38049, 40355, 47157,
   50015, 63415, 78595, 88781, 110033, 121065, 150045, 190245, 235785, 266343, 330099, 443905,
   550165, 1329409, 1331715, 1647637, 1650495, 3988227, 4942911, 6647045, 8238185, 9305863,
   11533459, 14623499, 18124007, 19941135, 24714555, 27917589, 34600377, 43870497, 46529315,
   54372021, 57667295, 73117495, 90620035, 102364493, 126868049, 139587945, 173001885,
   219352485, 271860105, 307093479, 380604147, 511822465, 634340245, 1535467395, 1899725461,
   1903020735, 5699176383, 9498627305, 13298078227, 20896980071, 28495881915, 39894234681,
   62690940213, 66490391135, 104484900355, 146278860497, 199471173405, 313454701065,
   438836581491, 731394302485]

set_option maxRecDepth 2000 in
private lemma data1 : Base 2194182907455 4383832527360 2189649616622 := by
  have seed_dvd : ∀ d ∈ seed, d ≤ 4287 ∧ d ∣ 2194182907455 := by decide +kernel
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    Nat.odd_iff.mpr (by decide), by decide, seed_dvd, ?_, ?_⟩
  · intro x hl hu
    have hsum : 9349 + rest1.sum = 2189649616622 := by decide +kernel
    apply grow_interval (last := 4287) rest1 _ (by decide) (by decide) seed_cover _ x hl (hsum.symm ▸ hu)
    · exact fun d hd => seed_dvd d (List.mem_toFinset.mp hd)
    · decide +kernel
  · rw [show 2194182907455 = 3^1 * 5^1 * 7^1 * 11^1 * 1153^2 * 1429^1 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1 * 1153^2) (1429^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1) (1153^2)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1) (11^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1) (7^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1) (5^1)),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1153),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1429)]
    decide

private def rest2 : List ℕ :=
  [5765, 7145, 8071, 10003, 12683, 15719, 17295, 21435, 24213, 30009, 38049, 40355, 47157,
   50015, 63415, 78595, 88781, 110033, 121065, 150045, 190245, 235785, 266343, 330099, 443905,
   550165, 1331715, 1647637, 1650495, 2042041, 4942911, 6126123, 8238185, 10210205, 11533459,
   14294287, 18124007, 22462451, 24714555, 30630615, 34600377, 42882861, 54372021, 57667295,
   67387353, 71471435, 90620035, 112312255, 126868049, 157237157, 173001885, 214414305,
   271860105, 336936765, 380604147, 471711471, 634340245, 786185785, 1903020735, 2354473273,
   2358557355, 7063419819, 11772366365, 16481312911, 25899206003, 35317099095, 49443938733,
   77697618009, 82406564555, 129496030015, 181294442021, 247219693665, 388488090045,
   543883326063, 906472210105]

set_option maxRecDepth 2000 in
private lemma data2 : Base 2719416630315 5433213390336 2713796756738 := by
  have seed_dvd : ∀ d ∈ seed, d ≤ 4287 ∧ d ∣ 2719416630315 := by decide +kernel
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    Nat.odd_iff.mpr (by decide), by decide, seed_dvd, ?_, ?_⟩
  · intro x hl hu
    have hsum : 9349 + rest2.sum = 2713796756738 := by decide +kernel
    apply grow_interval (last := 4287) rest2 _ (by decide) (by decide) seed_cover _ x hl (hsum.symm ▸ hu)
    · exact fun d hd => seed_dvd d (List.mem_toFinset.mp hd)
    · decide +kernel
  · rw [show 2719416630315 = 3^1 * 5^1 * 7^1 * 11^1 * 1153^1 * 1429^2 by decide,
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1 * 1153^1) (1429^2)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1) (1153^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1) (11^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1) (7^1)),
      Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1) (5^1)),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1153),
      Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1429)]
    decide

/-- One step of division with the two ends adjusted to avoid small gaps. -/
private lemma split_sum {D m U V : ℕ} (hm : 0 < m) (hm' : m ≤ 6000)
    (hu : 10000000 ≤ U) (hv : U ≤ V) (hD : 1158 ≤ D) (ht : D ≤ U + V * m) :
    ∃ x y, 1158 ≤ x ∧ x ≤ U ∧ (y = 0 ∨ 1158 ≤ y ∧ y ≤ V) ∧ D = x + y * m := by
  by_cases h : D ≤ U
  · exact ⟨D, 0, hD, h, Or.inl rfl, by simp⟩
  by_cases ht' : 1158 + V * m ≤ D
  · exact ⟨D - V * m, V, by omega, by omega, Or.inr ⟨by omega, le_rfl⟩, by omega⟩
  have hy : 1158 ≤ (D - 1158) / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hu' : (D - 1158) / m ≤ V := by
    by_contra! hl
    have := (Nat.le_div_iff_mul_le hm).mp (show V + 1 ≤ (D - 1158) / m from hl)
    rw [add_mul, one_mul] at this
    omega
  have hl := Nat.div_mul_le_self (D - 1158) m
  have hr := Nat.lt_div_mul_add (a := D - 1158) hm
  exact ⟨D - (D - 1158) / m * m, (D - 1158) / m, by omega, by omega,
    Or.inr ⟨hy, hu'⟩, by omega⟩

/-- This is the only prime power that can occur in the tail. -/
private def Extra (p r R : ℕ) : Prop := r = 1 ∧ R = 1 ∨ r = p ∧ R = p + 1

private lemma estimates {p q r R : ℕ} (hp : 1431 ≤ p) (hq : 1431 ≤ q)
    (h : Extra p r R) (hP : r*p*q < 1000 * (1 + R * (p+q))) :
    p+q ≤ 6000 ∧ 600 * (1 + R * (p+q)) ≤ r*p*q := by
  have hr : 0 < r := by rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  have hR : 1000 * R ≤ 1001 * r := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have hf : 1000 * (1 + R * (p+q)) ≤ r * (1002 * (p+q+1)) := by
    nlinarith only [Nat.mul_le_mul_right (p+q) hR, hr, Nat.zero_le (r * (p+q))]
  have hab : p * q < 1002 * (p + q + 1) := by
    rw [mul_assoc] at hP
    exact Nat.lt_of_mul_lt_mul_left (hP.trans_le hf)
  constructor
  · nlinarith only [hp, hq, hab]
  · have hlow : 660 * (p+q+1) ≤ p*q := by
      nlinarith only [hp, hq, Nat.mul_le_mul_right q hp, Nat.mul_le_mul_left p hq]
    nlinarith only [hf, Nat.mul_le_mul_left r hlow, Nat.zero_le (r * (p+q+1))]

private lemma layer_disjoint {A B p : ℕ} (h : ¬ p ∣ A) :
    Disjoint A.divisors (B.divisors.image (p * ·)) := by
  rw [Finset.disjoint_left]
  intro d hd hd'
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd'
  exact h ((Nat.dvd_mul_right p k).trans (Nat.mem_divisors.mp hd).1)

private lemma layer_subset {A p q : ℕ} (ha : 0 < A) (hp : 0 < p) (hq : 1 < q) :
    A.divisors.image (p * ·) ⊆ (A * p * q).properDivisors := by
  intro d hd
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd
  have hdv : p * k ∣ A * p := by
    rw [mul_comm A p]
    exact Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hk).1
  exact Nat.mem_properDivisors.mpr ⟨hdv.trans (Nat.dvd_mul_right _ q),
    lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hdv)
      (by simpa using Nat.mul_lt_mul_of_pos_left hq (show 0 < A * p by positivity))⟩

private lemma lift_sum {A S U p r R y : ℕ} (g : Base A S U) (hp : p.Prime)
    (hpa : ¬ p ∣ A) (ht : p ≤ 6000) (ex : Extra p r R)
    (hy : y = 0 ∨ 1158 ≤ y ∧ y ≤ U * R) :
    isSubsetSum (A * r).divisors y := by
  rcases hy with rfl | ⟨h1,h2⟩
  · exact isSubsetSum_zero _
  rcases ex with ⟨rfl,rfl⟩ | ⟨er,eR⟩
  · rw [mul_one] at h2 ⊢
    exact g.cover _ h1 h2
  subst r R
  have ha := g.pos
  obtain ⟨x, z, hx, hx', hz, rfl⟩ :=
    split_sum hp.pos ht g.big le_rfl h1 (by simpa [mul_add, add_comm] using h2)
  have hzw : isSubsetSum A.divisors z := by
    rcases hz with rfl | ⟨h,h'⟩
    · exact isSubsetSum_zero _
    · exact g.cover _ h h'
  rw [mul_comm z]
  apply isSubsetSum_mono _ (isSubsetSum_add_disj (layer_disjoint hpa)
    (g.cover _ hx hx') (isSubsetSum_image_mul hp.pos hzw))
  refine Finset.union_subset ?_ ?_
  · intro d hd
    exact Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp hd).1.trans (Nat.dvd_mul_right _ p), Nat.mul_ne_zero ha.ne' hp.ne_zero⟩
  · intro d hd
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hd
    rw [mul_comm A p]
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp hk).1, Nat.mul_ne_zero hp.ne_zero ha.ne'⟩

private lemma layers {A p q r x y : ℕ} (ha : 0 < A) (hr : 0 < r)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (hpa : ¬ p ∣ A) (hqa : ¬ q ∣ A) (hqr : ¬ q ∣ r)
    (hx : isSubsetSum A.divisors x) (hy : isSubsetSum (A*r).divisors y) :
    isSubsetSum (A * r * p * q).properDivisors (x + y * (p + q)) := by
  have hb := Nat.mul_pos ha hr
  have hdis : Disjoint ((A*r).divisors.image (p * ·)) ((A*r).divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨j,hj, h⟩ := Finset.mem_image.mp hd
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hd'
    have hpd : q ∣ p * j := ⟨k, h⟩
    rcases hq.dvd_mul.mp hpd with h' | h'
    · exact ((hq.coprime_iff_not_dvd).mp ((Nat.coprime_primes hq hp).mpr hne.symm) h').elim
    · exact (hq.dvd_mul.mp (h'.trans (Nat.mem_divisors.mp hj).1)).elim hqa hqr
  have hy' := isSubsetSum_add_disj hdis (isSubsetSum_image_mul hp.pos hy)
    (isSubsetSum_image_mul hq.pos hy)
  rw [mul_comm y, add_mul]
  apply isSubsetSum_mono _ (isSubsetSum_add_disj
    (Finset.disjoint_union_right.mpr ⟨layer_disjoint hpa, layer_disjoint hqa⟩) hx hy')
  refine Finset.union_subset ?_ (Finset.union_subset (layer_subset hb hp.pos hq.one_lt) ?_)
  · have h := layer_subset ha (zero_lt_one' ℕ)
      (show 1 < r * (p * q) from
        lt_of_lt_of_le (by nlinarith [hp.one_lt, hq.one_lt] : 1 < p*q) (Nat.le_mul_of_pos_left _ hr))
    simpa [mul_assoc] using h
  · rw [mul_right_comm]
    exact layer_subset hb hq.pos hp.one_lt

private lemma fresh {A S U p : ℕ} (g : Base A S U) (hp : p.Prime) (lp : 1431 ≤ p) :
    ¬ p ∣ A := by
  intro h
  have hd := hp.dvd_of_dvd_pow (h.trans g.factors)
  rw [show 1903020735 = 1155 * 1153 * 1429 by decide, hp.dvd_mul, hp.dvd_mul] at hd
  rcases hd with (h|h)|h
  · have := Nat.le_of_dvd (by decide : 0 < 1155) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 1153) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 1429) h
    omega

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  rw [hp.divisors, Finset.sum_insert (by simpa using hp.one_lt.ne), Finset.sum_singleton, add_comm]

private lemma total {A S U p q r R : ℕ} (g : Base A S U) (hp : p.Prime) (hq : q.Prime)
    (hpa : ¬ p ∣ A) (hqa : ¬ q ∣ A) (hne : p ≠ q) (h : Extra p r R) :
    (∑ d ∈ (A*r*p*q).divisors, d) = S * (r*p*q + (1 + R * (p+q))) := by
  have hac := (hp.coprime_iff_not_dvd.mpr hpa).symm
  have hbc := (hq.coprime_iff_not_dvd.mpr hqa).symm
  have hpc := (Nat.coprime_primes hp hq).mpr hne
  rcases h with ⟨rfl,rfl⟩ | ⟨er,eR⟩
  · rw [mul_one, (hbc.mul_left hpc).sum_divisors_mul, hac.sum_divisors_mul,
      g.sigma, sigma_prime hp, sigma_prime hq]
    ring
  · subst r R
    rw [mul_assoc A p p, ← sq, (hbc.mul_left (hpc.pow_left 2)).sum_divisors_mul,
      (hac.pow_right 2).sum_divisors_mul, g.sigma, sum_divisors_prime_sq hp, sigma_prime hq]
    ring

private lemma excess_le {A S U p q r R D : ℕ} (g : Base A S U)
    (lp : 1431 ≤ p) (lq : 1431 ≤ q) (h : Extra p r R)
    (hd : 0 < D) (he : D + 2 * (A*r*p*q) = S * (r*p*q + (1 + R * (p+q)))) :
    p + q ≤ 6000 ∧ D ≤ U + U * R * (p+q) := by
  have hj : 1000 * D + S * (r*p*q) ≤ 1000 * S * (1 + R * (p+q)) := by
    nlinarith only [he, Nat.mul_le_mul_right (r*p*q) g.deficient]
  have hu : r*p*q < 1000 * (1 + R * (p+q)) :=
    Nat.lt_of_mul_lt_mul_left (show S * (r*p*q) < S * (1000 * (1 + R * (p+q))) by
      nlinarith only [hd,hj])
  have ⟨hb,hf⟩ := estimates lp lq h hu
  refine ⟨hb, ?_⟩
  nlinarith only [hj, Nat.mul_le_mul_left S hf, Nat.mul_le_mul_right (1 + R * (p+q)) g.wide]

private lemma finish {A S U p q r R : ℕ} (g : Base A S U) (hp : p.Prime) (hq : q.Prime)
    (lp : 1431 ≤ p) (lq : 1431 ≤ q) (hne : p ≠ q) (ex : Extra p r R)
    (hw : (A*r*p*q).Weird) : False := by
  have hpa := fresh g hp lp
  have hqa := fresh g hq lq
  have hqr : ¬ q ∣ r := by
    rcases ex with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact hq.not_dvd_one
    · exact hq.coprime_iff_not_dvd.mp ((Nat.coprime_primes hq hp).mpr hne.symm)
  have hr : 0 < r := by rcases ex with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  have hR : 0 < R := by rcases ex with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> omega
  have hsig := total g hp hq hpa hqa hne ex
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  rw [hsig] at ha
  let D := S * (r*p*q + (1 + R * (p+q))) - 2 * (A*r*p*q)
  have hd : 0 < D := Nat.sub_pos_of_lt ha
  have he : D + 2 * (A*r*p*q) = S * (r*p*q + (1 + R * (p+q))) := Nat.sub_add_cancel ha.le
  obtain ⟨hb,ht⟩ := excess_le g lp lq ex hd he
  have hx : ∃ x y, isSubsetSum A.divisors x ∧ isSubsetSum (A*r).divisors y ∧
      D = x + y * (p+q) := by
    by_cases h : 1158 ≤ D
    · obtain ⟨x,y,hx,hx',hy,hxy⟩ := split_sum (by omega) hb g.big (Nat.le_mul_of_pos_right _ hR) h ht
      exact ⟨x,y,g.cover x hx hx',lift_sum g hp hpa (by omega) ex hy,hxy⟩
    · have hs : 12 ∣ S * (r*p*q + (1 + R * (p+q))) := dvd_mul_of_dvd_left g.ds _
      have hdv : 6 ∣ D := by
        unfold D
        apply Nat.dvd_sub ((by decide : 6 ∣ 12).trans hs)
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left g.da _) _) _
      have hpo := hp.odd_of_ne_two (by omega)
      have hro : Odd r := by
        rcases ex with ⟨h1,_⟩ | ⟨h2,_⟩
        · rw [h1]
          exact ⟨0,rfl⟩
        · rw [h2]
          exact hpo
      obtain ⟨z,hz⟩ := ((g.odd.mul hro).mul hpo).mul (hq.odd_of_ne_two (by omega))
      have h4 : ¬ 4 ∣ D := by
        clear * - hz he hs
        omega
      have sub : seed.toFinset ⊆ A.divisors := fun d h' =>
        Nat.mem_divisors.mpr ⟨(g.seed_dvd d (List.mem_toFinset.mp h')).2, g.pos.ne'⟩
      exact ⟨D,0,isSubsetSum_mono sub (tiny_cover D hd (lt_of_not_ge h) hdv h4),
        isSubsetSum_zero _, by simp⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := hx
  obtain ⟨s,hs,hsum⟩ := layers g.pos hr hp hq hne hpa hqa hqr hx hy
  apply hw.2 (pseudoperfect_of_excess_subset hw.1 hs _)
  rw [hsig, hsum, ← hxy]

end OddWeirdThreeLayers

open OddWeirdThreeLayers

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H4_R1_H4_R1_H2_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H2_R2_H4_R1_H4_R1_H2_R1_H4_R1.H1]
  intro xs ys ⟨hx, hy, hlen⟩ _
  have ex : ∃ a b, 1 ≤ a ∧ 1 ≤ b ∧
      xs = [(3,1), (5,1), (7,1), (11,1), (1153,a), (1429,b)] := by
    simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hx
    obtain ⟨a, _, ha, ⟨b, _, hb, ⟨c, _, hc, ⟨d, _, hd, ⟨e, _, he, ⟨f, _, hf, rfl, rfl⟩,
      rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
    refine ⟨e.2, f.2, he.2.2.1, hf.2.2.1, ?_⟩
    rw [show a = (3,1) from Prod.ext ha.2.1.symm (ha.2.2.2 trivial).symm,
        show b = (5,1) from Prod.ext hb.2.1.symm (hb.2.2.2 trivial).symm,
        show c = (7,1) from Prod.ext hc.2.1.symm (hc.2.2.2 trivial).symm,
        show d = (11,1) from Prod.ext hd.2.1.symm (hd.2.2.2 trivial).symm,
        show e = (1153,e.2) from Prod.ext he.2.1.symm rfl,
        show f = (1429,f.2) from Prod.ext hf.2.1.symm rfl]
  obtain ⟨a,b,ha,hb,rfl⟩ := ex
  rcases ys with _ | ⟨⟨p, i⟩, _ | ⟨⟨q, j⟩, _ | ⟨z, ys⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hy
  obtain ⟨lo, _, hp, _, hi, hq', _, hq, _, hj, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, pow_one]
  intro hsize hw _
  have eq : 3 * (5 * (7 * (11 * (1153^a * (1429^b * (p^i * q^j)))))) =
      1155 * (1153^a * (1429^b * (p^i * q^j))) := by ring
  rw [eq] at hsize hw
  have lq : 1431 ≤ q := by omega
  have hne : p ≠ q := by omega
  have hs : a + (b + (i+j)) ≤ 5 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 1153) (show 6 ≤ a + (b + (i+j)) from h)
    rw [pow_add, pow_add, pow_add] at hpow
    have hl := hpow.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by decide : 1153 ≤ 1429) b)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 1153 ≤ p) i)
        (Nat.pow_le_pow_left (by omega : 1153 ≤ q) j))))
    exact (by decide : ¬ 1155 * 1153^6 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) hsize)
  have cases : (a = 1 ∧ b = 1 ∧ i = 1 ∧ j = 1) ∨
      (a = 2 ∧ b = 1 ∧ i = 1 ∧ j = 1) ∨ (a = 1 ∧ b = 2 ∧ i = 1 ∧ j = 1) ∨
      (a = 1 ∧ b = 1 ∧ i = 2 ∧ j = 1) ∨ (a = 1 ∧ b = 1 ∧ i = 1 ∧ j = 2) := by
    clear * - ha hb hi hj hs
    omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · apply finish data0 hp hq lo lq hne (r := 1) (R := 1) (Or.inl ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish data1 hp hq lo lq hne (r := 1) (R := 1) (Or.inl ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish data2 hp hq lo lq hne (r := 1) (R := 1) (Or.inl ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish data0 hp hq lo lq hne (r := p) (R := p+1) (Or.inr ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish data0 hq hp lq lo hne.symm (r := q) (R := q+1) (Or.inr ⟨rfl,rfl⟩)
    convert hw using 1
    ring
