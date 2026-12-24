import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R2.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @sturdy4days
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   closes [(3,1,true),(5,2,true),(7,1,true),(19,4,true),(367,1,true)] 29223 2 (10^21)

/-!
The broad computational bound appears in Wenjie Fang, arXiv:2207.12906.
For this branch we use the base A = 25109598675. Its proper divisors
attain a long interval of subset sums. The same subset scaled by p and
by q gives a step p+q, so these three layers together attain every
possible excess from 18 upwards. To exclude smaller values, write
δ = 2A − σ(A). The identity (δp−σ(A))(δq−σ(A)) + δD = 2Aσ(A)
allows one remainder test per possible p, independent of D.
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

-- Adapted to start at 18.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/42402adb13ebe60f3053d4b612255ca156769c5e/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H2.R1.H1.lean#L405-L417 (via LTS Wiki)
private lemma isSubsetSum_add_one {S : Finset ℕ} {d U : ℕ} (hdnot : d ∉ S)
    (hcov : ∀ x, 18 ≤ x → x ≤ U → isSubsetSum S x)
    (hdle : d ≤ U - 18) (hU : 18 ≤ U) :
    ∀ x, 18 ≤ x → x ≤ U + d → isSubsetSum (insert d S) x := by
  intro x hx1 hx2
  by_cases hxU : x ≤ U
  · exact isSubsetSum_mono (Finset.subset_insert d S) (hcov x hx1 hxU)
  · have hxd1 : 18 ≤ x - d := by omega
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

private def excludes (k : ℕ) : Bool :=
  let r := 2521880956800495897600 % (1728934 * (2*k+1) - 50217468416)
  decide (18 * 1728934 ≤ r ∨ r % 1728934 ≠ 0)

set_option maxHeartbeats 4000000 in
private lemma no_small : allPow2 excludes 14 14611 = true := by decide +kernel

private lemma min_excess {p q D : ℕ} (hp : 29223 ≤ p) (hq : p < q) (po : Odd p)
    (eq : D + 2 * (25109598675 * p * q) = 50217468416 * (p + 1) * (q + 1)) :
    18 ≤ D := by
  by_contra! h
  have hp' : p < 60000 := by
    by_contra! hbig
    nlinarith only [eq, hbig, hq, Nat.mul_le_mul_right q hbig, Nat.zero_le D]
  let a := 1728934 * p - 50217468416
  let b := 1728934 * q - 50217468416
  have ha : a + 50217468416 = 1728934 * p := Nat.sub_add_cancel (by clear * - hp; omega)
  have hb : b + 50217468416 = 1728934 * q := Nat.sub_add_cancel (by clear * - hp hq; omega)
  have hprod : (a + 50217468416) * (b + 50217468416) = 1728934 * p * (1728934 * q) := by rw [ha,hb]
  have he : 1728934 * D + a * b = 2521880956800495897600 := by
    nlinarith only [eq, ha, hb, hprod]
  have he' : 1728934 * D < a := by clear * - h hp ha; omega
  obtain ⟨k, hk⟩ := po
  have htest := allPow2_sound _ _ _ no_small k (by clear * - hp hk; omega)
    (by clear * - hp' hk; norm_num; omega)
  have hr : 2521880956800495897600 % a = 1728934 * D := by
    rw [← he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he']
  simp only [excludes, decide_eq_true_eq, ← hk] at htest
  change 18 * 1728934 ≤ 2521880956800495897600 % a ∨ 2521880956800495897600 % a % 1728934 ≠ 0 at htest
  rw [hr, Nat.mul_mod_right] at htest
  rcases htest with ht | ht
  · rw [mul_comm 18] at ht
    exact (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 1728934)).not_ge ht
  · exact ht rfl

/-- Check new divisors in ascending order, updating the upper endpoint. -/
private def grows (A : ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, _, [] => true
  | last, U, d :: ds =>
    decide (last < d ∧ d ∣ A ∧ d ≤ U - 18) && grows A d (U + d) ds

private lemma grow_interval {A : ℕ} (ds : List ℕ) {last U : ℕ} {S : Finset ℕ}
    (hs : ∀ d ∈ S, d ≤ last ∧ d ∣ A) (hA : 0 < A) (hU : 18 ≤ U)
    (hcov : ∀ x, 18 ≤ x → x ≤ U → isSubsetSum S x)
    (hg : grows A last U ds = true) :
    ∀ x, 18 ≤ x → x ≤ U + ds.sum → isSubsetSum A.divisors x := by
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

private def seed : List ℕ := [1, 3, 5, 7, 15, 19, 21, 25, 35]

private def rest : List ℕ :=
  [57, 75, 95, 105, 133, 175, 285, 361, 367, 399, 475, 525, 665, 1083, 1101, 1425, 1805, 1835,
   1995, 2527, 2569, 3325, 5415, 5505, 6859, 6973, 7581, 7707, 9025, 9175, 9975, 12635, 12845,
   20577, 20919, 27075, 27525, 34295, 34865, 37905, 38535, 48013, 48811, 63175, 64225, 102885,
   104595, 130321, 132487, 144039, 146433, 171475, 174325, 189525, 192675, 240065, 244055,
   390963, 397461, 514425, 522975, 651605, 662435, 720195, 732165, 912247, 927409, 1200325,
   1220275, 1954815, 1987305, 2517253, 2736741, 2782227, 3258025, 3312175, 3600975, 3660825,
   4561235, 4637045, 7551759, 9774075, 9936525, 12586265, 13683705, 13911135, 17620771,
   22806175, 23185225, 37758795, 47827807, 52862313, 62931325, 68418525, 69555675, 88103855,
   143483421, 188793975, 239139035, 264311565, 334794649, 440519275, 717417105, 1004383947,
   1195695175, 1321557825, 1673973245, 3587085525, 5021919735, 8369866225]

set_option maxRecDepth 2000 in
private lemma base_cover (x : ℕ) (hl : 18 ≤ x) (hu : x ≤ 25107869691) :
    isSubsetSum (25109598675 : ℕ).divisors x := by
  have hcov : ∀ x, 18 ≤ x → x ≤ 81 → isSubsetSum seed.toFinset x := by
    have hmask : allPow2 (subsetMask seed).testBit 6 18 = true := by decide +kernel
    exact fun n h1 h2 => subsetMask_sound seed (by decide) n
      (allPow2_sound _ _ _ hmask n h1 (by norm_num; omega))
  have hsum : 81 + rest.sum = 25107869691 := by decide +kernel
  apply grow_interval (last := 35) rest _ (by decide) (by decide) hcov _ x hl (hsum.symm ▸ hu)
  · intro d hd
    have h : ∀ d ∈ seed, d ≤ 35 ∧ d ∣ 25109598675 := by decide
    exact h d (List.mem_toFinset.mp hd)
  · decide +kernel

/-- Split the excess into an unscaled sum and two copies of the same sum. -/
private lemma split_excess {D m : ℕ} (hm : 0 < m) (hu : m ≤ 3000000)
    (hD : 18 ≤ D) (ht : D ≤ 25107869691 + 25107869691 * m) :
    ∃ x y, isSubsetSum (25109598675 : ℕ).divisors x ∧
      isSubsetSum (25109598675 : ℕ).divisors y ∧ D = x + y * m := by
  by_cases h : D ≤ 25107869691
  · exact ⟨D, 0, base_cover D hD h, isSubsetSum_zero _, by simp⟩
  by_cases ht' : 18 + 25107869691 * m ≤ D
  · exact ⟨D - 25107869691 * m, 25107869691, base_cover _ (by omega) (by omega),
      base_cover _ (by decide) le_rfl, by omega⟩
  have hy : 18 ≤ (D - 18) / m := (Nat.le_div_iff_mul_le hm).mpr (by omega)
  have hu' : (D - 18) / m ≤ 25107869691 := by
    by_contra! hl
    have := (Nat.le_div_iff_mul_le hm).mp hl
    omega
  have hl := Nat.div_mul_le_self (D - 18) m
  have hr := Nat.lt_div_mul_add (a := D - 18) hm
  exact ⟨D - (D - 18) / m * m, (D - 18) / m, base_cover _ (by omega) (by omega),
    base_cover _ hy hu', by omega⟩

private lemma layer_disjoint {A p : ℕ} (h : ¬ p ∣ A) :
    Disjoint A.divisors (A.divisors.image (p * ·)) := by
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

private lemma layers {A p q x y : ℕ} (ha : 0 < A) (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) (hpa : ¬ p ∣ A) (hqa : ¬ q ∣ A)
    (hx : isSubsetSum A.divisors x) (hy : isSubsetSum A.divisors y) :
    isSubsetSum (A * p * q).properDivisors (x + y * (p + q)) := by
  have hdis : Disjoint (A.divisors.image (p * ·)) (A.divisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hd
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hd'
    have hpd : p ∣ q * k := ⟨j, hj.symm⟩
    rcases hp.dvd_mul.mp hpd with h | h
    · exact ((hp.coprime_iff_not_dvd).mp ((Nat.coprime_primes hp hq).mpr hne) h).elim
    · exact hpa (h.trans (Nat.mem_divisors.mp hk).1)
  have hy' := isSubsetSum_add_disj hdis (isSubsetSum_image_mul hp.pos hy)
    (isSubsetSum_image_mul hq.pos hy)
  rw [mul_comm y, add_mul]
  apply isSubsetSum_mono _ (isSubsetSum_add_disj
    (Finset.disjoint_union_right.mpr ⟨layer_disjoint hpa, layer_disjoint hqa⟩) hx hy')
  refine Finset.union_subset ?_ (Finset.union_subset (layer_subset ha hp.pos hq.one_lt) ?_)
  · have h := layer_subset ha (zero_lt_one' ℕ) (show 1 < p * q by nlinarith [hp.one_lt, hq.one_lt])
    simpa [mul_assoc] using h
  · rw [mul_right_comm]
    exact layer_subset ha hq.pos hp.one_lt

private lemma large_prime {p : ℕ} (hp : p.Prime) (h : 29223 ≤ p) : ¬ p ∣ 25109598675 := by
  intro hd
  have hf : 25109598675 = 3^1 * 5^2 * 7^1 * 19^4 * 367^1 := by decide
  rw [hf] at hd
  simp only [hp.dvd_mul] at hd
  rcases hd with (((hd | hd) | hd) | hd) | hd
  · have := Nat.le_of_dvd (by decide : 0 < 3) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 19) (hp.dvd_of_dvd_pow hd)
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 367) (hp.dvd_of_dvd_pow hd)
    omega

private lemma sigma_base : (∑ d ∈ (25109598675 : ℕ).divisors, d) = 50217468416 := by
  rw [show 25109598675 = 3^1 * 5^2 * 7^1 * 19^4 * 367^1 by decide,
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^2 * 7^1 * 19^4) (367^1)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^2 * 7^1) (19^4)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^2) (7^1)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1) (5^2)),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 19),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 367)]
  decide

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  rw [hp.divisors, Finset.sum_insert (by simpa using hp.one_lt.ne), Finset.sum_singleton, add_comm]

private lemma finish {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (po : Odd p) (lo : 29223 ≤ p) (lt : p < q)
    (hbound : 25109598675 * p * q < 10^21)
    (hw : (25109598675 * p * q).Weird) : False := by
  have hpa := large_prime hp lo
  have hqa := large_prime hq (lo.trans lt.le)
  have hac := (hp.coprime_iff_not_dvd.mpr hpa).symm
  have hbc := (hq.coprime_iff_not_dvd.mpr hqa).symm
  have hpc := (Nat.coprime_primes hp hq).mpr lt.ne
  have hsig : (∑ d ∈ (25109598675 * p * q).divisors, d) = 50217468416 * (p+1) * (q+1) := by
    rw [(hbc.mul_left hpc).sum_divisors_mul, hac.sum_divisors_mul,
      sigma_base, sigma_prime hp, sigma_prime hq]
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  rw [hsig] at ha
  let D := 50217468416 * (p+1) * (q+1) - 2 * (25109598675 * p * q)
  have heq : D + 2 * (25109598675 * p * q) = 50217468416 * (p+1) * (q+1) :=
    Nat.sub_add_cancel ha.le
  have hlow := min_excess lo lt po heq
  have high : D ≤ 25107869691 + 25107869691 * (p + q) := by
    nlinarith only [heq, lo, lt, Nat.mul_le_mul_right q lo]
  have hsize : p + q ≤ 3000000 := by
    nlinarith only [hbound, lt, Nat.mul_le_mul_right q lo]
  obtain ⟨x, y, hx, hy, hxy⟩ := split_excess (by have := hp.pos; omega) hsize hlow high
  obtain ⟨s, hs, hsum⟩ := layers (by decide) hp hq lt.ne hpa hqa hx hy
  apply hw.2 (pseudoperfect_of_excess_subset hw.1 hs _)
  rw [hsig, hsum, ← hxy]

end OddWeirdThreeLayers

open OddWeirdThreeLayers

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1]
  intro xs ys ⟨hx, hy, hlen⟩ _
  have ex : xs = [(3,1), (5,2), (7,1), (19,4), (367,1)] := by
    simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hx
    obtain ⟨a, _, ha, ⟨b, _, hb, ⟨c, _, hc, ⟨d, _, hd, ⟨e, _, he, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
    rw [show a = (3,1) from Prod.ext ha.2.1.symm (ha.2.2.2 trivial).symm,
        show b = (5,2) from Prod.ext hb.2.1.symm (hb.2.2.2 trivial).symm,
        show c = (7,1) from Prod.ext hc.2.1.symm (hc.2.2.2 trivial).symm,
        show d = (19,4) from Prod.ext hd.2.1.symm (hd.2.2.2 trivial).symm,
        show e = (367,1) from Prod.ext he.2.1.symm (he.2.2.2 trivial).symm]
  subst xs
  rcases ys with _ | ⟨⟨p, i⟩, _ | ⟨⟨q, j⟩, _ | ⟨a, ys⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hy
  obtain ⟨lo, _, hp, po, hi, hq', _, hq, _, hj, _⟩ := hy
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  intro hsize hw _
  have eq : 3^1 * (5^2 * (7^1 * (19^4 * (367^1 * (p^i * q^j))))) =
      25109598675 * p^i * q^j := by ring
  rw [eq] at hsize hw
  have lq : 29223 ≤ q := by omega
  have eqi : i = 1 := by
    by_contra h
    have hi' := (Nat.pow_le_pow_left lo 2).trans (Nat.pow_le_pow_right hp.pos (by omega : 2 ≤ i))
    have hj' := (Nat.pow_le_pow_left lq 1).trans (Nat.pow_le_pow_right hq.pos hj)
    exact (by decide : ¬ 25109598675 * 29223^2 * 29223^1 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi') hj') hsize)
  have eqj : j = 1 := by
    by_contra h
    have hi' := (Nat.pow_le_pow_left lo 1).trans (Nat.pow_le_pow_right hp.pos hi)
    have hj' := (Nat.pow_le_pow_left lq 2).trans (Nat.pow_le_pow_right hq.pos (by omega : 2 ≤ j))
    exact (by decide : ¬ 25109598675 * 29223^1 * 29223^2 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ hi') hj') hsize)
  rw [eqi, eqj, pow_one, pow_one] at hsize hw
  exact finish hp hq po lo (by omega) hsize hw
