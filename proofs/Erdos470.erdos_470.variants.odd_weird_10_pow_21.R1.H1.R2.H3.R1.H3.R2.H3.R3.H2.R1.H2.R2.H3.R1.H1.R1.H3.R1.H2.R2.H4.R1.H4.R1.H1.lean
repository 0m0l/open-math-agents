import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2_H4_R1_H4_R1

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H2.R2.H4.R1.H4.R1.H1: hypothesis H1 of reduction Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H2.R2.H4.R1.H4.R1
-- Credit: @sturdy4days
-- H1 := let closes := fun (slots : List (ℕ × ℕ × Bool)) (next remaining bound : ℕ) =>     ∀ xs ys : List (ℕ × ℕ),       List.Forall₂ (fun s x =>         x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧       (ys.foldr (fun x rest cutoff =>         cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))         (fun _ : ℕ => True) next) ∧ ys.length = remaining →       ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →       let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod       n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False   (closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1289,1,false)] 1291 2 (10^21) ∧     closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1291,1,false)] 1293 2 (10^21) ∧     closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false),(1319,1,false)] 1321 2 (10^21) ∧     closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false)] 1321 3 (10^21)) →   closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true),(1213,1,false)] 1285 3 (10^21)

/-!
The broad computational bound appears in Wenjie Fang, arXiv:2207.12906.
We establish the conclusion uniformly for all possible values of the next
prime y. The size bound permits at most one extra prime factor, and abundance
forces y ≤ 2100. Translating six intervals of subset sums by y covers
the gaps. For an extra copy of 1213, we first use the divisors of
1155 · 1213 · y, then add the two layers with a factor of 1213².

For n = Arpq with r = 1 or p, write the excess as x + (p+q)z.
The unscaled divisors for x and the two scaled copies for z are disjoint.
The excess is 6 modulo 12, which excludes the gaps below 1158.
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

private def seed : List ℕ :=
  [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1213,1155,3639]

private def attainable (n : ℕ) : Prop :=
  3 ≤ n ∧ n ≤ 1146 ∨ 1158 ≤ n ∧ n ≤ 2359 ∨ 2371 ≤ n ∧ n ≤ 3514 ∨
  3642 ≤ n ∧ n ≤ 4785 ∨ 4797 ≤ n ∧ n ≤ 5998 ∨ 6010 ≤ n ∧ n ≤ 7153

private instance (n : ℕ) : Decidable (attainable n) := by unfold attainable; infer_instance

set_option maxHeartbeats 3000000 in
private lemma small (n : ℕ) (h : attainable n) : isSubsetSum seed.toFinset n := by
  have hm : allPow2 (fun i => decide (attainable i → (subsetMask seed).testBit i = true))
      13 0 = true := by decide +kernel
  apply subsetMask_sound seed (by decide +kernel)
  have hl : n < 0 + 2^13 := by unfold attainable at h; norm_num; omega
  exact (of_decide_eq_true (allPow2_sound _ _ _ hm n (Nat.zero_le _) hl)) h

private lemma start {y : ℕ} (yl : 1289 ≤ y) (yu : y ≤ 2100)
    (n : ℕ) (h : 1158 ≤ n) (hu : n ≤ max 7200 (1158+3*y)) :
    isSubsetSum (seed.toFinset ∪ {y}) n := by
  by_cases ha : attainable n
  · exact isSubsetSum_mono Finset.subset_union_left (small n ha)
  have hg : y ≤ n ∧ attainable (n-y) := by
    unfold attainable at ha ⊢
    omega
  have hdis : Disjoint seed.toFinset ({y} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right]
    intro hm
    have hs : ∀ d ∈ seed, d ≤ 1213 ∨ 3639 ≤ d := by decide
    have := hs y (List.mem_toFinset.mp hm)
    omega
  have hyp : isSubsetSum ({y} : Finset ℕ) y := ⟨{y}, Finset.Subset.refl _, by simp⟩
  simpa only [Nat.sub_add_cancel hg.1] using isSubsetSum_add_disj hdis (small _ hg.2) hyp

private def gap : ℕ → List ℕ → Bool
  | _, [] => true
  | G, d :: ds => decide (d ≤ G) && gap (G+d) ds

private lemma extend {S : Finset ℕ} {U r G : ℕ} {ds : List ℕ}
    (hcov : ∀ x, 1158 ≤ x → x ≤ U → isSubsetSum S x)
    (hr : 0 < r) (hnd : ds.Nodup) (hg : gap G ds = true)
    (hdis : Disjoint S (ds.toFinset.image (r * ·))) (hw : 1158 + r * G ≤ U) :
    ∀ x, 1158 ≤ x → x ≤ U + r * ds.sum →
      isSubsetSum (S ∪ ds.toFinset.image (r * ·)) x := by
  induction ds generalizing S U G with
  | nil => simpa using hcov
  | cons d ds ih =>
    obtain ⟨hd,hds⟩ := List.nodup_cons.mp hnd
    simp only [gap, Bool.and_eq_true, decide_eq_true_eq] at hg
    simp only [List.toFinset_cons, Finset.image_insert, Finset.disjoint_insert_right] at hdis
    have h' : Disjoint (insert (r*d) S) (ds.toFinset.image (r * ·)) := by
      rw [Finset.disjoint_insert_left]
      refine ⟨?_,hdis.2⟩
      intro h
      obtain ⟨e, he, eq⟩ := Finset.mem_image.mp h
      exact hd ((Nat.eq_of_mul_eq_mul_left hr eq) ▸ List.mem_toFinset.mp he)
    have hnext := isSubsetSum_add_one hdis.1 hcov
      (by have := Nat.mul_le_mul_left r hg.1; omega) (by omega)
    have hres := ih hnext hds hg.2 h' (by rw [mul_add]; omega)
    simpa only [List.sum_cons, mul_add, add_assoc, List.toFinset_cons, Finset.image_insert,
      Finset.union_insert, Finset.insert_union] using hres

private def Interval (s : Finset ℕ) (U : ℕ) : Prop :=
  ∀ n, 1158 ≤ n → n ≤ U → isSubsetSum s n

private lemma initial {B T y : ℕ} (ds : List ℕ)
    (yl : 1289 ≤ y) (yu : y ≤ 2100) (hb : 0 < B)
    (hseed : ∀ d ∈ seed, d ≤ 3639 ∧ d ∣ B)
    (hds : ∀ d ∈ ds, (d = 6065 ∨ 6600 < d) ∧ d ∣ B) (hnd : ds.Nodup)
    (hg : gap 9700 ds = true) (ht : T ≤ 7200 + ds.sum) :
    Interval (insert (3*y) (B.divisors ∪ {y})) T := by
  have hn3 : 3*y ∉ seed.toFinset ∪ ({y} : Finset ℕ) := by
    intro h
    rcases Finset.mem_union.mp h with h|h
    · have := (hseed _ (List.mem_toFinset.mp h)).1
      omega
    · rw [Finset.mem_singleton] at h
      omega
  have hcov := isSubsetSum_add_one hn3 (start yl yu) (by omega) (by omega)
  have hdis : Disjoint (insert (3*y) (seed.toFinset ∪ {y})) (ds.toFinset.image (1 * ·)) := by
    rw [Finset.disjoint_left]
    intro d h h'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h'
    rw [one_mul] at h
    have hl := (hds e (List.mem_toFinset.mp he)).1
    rcases Finset.mem_insert.mp h with h|h
    · omega
    rcases Finset.mem_union.mp h with hs|hs
    · have := (hseed _ (List.mem_toFinset.mp hs)).1
      omega
    · rw [Finset.mem_singleton] at hs
      omega
  intro n hn hn'
  apply isSubsetSum_mono _ (extend hcov (by decide) hnd hg hdis
    (by omega) n hn (by omega))
  simp only [one_mul, Finset.image_id']
  apply Finset.union_subset
  · apply Finset.insert_subset_insert
    exact Finset.union_subset_union (fun d hd =>
      Nat.mem_divisors.mpr ⟨(hseed d (List.mem_toFinset.mp hd)).2,hb.ne'⟩) (Finset.Subset.refl _)
  · exact fun d hd => Finset.mem_insert_of_mem (Finset.mem_union_left _
      (Nat.mem_divisors.mpr ⟨(hds d (List.mem_toFinset.mp hd)).2,hb.ne'⟩))

private lemma lift_twice {B T G y : ℕ} (ds : List ℕ) (hy : y.Prime) (hb : 0 < B)
    (hb3 : 3 ∣ B) (hyb : ¬ y ∣ B) (hbase : Interval (insert (3*y) (B.divisors ∪ {y})) T)
    (hds : ∀ d ∈ ds, 3 < d ∧ d ∣ B) (hnd : ds.Nodup)
    (hg : gap G ds = true) (hsum : ds.sum + 4 = T)
    (hw : 1158 + y * G ≤ T) (ht : 4*y ≤ T) :
    Interval (B*y).divisors (T*y) ∧ Interval (B*y^2).divisors (T*y^2) := by
  have yp := hy.pos
  have hd : Disjoint (insert (3*y) (B.divisors ∪ {y})) (ds.toFinset.image (y * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd'
    have hlt := Nat.mul_lt_mul_of_pos_left (hds e (List.mem_toFinset.mp he)).1 yp
    rcases Finset.mem_insert.mp hd with h|hd
    · rw [mul_comm 3] at h
      omega
    rcases Finset.mem_union.mp hd with h|h
    · exact hyb ((Nat.dvd_mul_right y e).trans (Nat.mem_divisors.mp h).1)
    · rw [Finset.mem_singleton] at h
      omega
  have h₁ : Interval (B*y).divisors (T*y) := by
    intro n hn hn'
    have hn'' : n ≤ T + y * ds.sum := by
      nlinarith only [hn', ht, congrArg (fun z => y*z) hsum]
    apply isSubsetSum_mono _ (extend hbase yp hnd hg hd hw n hn hn'')
    intro d h
    refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
    rcases Finset.mem_union.mp h with h|h
    · rcases Finset.mem_insert.mp h with rfl|h
      · exact Nat.mul_dvd_mul hb3 (dvd_refl _)
      rcases Finset.mem_union.mp h with h|h
      · exact (Nat.mem_divisors.mp h).1.trans (Nat.dvd_mul_right B y)
      · rw [Finset.mem_singleton.mp h]
        exact Nat.dvd_mul_left _ _
    · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
      rw [mul_comm B]
      exact Nat.mul_dvd_mul_left _ (hds e (List.mem_toFinset.mp he)).2
  refine ⟨h₁, ?_⟩
  have hd' : Disjoint (B*y).divisors (ds.toFinset.image (y^2 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hd hd'
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hd'
    have hh := (Nat.dvd_mul_right (y^2) e).trans (Nat.mem_divisors.mp hd).1
    rw [sq] at hh
    exact hyb (Nat.dvd_of_mul_dvd_mul_right yp hh)
  have hw' : 1158 + y^2 * G ≤ T*y := by
    nlinarith only [Nat.mul_le_mul_left y hw, yp]
  intro n hn hn'
  have hn'' : n ≤ T*y + y^2 * ds.sum := by
    nlinarith only [hn', Nat.mul_le_mul_left y ht, congrArg (fun z => y^2*z) hsum]
  apply isSubsetSum_mono _ (extend h₁ (by positivity) hnd hg hd' hw' n hn hn'')
  intro d h
  refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
  rcases Finset.mem_union.mp h with h|h
  · rw [sq, ← mul_assoc]
    exact (Nat.mem_divisors.mp h).1.trans (Nat.dvd_mul_right _ y)
  · obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp h
    rw [mul_comm B]
    exact Nat.mul_dvd_mul_left _ (hds e (List.mem_toFinset.mp he)).2

private lemma new_prime {p : ℕ} (hp : p.Prime) (lp : 1289 ≤ p) :
    ¬ p ∣ 1401015^2 := by
  intro h
  have hd := hp.dvd_of_dvd_pow h
  rw [show 1401015 = 1155 * 1213 by decide, hp.dvd_mul] at hd
  rcases hd with h|h
  · have := Nat.le_of_dvd (by decide : 0 < 1155) h
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 1213) h
    omega

private def rest0 : List ℕ :=
  [6065, 8491, 13343, 18195, 25473, 40029, 42455, 66715, 93401, 127365, 200145, 280203, 467005]
private def scale0 : List ℕ :=
  [5, 7, 11, 15, 21, 33, 35, 55, 77, 105, 165, 231, 385, 1155, 1213, 3639, 6065, 8491, 13343,
   18195, 25473, 40029, 42455, 66715, 93401, 127365, 200145, 280203, 467005]

set_option maxRecDepth 3000 in
private lemma intervals0 {y : ℕ} (hy : y.Prime) (yl : 1289 ≤ y) (yu : y ≤ 2100) :
    Interval (1401015*y).divisors (1396041*y) ∧
    Interval (1401015*y^2).divisors (1396041*y^2) := by
  have hbase := initial (B := 1401015) (T := 1396041) rest0 yl yu (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)
  have hnot : ¬ y ∣ 1401015 := fun h => new_prime hy yl (h.trans (by decide))
  exact lift_twice (G := 126) scale0 hy (by decide) (by decide) hnot hbase
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by omega) (by omega)

private lemma sigma_B0 : (∑ d ∈ Nat.divisors 1401015, d) = 2797056 := by
  rw [show 1401015 = 3^1 * 5^1 * 7^1 * 11^1 * 1213^1 by decide,
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1) (1213^1)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1) (11^1)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1) (7^1)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1) (5^1)),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1213)]
  decide

private def allSmall : List ℕ :=
  [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385,1155]

private def properSmall : List ℕ :=
  [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385]

/-- With a repeated factor 1213, first cover using the smaller base 1155·1213·y.
Then use the new divisors containing 1213², in two groups according to divisibility by y. -/
private lemma intervals1 {y : ℕ} (hy : y.Prime) (yl : 1289 ≤ y) (yu : y ≤ 2100) :
    Interval (1699431195*y).divisors (1693400037*y) := by
  have yp := hy.pos
  have hn : ¬ 1471369 ∣ 1401015 * y := by
    intro hd
    rw [show 1471369 = 1213 * 1213 by decide,
      show 1401015 = 1213 * 1155 by decide, mul_assoc] at hd
    have hp : Nat.Prime 1213 := by norm_num
    have hd' := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 1213) hd
    rcases hp.dvd_mul.mp hd' with h|h
    · exact (by decide : ¬ 1213 ∣ 1155) h
    · rcases (Nat.dvd_prime hy).mp h with h|h <;> omega
  have hn' : ¬ y ∣ 1699431195 := fun h => new_prime hy yl (h.trans (by decide))
  let S := (1401015*y).divisors ∪ Nat.divisors 1699431195
  have hd : Disjoint (1401015*y).divisors (allSmall.toFinset.image (1471369 * ·)) := by
    rw [Finset.disjoint_left]
    intro d hm hm'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm'
    exact hn ((Nat.dvd_mul_right _ _).trans (Nat.mem_divisors.mp hm).1)
  have hx : Interval S (1396041*y + 1471369*2304) := by
    intro n hl hu
    rw [show 2304 = allSmall.sum by decide] at hu
    apply isSubsetSum_mono _ (extend (intervals0 hy yl yu).1
      (by decide : 0 < 1471369) (by decide : allSmall.Nodup)
      (by decide : gap 6 allSmall = true) hd (by omega) n hl hu)
    refine Finset.union_subset_union (Finset.Subset.refl _) ?_
    intro z hz
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hz
    exact Nat.mem_divisors.mpr ⟨(show ∀ k ∈ allSmall, 1471369*k ∣ 1699431195 by decide)
      k (List.mem_toFinset.mp hk), by decide⟩
  have hd' : Disjoint S (properSmall.toFinset.image (1471369*y * ·)) := by
    rw [Finset.disjoint_left]
    intro d hm hm'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm'
    rcases Finset.mem_union.mp hm with h|h
    · exact hn ((dvd_mul_of_dvd_left (Nat.dvd_mul_right _ _) _).trans (Nat.mem_divisors.mp h).1)
    · exact hn' ((dvd_mul_of_dvd_left (Nat.dvd_mul_left _ _) _).trans (Nat.mem_divisors.mp h).1)
  intro n hl hu
  have hu' : n ≤ 1396041*y + 1471369*2304 + 1471369*y * properSmall.sum := by
    rw [show properSmall.sum = 1149 by decide]
    omega
  apply isSubsetSum_mono _ (extend hx (by positivity : 0 < 1471369*y)
    (by decide : properSmall.Nodup) (by decide : gap 2 properSmall = true)
    hd' (by omega) n hl hu')
  intro d hm
  refine Nat.mem_divisors.mpr ⟨?_, by positivity⟩
  rcases Finset.mem_union.mp hm with h|h
  · rcases Finset.mem_union.mp h with h|h
    · exact (Nat.mem_divisors.mp h).1.trans (Nat.mul_dvd_mul (by decide) (dvd_refl _))
    · exact (Nat.mem_divisors.mp h).1.trans (Nat.dvd_mul_right _ _)
  · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp h
    rw [mul_right_comm]
    exact Nat.mul_dvd_mul ((show ∀ k ∈ properSmall, 1471369*k ∣ 1699431195 by decide)
      k (List.mem_toFinset.mp hk)) (dvd_refl _)

private lemma sigma_B1 : (∑ d ∈ Nat.divisors 1699431195, d) = 3392831232 := by
  rw [show 1699431195 = 3^1 * 5^1 * 7^1 * 11^1 * 1213^2 by decide,
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1 * 11^1) (1213^2)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1 * 7^1) (11^1)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1 * 5^1) (7^1)),
    Nat.Coprime.sum_divisors_mul (by decide : Nat.Coprime (3^1) (5^1)),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 3),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 5),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 7),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 11),
    Nat.sum_divisors_prime_pow (by norm_num : Nat.Prime 1213)]
  decide

private lemma sigma_prime {p : ℕ} (hp : p.Prime) : (∑ d ∈ p.divisors, d) = p + 1 := by
  rw [hp.divisors, Finset.sum_insert (by simpa using hp.one_lt.ne), Finset.sum_singleton, add_comm]

private structure Base (w A S U : ℕ) : Prop where
  pos : 0 < A
  big : 10000000 ≤ U
  wide : 2*S ≤ 5*U
  deficient : 1001*S ≤ 2000*A
  da : 6 ∣ 2*A
  ds : 12 ∣ S
  odd : Odd A
  factors : A ∣ (1401015*w)^2
  seed_dvd : ∀ d ∈ seed, d ∣ A
  cover : w ≤ 2100 → Interval A.divisors U
  sigma : (∑ d ∈ A.divisors, d) = S

private lemma data0 {y : ℕ} (hy : y.Prime) (yl : 1289 ≤ y) :
    Base y (1401015*y) (2797056*(y+1)) (1396041*y) := by
  have yp := hy.pos
  have ho := hy.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 1401015 y := (hy.coprime_iff_not_dvd.mpr
    (fun h => new_prime hy yl (h.trans (by decide : 1401015 ∣ 1401015^2)))).symm
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  · exact dvd_mul_of_dvd_left (by decide) _
  · exact Odd.mul (by decide) ho
  · rw [mul_pow]
    exact Nat.mul_dvd_mul (by decide) (dvd_pow_self _ (by decide))
  · have hs : ∀ d ∈ seed, d ∣ 1401015 := by decide +kernel
    exact fun d hd => dvd_mul_of_dvd_left (hs d hd) _
  · exact fun yu => (intervals0 hy yl yu).1
  · rw [hcop.sum_divisors_mul, sigma_B0, sigma_prime hy]

private lemma data1 {y : ℕ} (hy : y.Prime) (yl : 1289 ≤ y) :
    Base y (1699431195*y) (3392831232*(y+1)) (1693400037*y) := by
  have yp := hy.pos
  have ho := hy.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 1699431195 y := (hy.coprime_iff_not_dvd.mpr
    (fun h => new_prime hy yl (h.trans (by decide : 1699431195 ∣ 1401015^2)))).symm
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  · exact dvd_mul_of_dvd_left (by decide) _
  · exact Odd.mul (by decide) ho
  · rw [mul_pow]
    exact Nat.mul_dvd_mul (by decide) (dvd_pow_self _ (by decide))
  · have hs : ∀ d ∈ seed, d ∣ 1699431195 := by decide +kernel
    exact fun d hd => dvd_mul_of_dvd_left (hs d hd) _
  · exact fun yu => intervals1 hy yl yu
  · rw [hcop.sum_divisors_mul, sigma_B1, sigma_prime hy]

private lemma data2 {y : ℕ} (hy : y.Prime) (yl : 1289 ≤ y) :
    Base y (1401015*y^2) (2797056*(1 + y + y^2)) (1396041*y^2) := by
  have yp := hy.pos
  have ho := hy.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 1401015 y := (hy.coprime_iff_not_dvd.mpr
    (fun h => new_prime hy yl (h.trans (by decide : 1401015 ∣ 1401015^2)))).symm
  refine ⟨by positivity, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · nlinarith only [yl, Nat.mul_le_mul_left y yl]
  · rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (by decide) _
  · exact dvd_mul_of_dvd_left (by decide) _
  · exact Odd.mul (by decide) ho.pow
  · rw [mul_pow]
    exact Nat.mul_dvd_mul (by decide) (dvd_refl _)
  · have hs : ∀ d ∈ seed, d ∣ 1401015 := by decide +kernel
    exact fun d hd => dvd_mul_of_dvd_left (hs d hd) _
  · exact fun yu => (intervals0 hy yl yu).2
  · rw [(hcop.pow_right 2).sum_divisors_mul, sigma_B0, sum_divisors_prime_sq hy]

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

private lemma estimates {p q r R : ℕ} (hp : 1289 ≤ p) (hq : 1289 ≤ q)
    (h : Extra p r R) (hP : r*p*q < 1000 * (1 + R * (p+q))) :
    p+q ≤ 6000 ∧ (p ≤ 2100 ∨ q ≤ 2100) ∧ 600 * (1 + R * (p+q)) ≤ r*p*q := by
  have hr : 0 < r := by rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> omega
  have hR : 1000 * R ≤ 1001 * r := by rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have hf : 1000 * (1 + R * (p+q)) ≤ r * (1002 * (p+q+1)) := by
    nlinarith only [Nat.mul_le_mul_right (p+q) hR, hr, Nat.zero_le (r * (p+q))]
  have hab : p * q < 1002 * (p + q + 1) := by
    rw [mul_assoc] at hP
    exact Nat.lt_of_mul_lt_mul_left (hP.trans_le hf)
  refine ⟨?_,?_,?_⟩
  · nlinarith only [hp, hq, hab]
  · by_contra! hlarge
    nlinarith only [hab,hlarge.1,hlarge.2,Nat.mul_le_mul_right q hlarge.1.le,
      Nat.mul_le_mul_left p hlarge.2.le]
  · have hlow : 630 * (p+q+1) ≤ p*q := by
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

private lemma lift_sum {w A S U p r R y : ℕ} (g : Base w A S U) (hw : w ≤ 2100) (hp : p.Prime)
    (hpa : ¬ p ∣ A) (ht : p ≤ 6000) (ex : Extra p r R)
    (hy : y = 0 ∨ 1158 ≤ y ∧ y ≤ U * R) :
    isSubsetSum (A * r).divisors y := by
  rcases hy with rfl | ⟨h1,h2⟩
  · exact isSubsetSum_zero _
  rcases ex with ⟨rfl,rfl⟩ | ⟨er,eR⟩
  · rw [mul_one] at h2 ⊢
    exact g.cover hw _ h1 h2
  subst r R
  have ha := g.pos
  obtain ⟨x, z, hx, hx', hz, rfl⟩ :=
    split_sum hp.pos ht g.big le_rfl h1 (by simpa [mul_add, add_comm] using h2)
  have hzw : isSubsetSum A.divisors z := by
    rcases hz with rfl | ⟨h,h'⟩
    · exact isSubsetSum_zero _
    · exact g.cover hw _ h h'
  rw [mul_comm z]
  apply isSubsetSum_mono _ (isSubsetSum_add_disj (layer_disjoint hpa)
    (g.cover hw _ hx hx') (isSubsetSum_image_mul hp.pos hzw))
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

private lemma fresh {w A S U p : ℕ} (g : Base w A S U) (hp : p.Prime)
    (lw : 1289 ≤ w) (wp : w < p) : ¬ p ∣ A := by
  intro h
  have hd := hp.dvd_of_dvd_pow (h.trans g.factors)
  rcases hp.dvd_mul.mp hd with h|h
  · exact new_prime hp (by omega) (h.trans (dvd_pow_self _ (by decide)))
  · exact wp.not_ge (Nat.le_of_dvd (by omega) h)

private lemma total {w A S U p q r R : ℕ} (g : Base w A S U) (hp : p.Prime) (hq : q.Prime)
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

private lemma excess_le {w A S U p q r R D : ℕ} (g : Base w A S U)
    (lp : 1289 ≤ p) (lq : 1289 ≤ q) (h : Extra p r R)
    (hd : 0 < D) (he : D + 2 * (A*r*p*q) = S * (r*p*q + (1 + R * (p+q)))) :
    p + q ≤ 6000 ∧ (p ≤ 2100 ∨ q ≤ 2100) ∧ D ≤ U + U * R * (p+q) := by
  have hj : 1000 * D + S * (r*p*q) ≤ 1000 * S * (1 + R * (p+q)) := by
    nlinarith only [he, Nat.mul_le_mul_right (r*p*q) g.deficient]
  have hu : r*p*q < 1000 * (1 + R * (p+q)) :=
    Nat.lt_of_mul_lt_mul_left (show S * (r*p*q) < S * (1000 * (1 + R * (p+q))) by
      nlinarith only [hd,hj])
  have ⟨hb,hw,hf⟩ := estimates lp lq h hu
  refine ⟨hb,hw,?_⟩
  nlinarith only [hj, Nat.mul_le_mul_left S hf, Nat.mul_le_mul_right (1 + R * (p+q)) g.wide]

private lemma finish {w A S U p q r R : ℕ} (g : Base w A S U) (hp : p.Prime) (hq : q.Prime)
    (lw : 1289 ≤ w) (wp : w < p) (wq : w < q) (hne : p ≠ q) (ex : Extra p r R)
    (hw : (A*r*p*q).Weird) : False := by
  have lp : 1289 ≤ p := by omega
  have lq : 1289 ≤ q := by omega
  have hpa := fresh g hp lw wp
  have hqa := fresh g hq lw wq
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
  obtain ⟨hb,hm,ht⟩ := excess_le g lp lq ex hd he
  have hw' : w ≤ 2100 := by omega
  have hx : ∃ x y, isSubsetSum A.divisors x ∧ isSubsetSum (A*r).divisors y ∧
      D = x + y * (p+q) := by
    by_cases h : 1158 ≤ D
    · obtain ⟨x,y,hx,hx',hy,hxy⟩ := split_sum (by omega) hb g.big (Nat.le_mul_of_pos_right _ hR) h ht
      exact ⟨x,y,g.cover hw' x hx hx',lift_sum g hw' hp hpa (by omega) ex hy,hxy⟩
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
        Nat.mem_divisors.mpr ⟨g.seed_dvd d (List.mem_toFinset.mp h'), g.pos.ne'⟩
      exact ⟨D,0,isSubsetSum_mono sub (small D (by unfold attainable; omega)),
        isSubsetSum_zero _, by simp⟩
  obtain ⟨x,y,hx,hy,hxy⟩ := hx
  obtain ⟨s,hs,hsum⟩ := layers g.pos hr hp hq hne hpa hqa hqr hx hy
  apply hw.2 (pseudoperfect_of_excess_subset hw.1 hs _)
  rw [hsig, hsum, ← hxy]

end OddWeirdThreeLayers

open OddWeirdThreeLayers

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2_H4_R1_H4_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1_H3_R1_H2_R2_H4_R1_H4_R1.H1]
  intro _ xs ys ⟨hx, hy, hlen⟩ _
  have ex : ∃ a, 1 ≤ a ∧
      xs = [(3,1), (5,1), (7,1), (11,1), (1213,a)] := by
    simp only [List.forall₂_cons_left_iff, List.forall₂_nil_left_iff] at hx
    obtain ⟨a, _, ha, ⟨b, _, hb, ⟨c, _, hc, ⟨d, _, hd, ⟨e, _, he, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hx
    refine ⟨e.2, he.2.2.1, ?_⟩
    rw [show a = (3,1) from Prod.ext ha.2.1.symm (ha.2.2.2 trivial).symm,
        show b = (5,1) from Prod.ext hb.2.1.symm (hb.2.2.2 trivial).symm,
        show c = (7,1) from Prod.ext hc.2.1.symm (hc.2.2.2 trivial).symm,
        show d = (11,1) from Prod.ext hd.2.1.symm (hd.2.2.2 trivial).symm,
        show e = (1213,e.2) from Prod.ext he.2.1.symm rfl]
  obtain ⟨a,ha,rfl⟩ := ex
  rcases ys with _ | ⟨⟨y,b⟩, _ | ⟨⟨p, i⟩, _ | ⟨⟨q, j⟩, _ | ⟨z, ys⟩⟩⟩⟩ <;> simp at hlen
  simp only [List.foldr] at hy
  obtain ⟨yl0, _, hyp, _, hb, lo, _, hp, _, hi, hq', _, hq, _, hj, _⟩ := hy
  have yl : 1289 ≤ y := by
    by_contra! h
    interval_cases y <;> norm_num at hyp
  simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, pow_one]
  intro hsize hw _
  have eq : 3 * (5 * (7 * (11 * (1213^a * (y^b * (p^i * q^j)))))) =
      1155 * (1213^a * (y^b * (p^i * q^j))) := by ring
  rw [eq] at hsize hw
  have ylp : y < p := by omega
  have ylq : y < q := by omega
  have hne : p ≠ q := by omega
  have hs : a + (b + (i+j)) ≤ 5 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 1213) (show 6 ≤ a + (b + (i+j)) from h)
    rw [pow_add, pow_add, pow_add] at hpow
    have hl := hpow.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul
      (Nat.pow_le_pow_left (by omega : 1213 ≤ y) b)
      (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : 1213 ≤ p) i)
        (Nat.pow_le_pow_left (by omega : 1213 ≤ q) j))))
    exact (by decide : ¬ 1155 * 1213^6 < 10^21)
      (lt_of_le_of_lt (Nat.mul_le_mul_left _ hl) hsize)
  have cases : (a = 1 ∧ b = 1 ∧ i = 1 ∧ j = 1) ∨
      (a = 2 ∧ b = 1 ∧ i = 1 ∧ j = 1) ∨ (a = 1 ∧ b = 2 ∧ i = 1 ∧ j = 1) ∨
      (a = 1 ∧ b = 1 ∧ i = 2 ∧ j = 1) ∨ (a = 1 ∧ b = 1 ∧ i = 1 ∧ j = 2) := by
    clear * - ha hb hi hj hs
    omega
  rcases cases with ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩ |
    ⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩
  · apply finish (data0 hyp yl) hp hq yl ylp ylq hne (r := 1) (R := 1) (Or.inl ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish (data1 hyp yl) hp hq yl ylp ylq hne (r := 1) (R := 1) (Or.inl ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish (data2 hyp yl) hp hq yl ylp ylq hne (r := 1) (R := 1) (Or.inl ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish (data0 hyp yl) hp hq yl ylp ylq hne (r := p) (R := p+1) (Or.inr ⟨rfl,rfl⟩)
    convert hw using 1
    ring
  · apply finish (data0 hyp yl) hq hp yl ylq ylp hne.symm (r := q) (R := q+1) (Or.inr ⟨rfl,rfl⟩)
    convert hw using 1
    ring
