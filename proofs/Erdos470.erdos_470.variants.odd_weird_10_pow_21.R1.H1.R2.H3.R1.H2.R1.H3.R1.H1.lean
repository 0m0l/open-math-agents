import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1
import Mathlib

/-!
For a primitive abundant number, it suffices to represent the excess
`σ(n) - 2 * n` as a sum of distinct proper divisors. The excess is divisible
by 13, so seven small subset sums handle the excesses below 100. For larger
excesses, bounds on the abundancy of the cofactor allow a subset-sum interval
to be lifted through the prime powers.

The subset-sum interval and bit-mask lemmas follow the proof of
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H4`.
The geometric-series comparison follows the proof of
`Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H4`.
-/

namespace OMA.OddWeirdSevenThreeSquared

open Finset ArithmeticFunction

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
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

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

/-- Lift a covered divisor set `D` of `m` through `p^k` using an auxiliary `p`-free covered set `A`
dividing `m`. Every element stays a proper divisor of `m * p^k`, and the sum grows by at least `p^k`. -/
lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        refine ⟨dvd_mul_of_dvd_left hd1 _, ?_⟩
        exact lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C
def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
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
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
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

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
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

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

/-- Squarefree factors multiply the initial divisor list of (3^2). -/
def baseDivisors (ps : List ℕ) : List ℕ :=
  let m := 9 * ps.prod
  let ds := ps.foldl (fun ds p => ds.flatMap fun d => [d, d * p]) [1, 3, 9]
  insSort (ds.filter (· < m))

def checkDivisors (m : ℕ) (ds : List ℕ) : Bool :=
  let seed := ds.take 13
  let rest := ds.drop 13
  strictlyInc ds &&
    ds.all (fun d => m % d == 0 && decide (d < m)) &&
    decide (200 ≤ seed.sum) &&
    checkBitsRange (subsetMask seed) 100 (seed.sum - 100) &&
    checkGreedy 100 seed.sum rest

lemma checkDivisors_sound {m : ℕ} {ds : List ℕ} (h : checkDivisors m ds = true) :
    (∀ d ∈ ds.toFinset, d ∣ m ∧ d < m) ∧
    (∑ d ∈ ds.toFinset, d) = ds.sum ∧ 200 ≤ ds.sum ∧
    Covered ds.toFinset 100 (ds.sum - 100) := by
  unfold checkDivisors at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hinc, hdvd⟩, hsize⟩, hbits⟩, hgreedy⟩ := h
  let seed := ds.take 13
  let rest := ds.drop 13
  have hsplit : seed ++ rest = ds := List.take_append_drop 13 ds
  have hnd := strictlyInc_nodup hinc
  have ⟨hseed, hrest, hdisj⟩ := List.nodup_append.mp (hsplit.symm ▸ hnd)
  have hcov : Covered seed.toFinset 100 (seed.sum - 100) :=
    fun _ hlo hhi => subsetSum_of_testBit hseed (testBit_of_checkBitsRange hbits hlo hhi)
  have hcovAll := checkGreedy_sound hgreedy hrest
    (fun d hd hm => hdisj d (List.mem_toFinset.mp hm) d hd rfl)
    (show 100 ≤ seed.sum by change 200 ≤ seed.sum at hsize; omega) hcov
  rw [← List.toFinset_append, ← List.sum_append, hsplit] at hcovAll
  refine ⟨?_, by simpa using List.sum_toFinset (fun d : ℕ => d) hnd, ?_, hcovAll⟩
  · intro d hd
    exact ⟨Nat.dvd_of_mod_eq_zero (hdvd d (List.mem_toFinset.mp hd)).1,
      (hdvd d (List.mem_toFinset.mp hd)).2⟩
  · rw [← hsplit, List.sum_append]
    change 200 ≤ seed.sum at hsize
    omega

/-- A covered interval whose divisor set has sum at least half the number. -/
def DivisorCover (m : ℕ) : Prop :=
  ∃ D : Finset ℕ, ∃ S : ℕ,
    (∀ d ∈ D, d ∣ m ∧ d < m) ∧ (∑ d ∈ D, d) = S ∧
    m ≤ 2 * S ∧ 200 ≤ S ∧ Covered D 100 (S - 100)

def AuxiliaryCover (m p : ℕ) : Prop :=
  ∃ A : Finset ℕ, ∃ T : ℕ,
    (∀ d ∈ A, d ∣ m ∧ d < m ∧ ¬p ∣ d) ∧ (∑ d ∈ A, d) = T ∧
    (p + 2) * 100 ≤ T + 1 ∧ Covered A 100 (T - 100)

lemma AuxiliaryCover.mul {m p k : ℕ} (h : AuxiliaryCover m p) (hk : 0 < k) :
    AuxiliaryCover (m * k) p := by
  obtain ⟨A, T, hA, hs, hstep, hcov⟩ := h
  refine ⟨A, T, ?_, hs, hstep, hcov⟩
  intro d hd
  exact ⟨dvd_mul_of_dvd_left (hA d hd).1 k,
    (hA d hd).2.1.trans_le (Nat.le_mul_of_pos_right _ hk), (hA d hd).2.2⟩

lemma DivisorCover.mul_pow {m p : ℕ} (h : DivisorCover m) (hp : p.Prime)
    (haux : AuxiliaryCover m p) (k : ℕ) : DivisorCover (m * p ^ k) := by
  obtain ⟨D, S, hD, hS, hm, hsize, hcov⟩ := h
  obtain ⟨A, T, hA, hT, hstep, hcovA⟩ := haux
  obtain ⟨E, U, hE, hU, hscale, hcovE⟩ :=
    covered_mul_extend hp (by decide : 1 ≤ 100) hD hS hcov hsize hA hT hcovA hstep k
  refine ⟨E, U, hE, hU, ?_, ?_, hcovE⟩
  · calc
      m * p ^ k ≤ (2 * S) * p ^ k := Nat.mul_le_mul_right _ hm
      _ = 2 * (p ^ k * S) := by ring
      _ ≤ 2 * U := Nat.mul_le_mul_left _ hscale
  · exact hsize.trans ((Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)).trans hscale)

def checkCoverSets (ps : List ℕ) : Bool :=
  let m := 9 * ps.prod
  let ds := baseDivisors ps
  checkDivisors m ds && decide (m ≤ 2 * ds.sum) &&
    ps.all fun p =>
      let aux := baseDivisors (ps.erase p)
      checkDivisors m aux && decide ((p + 2) * 100 ≤ aux.sum + 1) &&
        aux.all (fun d => decide (¬p ∣ d))

lemma checkCoverSets_sound {ps : List ℕ} (h : checkCoverSets ps = true) :
    DivisorCover (9 * ps.prod) ∧ ∀ p ∈ ps, AuxiliaryCover (9 * ps.prod) p := by
  simp only [checkCoverSets, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hbase, hsize⟩, haux⟩ := h
  obtain ⟨hd, hs, hl, hc⟩ := checkDivisors_sound hbase
  refine ⟨⟨_, _, hd, hs, hsize, hl, hc⟩, ?_⟩
  intro p hp
  obtain ⟨⟨hds, hstep⟩, hfree⟩ := haux p hp
  obtain ⟨hd, hs, _, hc⟩ := checkDivisors_sound hds
  exact ⟨_, _, fun d hd' => ⟨(hd d hd').1, (hd d hd').2, hfree d (List.mem_toFinset.mp hd')⟩,
    hs, hstep, hc⟩

def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * powerSum p e

lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ', pow_zero]
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, ← sigma_one_apply_prime_pow hp, ih, powerSum, add_comm]

lemma powerSum_mul_pred {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  have hp' : p - 1 + 1 = p := by omega
  induction e with
  | zero => simpa [powerSum] using hp'
  | succ e ih =>
    simp only [powerSum, add_mul, one_mul]
    calc
      p - 1 + p * powerSum p e * (p - 1) + 1 =
          p * (powerSum p e * (p - 1)) + (p - 1 + 1) := by ring
      _ = p * (powerSum p e * (p - 1) + 1) := by rw [hp', Nat.mul_add, mul_one]
      _ = p ^ (e + 1 + 1) := by rw [ih]; exact (pow_succ' _ _).symm

lemma powerSum_bound {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    powerSum p e * (b - 1) ≤ p ^ e * b := by
  have hp : 2 ≤ p := hb.trans hbp
  have hps := powerSum_mul_pred hp e
  rw [pow_succ] at hps
  have hc : p * (b - 1) ≤ b * (p - 1) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, mul_one, mul_one, Nat.mul_comm p b]
    omega
  apply Nat.le_of_mul_le_mul_right _ (show 0 < p - 1 by omega)
  calc
    powerSum p e * (b - 1) * (p - 1) = powerSum p e * (p - 1) * (b - 1) := by ring
    _ ≤ (p ^ e * p) * (b - 1) := Nat.mul_le_mul_right _ (by omega)
    _ = p ^ e * (p * (b - 1)) := by ring
    _ ≤ p ^ e * (b * (p - 1)) := Nat.mul_le_mul_left _ hc
    _ = p ^ e * b * (p - 1) := by ring

def value (ps : List ℕ) (f : ℕ → ℕ) : ℕ :=
  (ps.map (fun p => p ^ f p)).prod

def sigmaProduct (ps : List ℕ) (f : ℕ → ℕ) : ℕ :=
  (ps.map (fun p => powerSum p (f p))).prod

def denominator (ps : List ℕ) : ℕ := (ps.map (· - 1)).prod

lemma product_bound {ps bs : List ℕ}
    (h : List.Forall₂ (fun p b => 2 ≤ b ∧ b ≤ p) ps bs) (f : ℕ → ℕ) :
    0 < value ps f ∧ 0 < denominator bs ∧
      sigmaProduct ps f * denominator bs ≤ value ps f * bs.prod := by
  induction h with
  | nil => simp [value, denominator, sigmaProduct]
  | @cons p b ps bs hb htail ih =>
    obtain ⟨hb, hbp⟩ := hb
    change 0 < p ^ f p * value ps f ∧ 0 < (b - 1) * denominator bs ∧
      (powerSum p (f p) * sigmaProduct ps f) * ((b - 1) * denominator bs) ≤
        (p ^ f p * value ps f) * (b * bs.prod)
    refine ⟨Nat.mul_pos (pow_pos (by omega) _) ih.1,
      Nat.mul_pos (by omega) ih.2.1, ?_⟩
    calc
      (powerSum p (f p) * sigmaProduct ps f) * ((b - 1) * denominator bs) =
          (powerSum p (f p) * (b - 1)) * (sigmaProduct ps f * denominator bs) := by ring
      _ ≤ (p ^ f p * b) * (value ps f * bs.prod) :=
        Nat.mul_le_mul (powerSum_bound hb hbp _) ih.2.2
      _ = (p ^ f p * value ps f) * (b * bs.prod) := by ring

lemma bound_of_abundant {m s : ℕ} {ps bs : List ℕ} {f : ℕ → ℕ}
    (hs : 2 * (m * value ps f) < s * sigmaProduct ps f)
    (h : List.Forall₂ (fun p b => 2 ≤ b ∧ b ≤ p) ps bs) :
    2 * m * denominator bs < s * bs.prod := by
  obtain ⟨_, hden, hprod⟩ := product_bound h f
  apply Nat.lt_of_mul_lt_mul_right (a := value ps f)
  calc
    (2 * m * denominator bs) * value ps f = 2 * (m * value ps f) * denominator bs := by ring
    _ < (s * sigmaProduct ps f) * denominator bs := Nat.mul_lt_mul_of_pos_right hs hden
    _ = s * (sigmaProduct ps f * denominator bs) := by ring
    _ ≤ s * (value ps f * bs.prod) := Nat.mul_le_mul_left _ hprod
    _ = (s * bs.prod) * value ps f := by ring

lemma prime_coprime_value {p : ℕ} {ps : List ℕ} (f : ℕ → ℕ) (hp : p.Prime)
    (hs : ∀ q ∈ ps, q.Prime ∧ p ≠ q) : p.Coprime (value ps f) := by
  induction ps with
  | nil => simp [value]
  | cons q qs ih =>
    have ⟨hq, hne⟩ := hs q (by simp)
    have hc : p.Coprime (q ^ f q) := by
      simpa using Nat.coprime_pow_primes 1 (f q) hp hq hne
    exact hc.mul_right (ih (fun r hr => hs r (by simp [hr])))

lemma sigma_mul {m n : ℕ} (h : m.Coprime n) :
    sigma 1 (m * n) = sigma 1 m * sigma 1 n := by
  simpa only [sigma_one_apply] using h.sum_divisors_mul

lemma sigma_value {ps : List ℕ} (f : ℕ → ℕ) (hnd : ps.Nodup)
    (hprime : ∀ p ∈ ps, p.Prime) : sigma 1 (value ps f) = sigmaProduct ps f := by
  induction ps with
  | nil => simp [value, sigmaProduct]
  | cons p ps ih =>
    have ⟨hnp, hnd⟩ := List.nodup_cons.mp hnd
    have hp := hprime p (by simp)
    have hs : ∀ q ∈ ps, q.Prime := fun q hq => hprime q (by simp [hq])
    have hc := prime_coprime_value f hp
      (fun q hq => ⟨hs q hq, fun heq => hnp (heq ▸ hq)⟩)
    change sigma 1 (p ^ f p * value ps f) =
      powerSum p (f p) * sigmaProduct ps f
    rw [sigma_mul (hc.pow_left _), powerSum_eq_sigma hp, ih hnd hs]

lemma cover_value {ps : List ℕ} (f : ℕ → ℕ) (h : checkCoverSets ps = true)
    (hprime : ∀ p ∈ ps, p.Prime ∧ 0 < f p) :
    DivisorCover (9 * value ps f) := by
  have extend : ∀ (qs : List ℕ) (m : ℕ), DivisorCover m →
      (∀ p ∈ qs, p.Prime ∧ AuxiliaryCover m p) →
      DivisorCover (m * value qs (fun p => f p - 1)) := by
    intro qs
    induction qs with
    | nil => simp [value]
    | cons p qs ih =>
      intro m hm hp
      have ⟨hpp, haux⟩ := hp p (by simp)
      have hnext := hm.mul_pow hpp haux (f p - 1)
      have hout := ih (m * p ^ (f p - 1)) hnext (fun q hq => by
        have ⟨hqp, hqaux⟩ := hp q (by simp [hq])
        exact ⟨hqp, hqaux.mul (pow_pos hpp.pos _)⟩)
      simpa [value, mul_assoc] using hout
  obtain ⟨hbase, haux⟩ := checkCoverSets_sound h
  have hall := extend ps (9 * ps.prod) hbase fun p hp => ⟨(hprime p hp).1, haux p hp⟩
  have heq : ps.prod * value ps (fun p => f p - 1) = value ps f := by
    unfold value
    nth_rw 1 [← List.map_id ps]
    rw [← List.prod_map_mul]
    congr 1
    apply List.map_congr_left
    intro p hp
    change p * p ^ (f p - 1) = p ^ f p
    have he := (hprime p hp).2
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ f p)]
  rwa [mul_assoc, heq] at hall

lemma same_bounds_with_last {ps : List ℕ} {p lo : ℕ}
    (hps : ∀ q ∈ ps, 2 ≤ q) (hlo : 2 ≤ lo) (hp : lo ≤ p) :
    List.Forall₂ (fun p b => 2 ≤ b ∧ b ≤ p) (ps ++ [p]) (ps ++ [lo]) := by
  induction ps with
  | nil => exact .cons ⟨hlo, hp⟩ .nil
  | cons q qs ih =>
    exact .cons ⟨hps q (by simp), le_rfl⟩ (ih (fun r hr => hps r (by simp [hr])))

lemma sorted_support {n : ℕ} (hn : n ≠ 0) (hodd : Odd n)
    (hcard : n.primeFactors.card = 7) (h5 : ¬5 ∣ n) (h7 : ¬7 ∣ n)
    (h3 : 3 ∣ n) (h11 : 11 ∣ n) (h13 : 13 ∣ n) :
    ∃ a b c p : ℕ, 17 ≤ a ∧ a < b ∧ b < c ∧ c < p ∧
      ([3, 11, 13, a, b, c, p] : List ℕ).toFinset = n.primeFactors := by
  let extras := ((n.primeFactors.erase 3).erase 11).erase 13
  have hm3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn⟩
  have hm11 : 11 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h11, hn⟩
  have hm13 : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h13, hn⟩
  have he11 : 11 ∈ n.primeFactors.erase 3 := by simp [hm11]
  have he13 : 13 ∈ (n.primeFactors.erase 3).erase 11 := by simp [hm13]
  have hlen : extras.sort.length = 4 := by
    rw [Finset.length_sort]
    dsimp only [extras]
    rw [Finset.card_erase_of_mem he13, Finset.card_erase_of_mem he11,
      Finset.card_erase_of_mem hm3, hcard]
  have hshape : ∃ a b c p, extras.sort (· ≤ ·) = [a, b, c, p] := by
    generalize h : extras.sort (· ≤ ·) = l at hlen ⊢
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨p, _ | ⟨q, t⟩⟩⟩⟩⟩ <;> simp_all
  obtain ⟨a, b, c, p, hsort⟩ := hshape
  have hpair := (Finset.sortedLT_sort extras).pairwise
  rw [hsort] at hpair
  have hab := (List.pairwise_cons.mp hpair).1 b (by simp)
  have hpair := (List.pairwise_cons.mp hpair).2
  have hbc := (List.pairwise_cons.mp hpair).1 c (by simp)
  have hcp := (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 p (by simp)
  have hmem {q : ℕ} : q ∈ extras ↔ q ∈ [a, b, c, p] := by
    rw [← hsort, Finset.mem_sort]
  have hma := hmem.mpr (by simp : a ∈ [a, b, c, p])
  simp only [extras, Finset.mem_erase] at hma
  obtain ⟨ha13, ha11, ha3, ha⟩ := hma
  obtain ⟨hap, had, _⟩ := Nat.mem_primeFactors.mp ha
  have ha2 := hap.two_le
  have hno2 : ¬2 ∣ n := fun h => (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h)
  have hlo : 17 ≤ a := by
    by_contra! h
    interval_cases a <;> first
      | exact hno2 had
      | exact h5 had
      | exact h7 had
      | contradiction
  refine ⟨a, b, c, p, hlo, hab, hbc, hcp, ?_⟩
  ext q
  rw [List.mem_toFinset, List.mem_cons, List.mem_cons, List.mem_cons, ← hmem]
  simp only [extras, Finset.mem_erase]
  grind

lemma odd_gap {x y : ℕ} (hx : Odd x) (hy : Odd y) (hlt : x < y) : x + 2 ≤ y := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  omega

def smallPrimes : List ℕ := [17, 19, 23, 29, 31, 37, 41, 43, 47, 53]

def orderedAbundantTriple (a b c : ℕ) : Bool :=
  let bs := [11, 13, a, b, c, c + 2]
  decide (a < b ∧ b < c ∧ 18 * denominator bs < 13 * bs.prod)

def computedTriples : List (ℕ × ℕ × ℕ) :=
  smallPrimes.flatMap fun a => smallPrimes.flatMap fun b =>
    (smallPrimes.filter (orderedAbundantTriple a b)).map fun c => (a, b, c)

def triples : List (ℕ × ℕ × ℕ) :=
  [(17,19,23), (17,19,29), (17,19,31), (17,19,37), (17,19,41), (17,19,43),
   (17,19,47), (17,19,53), (17,23,29), (17,23,31), (17,23,37), (17,23,41),
   (17,23,43), (17,29,31), (19,23,29), (19,23,31), (19,23,37), (19,29,31)]

set_option maxHeartbeats 0 in
lemma computedTriples_eq : computedTriples = triples := by decide +kernel

lemma prime_mem_smallPrimes {p : ℕ} (hp : p.Prime) (hlo : 17 ≤ p) (hhi : p < 59) :
    p ∈ smallPrimes := by
  interval_cases p <;> first
    | decide
    | exact (by decide : ¬Nat.Prime _) hp |>.elim

lemma classify_triple {a b c p : ℕ} {f : ℕ → ℕ}
    (hlo : 17 ≤ a) (hab : a < b) (hbc : b < c) (hbp : c + 2 ≤ p) (h19 : 19 ≤ b)
    (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hAb : 2 * (9 * value [11, 13, a, b, c] f * p ^ f p) <
      13 * sigmaProduct [11, 13, a, b, c] f * powerSum p (f p)) :
    (a, b, c) ∈ triples := by
  have hfull : 2 * (9 * value [11, 13, a, b, c, p] f) <
      13 * sigmaProduct [11, 13, a, b, c, p] f := by
    simpa [value, sigmaProduct, mul_assoc] using hAb
  have hc59 : c < 59 := by
    by_contra! h
    have hbounds : List.Forall₂ (fun p b => 2 ≤ b ∧ b ≤ p)
        [11, 13, a, b, c, p] [11, 13, 17, 19, 59, 61] :=
      .cons (by omega) (.cons (by omega) (.cons (by omega) (.cons (by omega)
        (.cons (by omega) (.cons (by omega) .nil)))))
    have hfalse := bound_of_abundant hfull hbounds
    norm_num [denominator] at hfalse
  have hbounds : List.Forall₂ (fun p b => 2 ≤ b ∧ b ≤ p)
      [11, 13, a, b, c, p] [11, 13, a, b, c, c + 2] :=
    same_bounds_with_last (ps := [11, 13, a, b, c])
      (by simp; omega) (by omega) hbp
  have hgood := bound_of_abundant hfull hbounds
  rw [← computedTriples_eq]
  unfold computedTriples
  exact List.mem_flatMap.mpr ⟨a, prime_mem_smallPrimes ha hlo (by omega),
    List.mem_flatMap.mpr ⟨b, prime_mem_smallPrimes hb (by omega) (by omega),
      List.mem_map.mpr ⟨c, List.mem_filter.mpr
        ⟨prime_mem_smallPrimes hc (by omega) hc59, decide_eq_true ⟨hab, hbc, hgood⟩⟩, rfl⟩⟩⟩

set_option maxHeartbeats 0 in
lemma triples_cover : triples.all (fun ⟨a, b, c⟩ => checkCoverSets [11, 13, a, b, c]) = true := by
  decide +kernel

lemma powerSum_ratio_mono {p i j : ℕ} (h : i ≤ j) :
    powerSum p i * p ^ j ≤ powerSum p j * p ^ i := by
  induction h with
  | refl => exact le_rfl
  | @step j hj ih =>
    calc
      powerSum p i * p ^ (j + 1) = p * (powerSum p i * p ^ j) := by rw [pow_succ']; ring
      _ ≤ p * (powerSum p j * p ^ i) := Nat.mul_le_mul_left _ ih
      _ ≤ powerSum p (j + 1) * p ^ i := by rw [powerSum, add_mul, mul_assoc]; omega

def upperNumerator (p e cap : ℕ) : ℕ := if e = cap then p else powerSum p e

def upperDenominator (p e cap : ℕ) : ℕ := if e = cap then p - 1 else p ^ e

/-- An exponent equal to the cap denotes the entire range of larger exponents.
In each box either the least abundancy is at least two or the greatest
abundancy is separated from two by enough to give a defect of at least 800. -/
def checkDefect (cap : ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | [], m, s, u, v => decide (2 * m ≤ s ∨ 800 * v + m * u ≤ 2 * m * v)
  | p :: ps, m, s, u, v =>
    (List.range cap).all fun j =>
      let e := j + 1
      checkDefect cap ps (m * p ^ e) (s * powerSum p e)
        (u * upperNumerator p e cap) (v * upperDenominator p e cap)

lemma checkDefect_at {cap : ℕ} {ps : List ℕ} (g : ℕ → ℕ)
    (hg : ∀ p ∈ ps, 0 < g p ∧ g p ≤ cap) {m s u v : ℕ}
    (h : checkDefect cap ps m s u v = true) :
    let M := m * value ps g
    let S := s * sigmaProduct ps g
    let U := u * (ps.map (fun p => upperNumerator p (g p) cap)).prod
    let V := v * (ps.map (fun p => upperDenominator p (g p) cap)).prod
    2 * M ≤ S ∨ 800 * V + M * U ≤ 2 * M * V := by
  induction ps generalizing m s u v with
  | nil => simpa [checkDefect, value, sigmaProduct] using h
  | cons p ps ih =>
    have ⟨he, hcap⟩ := hg p (by simp)
    rw [checkDefect, List.all_eq_true] at h
    specialize h (g p - 1) (List.mem_range.mpr (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ g p)] at h
    simpa [value, sigmaProduct, mul_assoc] using ih (fun q hq => hg q (by simp [hq])) h

def defectCap (a b c : ℕ) : ℕ := if (a, b, c) = (17, 19, 23) then 3 else 1

set_option maxHeartbeats 0 in
lemma triples_defect :
    triples.all (fun ⟨a, b, c⟩ => checkDefect (defectCap a b c) [11, 13, a, b, c] 9 13 13 9) =
      true := by
  decide +kernel

lemma checkDefect_sound {cap : ℕ} {ps : List ℕ} (f : ℕ → ℕ) (hcap : 0 < cap)
    (hps : ∀ p ∈ ps, 2 ≤ p ∧ 0 < f p) (h : checkDefect cap ps 9 13 13 9 = true)
    (hdef : 13 * sigmaProduct ps f < 2 * (9 * value ps f)) :
    800 ≤ 2 * (9 * value ps f) - 13 * sigmaProduct ps f := by
  let g : ℕ → ℕ := fun p => min (f p) cap
  let M := 9 * value ps g
  let S := 13 * sigmaProduct ps g
  let U := 13 * (ps.map (fun p => upperNumerator p (g p) cap)).prod
  let V := 9 * (ps.map (fun p => upperDenominator p (g p) cap)).prod
  let m := 9 * value ps f
  let s := 13 * sigmaProduct ps f
  have hgp (p : ℕ) : g p ≤ f p := min_le_left _ _
  have hg (p : ℕ) (hp : p ∈ ps) : 0 < g p ∧ g p ≤ cap :=
    ⟨lt_min (hps p hp).2 hcap, min_le_right _ _⟩
  have hbase : 2 * M ≤ S ∨ 800 * V + M * U ≤ 2 * M * V := checkDefect_at g hg h
  have hM : 0 < M := by
    refine Nat.mul_pos (by decide) (List.prod_pos ?_)
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (by have := (hps p hp).1; omega) _
  have hV : 0 < V := by
    refine Nat.mul_pos (by decide) (List.prod_pos ?_)
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    have := (hps p hp).1
    unfold upperDenominator
    split <;> first | omega | positivity
  have hMle : M ≤ m := Nat.mul_le_mul_left _ (List.prod_le_prod' fun p hp =>
    Nat.pow_le_pow_right (by have := (hps p hp).1; omega) (hgp p))
  have hslow : S * m ≤ s * M := by
    have hprod : sigmaProduct ps g * value ps f ≤ sigmaProduct ps f * value ps g := by
      unfold sigmaProduct value
      rw [← List.prod_map_mul, ← List.prod_map_mul]
      exact List.prod_le_prod' fun p _ => powerSum_ratio_mono (hgp p)
    calc
      S * m = (13 * 9) * (sigmaProduct ps g * value ps f) := by dsimp [S, m]; ring
      _ ≤ (13 * 9) * (sigmaProduct ps f * value ps g) := Nat.mul_le_mul_left _ hprod
      _ = s * M := by dsimp [s, M]; ring
  have hsup : s * V ≤ m * U := by
    have hprod :
        sigmaProduct ps f * (ps.map (fun p => upperDenominator p (g p) cap)).prod ≤
          value ps f * (ps.map (fun p => upperNumerator p (g p) cap)).prod := by
      unfold sigmaProduct value
      rw [← List.prod_map_mul, ← List.prod_map_mul]
      apply List.prod_le_prod'
      intro p hp
      by_cases he : g p = cap
      · simpa [upperNumerator, upperDenominator, he] using powerSum_bound (hps p hp).1 le_rfl (f p)
      · have heq : g p = f p := by
          exact min_eq_left (le_of_not_gt fun hlt => he (min_eq_right hlt.le))
        simp [upperNumerator, upperDenominator, heq, mul_comm, show f p ≠ cap from heq ▸ he]
    calc
      s * V = (13 * 9) * (sigmaProduct ps f * (ps.map (fun p => upperDenominator p (g p) cap)).prod) := by
        dsimp [s, V]; ring
      _ ≤ (13 * 9) * (value ps f * (ps.map (fun p => upperNumerator p (g p) cap)).prod) :=
        Nat.mul_le_mul_left _ hprod
      _ = m * U := by dsimp [m, U]; ring
  have hsep : 800 * V + M * U ≤ 2 * M * V := by
    refine hbase.resolve_left ?_
    intro hlarge
    have hmul : (2 * m) * M ≤ s * M := calc
      _ = (2 * M) * m := by ring
      _ ≤ S * m := Nat.mul_le_mul_right _ hlarge
      _ ≤ s * M := hslow
    exact (not_le_of_gt hdef) (Nat.le_of_mul_le_mul_right hmul hM)
  have hdelta : 800 + s ≤ 2 * m := by
    apply Nat.le_of_mul_le_mul_right (c := V * M) _ (Nat.mul_pos hV hM)
    calc
      (800 + s) * (V * M) = (800 * V) * M + (s * V) * M := by ring
      _ ≤ (800 * V) * m + (m * U) * M :=
        Nat.add_le_add (Nat.mul_le_mul_left _ hMle) (Nat.mul_le_mul_right _ hsup)
      _ = (800 * V + M * U) * m := by ring
      _ ≤ (2 * M * V) * m := Nat.mul_le_mul_right _ hsep
      _ = (2 * m) * (V * M) := by ring
  change 800 ≤ 2 * m - s
  omega

def checkSmallExcess (ps : List ℕ) : Bool :=
  let bits := subsetMask ((baseDivisors ps).take 13)
  (List.range 7).all fun i => bits.testBit (13 * (i + 1))

set_option maxHeartbeats 0 in
lemma triples_small :
    triples.all (fun ⟨a, b, c⟩ => checkSmallExcess [11, 13, a, b, c]) = true := by
  decide +kernel

lemma prod_dvd_value {ps : List ℕ} (f : ℕ → ℕ) (h : ∀ p ∈ ps, 0 < f p) :
    ps.prod ∣ value ps f := by
  induction ps with
  | nil => simp [value]
  | cons p ps ih =>
    exact mul_dvd_mul (dvd_pow_self p (h p (by simp)).ne') (ih (fun q hq => h q (by simp [hq])))

lemma represent_small_excess {ps : List ℕ} {n E : ℕ}
    (hcover : checkCoverSets ps = true) (hcheck : checkSmallExcess ps = true)
    (hdvd : 9 * ps.prod ∣ n) (hn : 0 < n) (hE : 0 < E) (hlt : E < 100) (h13 : 13 ∣ E) :
    ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = E := by
  simp only [checkCoverSets, Bool.and_eq_true] at hcover
  have hbase := hcover.1.1
  have hd := (checkDivisors_sound hbase).1
  have hinc : strictlyInc (baseDivisors ps) = true := by
    unfold checkDivisors at hbase
    simp only [Bool.and_eq_true] at hbase
    exact hbase.1.1.1.1
  have hnd : ((baseDivisors ps).take 13).Nodup := (strictlyInc_nodup hinc).take
  obtain ⟨i, hi⟩ := h13
  have hi1 : i - 1 + 1 = i := by omega
  have hmem : i - 1 ∈ List.range 7 := List.mem_range.mpr (by omega)
  have hbit := List.all_eq_true.mp hcheck (i - 1) hmem
  change (subsetMask ((baseDivisors ps).take 13)).testBit (13 * (i - 1 + 1)) = true at hbit
  rw [hi1, ← hi] at hbit
  obtain ⟨t, ht, hs⟩ := subsetSum_of_testBit hnd hbit
  refine ⟨t, ?_, hs⟩
  intro d hdt
  have hdbase := List.mem_of_mem_take (List.mem_toFinset.mp (ht hdt))
  obtain ⟨hddvd, hdlt⟩ := hd d (List.mem_toFinset.mpr hdbase)
  exact Nat.mem_properDivisors.mpr ⟨hddvd.trans hdvd, hdlt.trans_le (Nat.le_of_dvd hn hdvd)⟩

lemma defect_mul_lt {m s p k : ℕ} (hp : 2 ≤ p) (hdef : s < 2 * m)
    (hab : 2 * (m * p ^ k) < s * powerSum p k) :
    (2 * m - s) * p < 2 * m := by
  have h : 2 * m * (p - 1) < s * p := by
    simpa [value, sigmaProduct, denominator] using
      bound_of_abundant (ps := [p]) (bs := [p]) (f := fun _ => k)
        (by simpa [value, sigmaProduct] using hab) (.cons ⟨hp, le_rfl⟩ .nil)
  have hsum : (2 * m) * (p - 1) + 2 * m = (2 * m) * p := by
    calc
      _ = (2 * m) * ((p - 1) + 1) := by ring
      _ = _ := by rw [show p - 1 + 1 = p by omega]
  have hdiff := Nat.sub_mul (2 * m) s p
  omega

lemma deficient_sigma {m : ℕ} (h : m.Deficient) : sigma 1 m < 2 * m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  exact Nat.add_lt_add_right h m |>.trans_le (by omega)

lemma sigma_nine : sigma 1 9 = 13 := by
  have h := powerSum_eq_sigma Nat.prime_three 2
  rw [show (3 : ℕ) ^ 2 = 9 by decide] at h
  exact h.trans (by decide)

lemma upper_excess {u : ℕ} (hu : (3 : ℕ).Coprime u) (hu0 : 0 < u)
    (hproper : ∀ d ∈ (9 * u).properDivisors, d.Deficient) :
    6 * (sigma 1 (9 * u) - 2 * (9 * u)) < 9 * u := by
  have hmem : 3 * u ∈ (9 * u).properDivisors := Nat.mem_properDivisors.mpr
    ⟨mul_dvd_mul (by decide : 3 ∣ 9) dvd_rfl,
      Nat.mul_lt_mul_of_pos_right (by decide : 3 < 9) hu0⟩
  have h3 : sigma 1 3 = 4 := by
    simpa only [pow_one] using (powerSum_eq_sigma Nat.prime_three 1).trans (by decide)
  have hc9 : (9 : ℕ).Coprime u := hu.pow_left 2
  have hdef := deficient_sigma (hproper _ hmem)
  rw [sigma_mul hu, h3] at hdef
  rw [sigma_mul hc9, sigma_nine]
  omega

lemma finish_with_cover {n m s p k : ℕ} (hp : p.Prime) (hcomp : p.Coprime m)
    (hn : n = m * p ^ k) (hs : sigma 1 n = s * powerSum p k)
    (hab : n.Abundant) (hcover : DivisorCover m)
    (hdefect : 800 ≤ 2 * m - s) (hlo : 100 ≤ sigma 1 n - 2 * n)
    (hhi : 6 * (sigma 1 n - 2 * n) < n) :
    n.Pseudoperfect := by
  have hab' : 2 * (m * p ^ k) < s * powerSum p k := by
    rw [← hn, ← hs, sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hab
  obtain ⟨D, S, hD, hS, hm, hsize, hcov⟩ := hcover
  have hp_lt : 800 * p < 2 * m :=
    (Nat.mul_le_mul_right p hdefect).trans_lt (defect_mul_lt hp.two_le (by omega) hab')
  have hstep : (p + 2) * 100 ≤ S + 1 := by
    have := hp.two_le
    omega
  have haux : AuxiliaryCover m p := by
    refine ⟨D, S, ?_, hS, hstep, hcov⟩
    intro d hd
    exact ⟨(hD d hd).1, (hD d hd).2, fun hpd =>
      (hp.coprime_iff_not_dvd.mp hcomp) (hpd.trans (hD d hd).1)⟩
  obtain ⟨E, T, hE, _, hT, _, hcovE⟩ :=
    DivisorCover.mul_pow ⟨D, S, hD, hS, hm, hsize, hcov⟩ hp haux k
  rw [← hn] at hE hT
  obtain ⟨t, ht, hsum⟩ := hcovE _ hlo (by omega)
  exact pseudoperfect_of_excess_subset hab (fun d hd => Nat.mem_properDivisors.mpr (hE d (ht hd))) hsum


end OMA.OddWeirdSevenThreeSquared

open OMA.OddWeirdSevenThreeSquared ArithmeticFunction in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1_H3_R1.H1 := by
  intro n _ hodd habundant hproper hcard h5 h7 h11 h3 h13
  have hn0 := habundant.pos.ne'
  have h3dvd : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  obtain ⟨a, b, c, p, ha17, hab, hbc, hcp, hsupp⟩ :=
    sorted_support hn0 hodd hcard h5 h7 h3dvd h11 h13
  let ps : List ℕ := [11, 13, a, b, c]
  let f : ℕ → ℕ := n.factorization
  have hlist : (3 :: (ps ++ [p])).toFinset = n.primeFactors := hsupp
  have hnd : (3 :: (ps ++ [p])).Nodup := by
    simp [ps, List.nodup_cons]
    omega
  have htailND := (List.nodup_cons.mp hnd).2
  have hpsND := (List.nodup_append.mp htailND).1
  have hprim {q : ℕ} (hq : q ∈ ps ++ [p]) : q.Prime ∧ q ∣ n := by
    have hmem : q ∈ n.primeFactors := by
      rw [← hlist, List.mem_toFinset, List.mem_cons]
      exact Or.inr hq
    exact ⟨(Nat.mem_primeFactors.mp hmem).1, (Nat.mem_primeFactors.mp hmem).2.1⟩
  have hprimes {q : ℕ} (hq : q ∈ ps) : q.Prime ∧ 0 < f q := by
    obtain ⟨hqP, hqd⟩ := hprim (List.mem_append_left _ hq)
    exact ⟨hqP, hqP.factorization_pos_of_dvd hn0 hqd⟩
  have ha := hprim (by simp [ps] : a ∈ ps ++ [p])
  have hb := hprim (by simp [ps] : b ∈ ps ++ [p])
  have hc := hprim (by simp [ps] : c ∈ ps ++ [p])
  have hp := hprim (by simp : p ∈ ps ++ [p])
  have hk : 0 < f p := hp.1.factorization_pos_of_dvd hn0 hp.2
  have h19 : 19 ≤ b := (Nat.add_le_add_right ha17 2).trans
    (odd_gap (hodd.of_dvd_nat ha.2) (hodd.of_dvd_nat hb.2) hab)
  have hlo : c + 2 ≤ p := odd_gap (hodd.of_dvd_nat hc.2) (hodd.of_dvd_nat hp.2) hcp
  have hp3 : p ≠ 3 := by omega
  let m := 9 * value ps f
  let s := 13 * sigmaProduct ps f
  have hnEq : n = m * p ^ f p := by
    calc
      n = ∏ q ∈ n.primeFactors, q ^ n.factorization q :=
        Nat.prod_primeFactors_pow_factorization hn0
      _ = ((3 :: (ps ++ [p])).map fun q => q ^ n.factorization q).prod := by
        rw [← hlist, List.prod_toFinset _ hnd]
      _ = m * p ^ f p := by
        simp [h3, m, value, f, List.prod_append, mul_assoc]
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun hm => hn0 (hnEq.trans (by rw [hm, zero_mul]))
  have h3C : Nat.Coprime 3 (value ps f) :=
    prime_coprime_value f Nat.prime_three fun q hq =>
      ⟨(hprimes hq).1, fun h => (List.nodup_cons.mp hnd).1 (h ▸ List.mem_append_left _ hq)⟩
  have hpC : p.Coprime m := by
    have h9 : p.Coprime 9 := by
      simpa using Nat.coprime_pow_primes 1 2 hp.1 Nat.prime_three hp3
    refine h9.mul_right (prime_coprime_value f hp.1 fun q hq => ⟨(hprimes hq).1, ?_⟩)
    exact fun heq => (List.nodup_append.mp htailND).2.2 q hq p (by simp) heq.symm
  have hmSigma : sigma 1 m = s := by
    have h9 : (9 : ℕ).Coprime (value ps f) := h3C.pow_left 2
    dsimp only [m, s]
    rw [sigma_mul h9, sigma_nine, sigma_value f hpsND (fun q hq => (hprimes hq).1)]
  have hnSigma : sigma 1 n = s * powerSum p (f p) := by
    rw [hnEq, sigma_mul (hpC.symm.pow_right _), hmSigma, powerSum_eq_sigma hp.1]
  have habSigma : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp habundant
  have habNum : 2 * (m * p ^ f p) < s * powerSum p (f p) := by
    rw [← hnEq, ← hnSigma]
    exact habSigma
  have htriple : (a, b, c) ∈ triples :=
    classify_triple ha17 hab hbc hlo h19 ha.1 hb.1 hc.1 habNum
  have hcertCover := List.all_eq_true.mp triples_cover (a, b, c) htriple
  by_cases hexcess : 100 ≤ sigma 1 n - 2 * n
  · have hmProper : m ∈ n.properDivisors := by
      rw [hnEq]
      exact Nat.mem_properDivisors.mpr
        ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hm0 (one_lt_pow₀ hp.1.one_lt hk.ne')⟩
    have hdef : s < 2 * m := hmSigma ▸ deficient_sigma (hproper _ hmProper)
    have hcert := List.all_eq_true.mp triples_defect (a, b, c) htriple
    have hcap : 0 < defectCap a b c := by unfold defectCap; split <;> decide
    have hdefect := checkDefect_sound f hcap
      (fun q hq => ⟨(hprimes hq).1.two_le, (hprimes hq).2⟩) hcert hdef
    have hmCover := cover_value f hcertCover (fun q hq => hprimes hq)
    let u := value ps f * p ^ f p
    have hnU : n = 9 * u := hnEq.trans (by simp [m, u, mul_assoc])
    have hu0 : 0 < u := Nat.pos_of_ne_zero fun hu => hn0 (hnU.trans (by rw [hu, mul_zero]))
    have huC : Nat.Coprime 3 u := h3C.mul_right (by
      simpa using Nat.coprime_pow_primes 1 (f p) Nat.prime_three hp.1 hp3.symm)
    have hproperU : ∀ d ∈ (9 * u).properDivisors, d.Deficient := by
      rwa [← hnU]
    have hupper : 6 * (sigma 1 n - 2 * n) < n := by
      simpa only [← hnU] using upper_excess huC hu0 hproperU
    exact finish_with_cover hp.1 hpC hnEq hnSigma habundant hmCover hdefect hexcess hupper
  · have hsmall := List.all_eq_true.mp triples_small (a, b, c) htriple
    have hdiv : 9 * ps.prod ∣ n := by
      rw [hnEq]
      exact (mul_dvd_mul_left 9 (prod_dvd_value f (fun q hq => (hprimes hq).2))).trans
        (dvd_mul_right m _)
    have hsig13 : 13 ∣ sigma 1 n := by
      rw [hnSigma]
      exact dvd_mul_of_dvd_left (dvd_mul_right 13 _) _
    have hdiv13 : 13 ∣ sigma 1 n - 2 * n :=
      Nat.dvd_sub hsig13 (dvd_mul_of_dvd_right h13 _)
    have hpos : 0 < sigma 1 n - 2 * n := Nat.sub_pos_of_lt habSigma
    obtain ⟨t, ht, hsum⟩ := represent_small_excess hcertCover hsmall hdiv habundant.pos
      hpos (lt_of_not_ge hexcess) hdiv13
    exact pseudoperfect_of_excess_subset habundant ht hsum
