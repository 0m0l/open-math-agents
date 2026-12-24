import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
import Mathlib

/-
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H1.R1.H1:
close the prefix 3^2 * 7^(>=1) * 19^(>=1) with 7 remaining odd primes >= 25 below 10^21.

By the seven premises:
  - if the first tail prime q1 >= 31, premise 2 closes the branch; since 25..28 and 30
    are composite, q1 = 29;
  - for the second tail prime q2 >= 31: q2 >= 45 is premise 5, q2 = 31 is premise 3,
    q2 = 41 is premise 4, leaving q2 = 37 (with 5 primes >= 41) and q2 = 43;
  - when q2 = 43, the third tail prime q3 >= 45 satisfies either q3 = 47 (premise 6),
    q3 = 53 (with 4 primes >= 59), or q3 >= 55 (hence >= 59), where exponent(7) >= 2
    is premise 7, leaving exponent(7) = 1 with 5 primes >= 59.

In all three remaining sub-branches every candidate is divisible by 3^2 * 7 * 19 * 29 = 34713.
Proper divisors of 34713 cover [19, sigma(34713) - 34713 - 19] leaving only the six small
gaps [2, 5, 6, 14, 15, 18]. Extending this coverage across q2 in {37, 43} and the 5 remaining
primes >= 41 restricts sigma(n) - 2n to those six values, and Fang's abundance, gcd, and
modular excess pruning (arXiv:2207.12906) rules out all three sub-branches.
-/

-- Credit: @waleed2247
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H2.lean (via LTS Wiki)

namespace Odd470Step19_29
open Finset ArithmeticFunction

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

lemma cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x :=
        (Finset.add_sum_erase E (fun x : ℕ => x) hdE).symm
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins

lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    dsimp only [D] at hle ⊢
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    dsimp only [D] at this ⊢
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hxn | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · rw [hxn]
        exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with rfl | hxlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (_ha : 0 < a) (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  omega

-- Central coverage invariant with threshold 19 from seed 34713 = 3^2 * 7 * 19 * 29.
def Strong (n : ℕ) : Prop :=
  34713 ≤ n ∧ 3 * n ≤ 4 * (∑ d ∈ n.properDivisors, d) ∧
  Covered n.properDivisors 19 ((∑ d ∈ n.properDivisors, d) - 19)

lemma Strong.gap {n : ℕ} (h : Strong n) : GapUpTo n 19 := by
  rintro d hd
  obtain ⟨hl, hm, hc⟩ := h
  obtain ⟨hdv, _⟩ := Nat.mem_properDivisors.mp hd
  have hd2 : 2 * d ≤ n := by
    obtain ⟨a, ha⟩ := hdv
    have hh : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    simpa [ha, mul_comm d a] using Nat.mul_le_mul_right d hh
  by_cases hh : d ≤ 19
  · omega
  obtain ⟨t, ht, he⟩ := hc (d - 1) (by omega) (by omega)
  have hs : t ⊆ n.properDivisors.filter (· < d) := by
    intro x hx
    have hxle := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx
    exact mem_filter.mpr ⟨ht hx, by omega⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hs
  omega

lemma Strong.mul {n q : ℕ} (h : Strong n) (hq : q.Prime)
    (budget : ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 32 * q + 100 ≤ u) : Strong (n * q) := by
  obtain ⟨u, hu, hqu, hub⟩ := budget
  have hn := h.1
  have hn0 : 0 < n := by omega
  have hu' := Nat.le_of_dvd hn0 hu
  have hp := hq.two_le
  have ht := h.2.1
  refine ⟨hn.trans (Nat.le_mul_of_pos_right _ hq.pos), ?_, ?_⟩
  · have hs := properDivisors_sum_mul_prime_ge hn0 hq
    nlinarith [Nat.mul_le_mul_left q ht]
  by_cases hd : q ∣ n
  · apply cover_raise_existing_prime hn0 hq hd h.gap h.2.2
    have huq : u ∣ ordCompl[q] n := by
      have hh := (hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right (n.factorization q)
      exact hh.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hu)
    have hmem := Nat.mem_divisors.mpr ⟨huq, (Nat.ordCompl_pos q hn0.ne').ne'⟩
    have := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hmem
    omega
  · apply cover_mul_fresh_prime hn0 hq hd h.gap h.2.2
    · omega
    · nlinarith

lemma Strong.times {n m : ℕ} (h : Strong n) (hm : 0 < m)
    (budget : ∀ q : ℕ, q.Prime → q ∣ m → ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 32 * q + 100 ≤ u) :
    Strong (n * m) := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simpa
  | prime_mul q k hq ih =>
    have hk := ih (Nat.pos_of_mul_pos_left hm)
      (fun p hp hpk => budget p hp (dvd_mul_of_dvd_right hpk q))
    obtain ⟨u, hu, hqu, hub⟩ := budget q hq (dvd_mul_right q k)
    rw [mul_comm q k, ← mul_assoc]
    exact hk.mul hq ⟨u, dvd_mul_of_dvd_left hu k, hqu, hub⟩

lemma Strong.power {n p e : ℕ} (h : Strong n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hb : 32 * p + 100 ≤ n) : Strong (n * p ^ e) := by
  apply h.times (pow_pos hp.pos _)
  intro q hq hqe
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqe)
  subst q
  exact ⟨n, dvd_refl _, hpn, hb⟩

lemma base_sum : ∑ d ∈ Nat.properDivisors 34713, d = 27687 := by
  have h : sigma 1 34713 = 62400 := by
    rw [show (34713 : ℕ) = 3^2 * (7^1 * (19^1 * 29^1)) by decide]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^1 * (19^1 * 29^1))),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7^1) (19^1 * 29^1)),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (19^1) (29^1)),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 19),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 29)]
    norm_num [Finset.sum_range_succ]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.add_right_cancel (h.trans (by decide : (62400 : ℕ) = 27687 + 34713))

def seed : List ℕ := [1, 3, 7, 9, 19, 21, 29, 57, 63]
def extra : List ℕ :=
  [87, 133, 171, 203, 261, 399, 551, 609, 1197, 1653, 1827, 3857, 4959, 11571]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma base_strong : Strong 34713 := by
  unfold Strong
  rw [base_sum]
  refine ⟨by decide, by decide, ?_⟩
  have hseed : Covered seed.toFinset 19 190 :=
    cover_of_bitIntervalOk (by decide) (by decide +kernel)
  have hc := cover_of_growIntervalOk (ws := extra) (by decide +kernel) hseed (by decide +kernel)
  have sub : (seed ++ extra).toFinset ⊆ Nat.properDivisors 34713 := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    exact (show ∀ x ∈ seed ++ extra, x ∣ 34713 ∧ x < 34713 by decide +kernel) x
      (List.mem_toFinset.mp hx)
  intro x hl hu
  obtain ⟨t, ht, he⟩ := hc x hl (hu.trans (by decide))
  exact ⟨t, ht.trans sub, he⟩

def holes : List ℕ := [2, 5, 6, 14, 15, 18]

def coeff (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool → ℕ
  | 0, _, _, _, _, _ => 0
  | k + 1, a, b, x, y, neg =>
    if b = 0 then (if neg then x else m - x)
    else coeff m k b (a % b) y (x + a / b * y) (!neg)

def outside (b s g w e : ℕ) : Bool :=
  e % g != 0 || decide (10^21 * g ≤ b * (w * e % s))

def reject (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  let w := coeff s 100 s (2 * b) 0 1 true
  (2 * b * w + g) % s == 0 && holes.all (outside b s g w)

def common (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  !(holes.any fun e => e % g == 0)

def cut (b s r p : ℕ) : Bool :=
  decide (10^21 ≤ b * p ^ r) || decide (s * p ^ r ≤ 2 * b * (p - 1) ^ r)

def powers (b s p low : ℕ) (step : ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | k + 1, v, t =>
    let z := v * p
    let u := t * p + 1
    let x := b * z
    let y := s * u
    decide (10^21 ≤ x * low) ||
      (step x y && powers b s p low step k z u)

def scan (b s r : ℕ) (step : ℕ → ℕ → List ℕ → Bool) : List ℕ → Bool
  | [] => cut b s (r + 1) 2600
  | p :: ps =>
    cut b s (r + 1) p ||
    (powers b s p (p ^ r) (fun x y => step x y ps) 71 1 1 && scan b s r step ps)

def run : ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, _, _, _ => false
  | r + 1, b, s, ps =>
    decide (2 * b ≤ s) || common b s ||
    (decide (r ≤ 1) && reject b s) ||
    scan b s r (run r) ps

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e * p + 1

def fixedSpec (r minLo : ℕ) (ps : List ℕ) : List (ℕ × ℕ × Bool) → ℕ → ℕ → Bool
  | [], b, s => run r b s ps
  | (q, e0, exact) :: qs, b, s =>
    if exact then
      fixedSpec r minLo ps qs (b * q ^ e0) (s * geom q e0)
    else
      let low := (qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r
      powers b s q low (fixedSpec r minLo ps qs) 71 (q ^ (e0 - 1)) (geom q (e0 - 1))

def factor40 : ℕ := 815915283247897734345611269596115894272000000000
def list59 : List ℕ :=
  [
   59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
   137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
   227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
   313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613,
   617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719,
   727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827,
   829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
   947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049,
   1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163,
   1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283,
   1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423,
   1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489, 1493, 1499, 1511,
   1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619,
   1621, 1627, 1637, 1657, 1663, 1667, 1669, 1681, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741,
   1747, 1753, 1759, 1763, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1849, 1861, 1867,
   1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1927, 1931, 1933, 1949, 1951, 1973, 1979, 1987,
   1993, 1997, 1999, 2003, 2011, 2017, 2021, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087,
   2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141, 2143, 2153, 2161, 2173, 2179, 2203, 2207, 2209,
   2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2279, 2281, 2287, 2293, 2297, 2309, 2311,
   2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2419,
   2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2491, 2501, 2503, 2521, 2531, 2537, 2539, 2543,
   2549, 2551, 2557, 2579, 2591, 2593]

def list41 : List ℕ := 41 :: 43 :: 47 :: 53 :: list59

def valF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * valF xs

def sumF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => geom p e * sumF xs

def Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) ∧ xs.Pairwise (fun a b => a.1 < b.1)

lemma Valid.tail {a : ℕ × ℕ} {xs : List (ℕ × ℕ)} (h : Valid (a :: xs)) : Valid xs :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h.2).2⟩

lemma Valid.lo {p e : ℕ} {xs : List (ℕ × ℕ)} (h : Valid ((p, e) :: xs)) :
    ∀ x ∈ xs, p + 1 ≤ x.1 := (List.pairwise_cons.mp h.2).1

lemma valF_map (xs : List (ℕ × ℕ)) :
    valF xs = (xs.map fun (p, e) => p ^ e).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [valF, ih]

lemma geom_eq_sum (p e : ℕ) : geom p e = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom_sum_succ, ← ih, geom, Nat.mul_comm p]

lemma geom_step (p i : ℕ) : geom p (i + 1) = geom p i * p + 1 := rfl

lemma geom_lb (p i : ℕ) : p ^ i ≤ geom p i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, pow_succ]
    exact le_trans (Nat.mul_le_mul_right p ih) (Nat.le_succ _)

lemma Valid.sigma {xs : List (ℕ × ℕ)} (h : Valid xs) : sigma 1 (valF xs) = sumF xs := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    have hp : p.Prime := (h.1 _ (.head _)).1
    have hc : p.Coprime (valF xs) := by
      rw [valF_map]
      apply Nat.coprime_list_prod_right_iff.mpr
      intro z hz
      obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp hz
      have hq' : q.Prime := (h.tail.1 _ hq).1
      have hlt : p < q := h.lo _ hq
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd))).pow_right f
    rw [valF, sumF, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
      sigma_one_apply_prime_pow hp, ← geom_eq_sum, ih h.tail]

lemma sumF_lb (xs : List (ℕ × ℕ)) : valF xs ≤ sumF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a
    rw [valF, sumF]
    exact Nat.mul_le_mul (geom_lb _ _) ih

lemma Valid.min {xs : List (ℕ × ℕ)} (h : Valid xs) :
    (xs.map Prod.fst).prod ≤ valF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    obtain ⟨hp, he⟩ := h.1 (p, e) (.head _)
    have hl : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    rw [pow_one] at hl
    rw [List.map_cons, List.prod_cons, valF]
    exact Nat.mul_le_mul hl (ih h.tail)

lemma Valid.bounds {xs : List (ℕ × ℕ)} (h : Valid xs) {p : ℕ} (hp : 2 ≤ p)
    (lo : ∀ a ∈ xs, p ≤ a.1) :
    p ^ xs.length ≤ valF xs ∧ sumF xs * (p - 1) ^ xs.length ≤ valF xs * p ^ xs.length := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨q, e⟩ := a
    have hpq : p ≤ q := lo _ (.head _)
    have he : 1 ≤ e := (h.1 _ (.head _)).2
    have hq : 1 ≤ q := by omega
    obtain ⟨hb, hs⟩ := ih h.tail (fun a ha => lo a (.tail _ ha))
    have hg : geom q e * (q - 1) ≤ q ^ e * q := by
      rw [geom_eq_sum, geom_sum_mul_of_one_le hq, pow_succ]
      exact Nat.sub_le _ _
    have hg' : geom q e * (p - 1) ≤ q ^ e * p := by
      have hh := Nat.mul_le_mul_right (q - p) (geom_lb q e)
      rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hg ⊢
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hh
      have h2 := Nat.mul_le_mul_left (geom q e) hpq
      have h3 := Nat.mul_le_mul_left (q ^ e) hpq
      omega
    have hqe : q ≤ q ^ e := by simpa using (Nat.pow_le_pow_right hq he : q ^ 1 ≤ q ^ e)
    simp only [valF, sumF, List.length_cons, pow_succ]
    constructor
    · rw [mul_comm (p ^ xs.length)]
      exact Nat.mul_le_mul (hpq.trans hqe) hb
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul hg' hs

structure Live (b s : ℕ) (xs : List (ℕ × ℕ)) : Prop where
  valid : Valid xs
  pos : 0 < b
  cap : b * valF xs < 10^21
  tiny : ∃ e ∈ holes, s * sumF xs = 2 * (b * valF xs) + e

lemma Live.tail {b s p i : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s ((p, i) :: xs)) :
    Live (b * p ^ i) (s * geom p i) xs := by
  have hp : p.Prime := (h.valid.1 _ (.head _)).1
  refine ⟨h.valid.tail, Nat.mul_pos h.pos (pow_pos hp.pos _), ?_, ?_⟩
  · rw [mul_assoc]
    exact h.cap
  · obtain ⟨e, he, eq⟩ := h.tiny
    exact ⟨e, he, by rw [mul_assoc, mul_assoc b]; exact eq⟩

lemma Live.uncommon {b s : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs) :
    common b s = false := by
  obtain ⟨e, he, eq⟩ := h.tiny
  have hg := Nat.gcd_dvd_left (2 * b) s
  have hg' := Nat.gcd_dvd_right (2 * b) s
  have hd := dvd_mul_of_dvd_left hg' (sumF xs)
  rw [eq, ← Nat.mul_assoc] at hd
  have he' := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hg (valF xs))).mpr hd
  simp only [common, Bool.not_eq_false', List.any_eq_true, beq_iff_eq]
  exact ⟨e, he, Nat.mod_eq_zero_of_dvd he'⟩

lemma Live.accept {b s : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs) :
    reject b s = false := by
  obtain ⟨e, he, eq⟩ := h.tiny
  let g := Nat.gcd (2 * b) s
  let w := coeff s 100 s (2 * b) 0 1 true
  have hg : g ∣ 2 * b := Nat.gcd_dvd_left _ _
  have hg' : g ∣ s := Nat.gcd_dvd_right _ _
  have hd := dvd_mul_of_dvd_left hg' (sumF xs)
  rw [eq, ← Nat.mul_assoc] at hd
  have he' : g ∣ e := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hg (valF xs))).mpr hd
  apply Bool.eq_false_iff.mpr
  intro hr
  simp only [reject, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hr
  have hm : 2 * b * w + g ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero hr.1)
  have hn : 2 * b * valF xs + e ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr
    ⟨sumF xs, by rw [Nat.mul_assoc]; exact eq.symm⟩
  have hc : w * e ≡ g * valF xs [MOD s] := by
    have hh := (hn.mul_left w).trans (by simpa using (hm.mul_right (valF xs)).symm :
      w * 0 ≡ (2 * b * w + g) * valF xs [MOD s])
    rw [mul_add, add_mul, show w * (2 * b * valF xs) = 2 * b * w * valF xs by ac_rfl] at hh
    exact Nat.ModEq.add_left_cancel' _ hh
  have hl : w * e % s ≤ g * valF xs := le_trans hc.le (Nat.mod_le _ _)
  have ht : outside b s g w e = true := hr.2 e he
  simp only [outside, Nat.mod_eq_zero_of_dvd he', bne_self_eq_false, Bool.false_or,
    decide_eq_true_eq] at ht
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left s (Nat.mul_pos (by decide) h.pos)
  have hb := ht.trans (Nat.mul_le_mul_left b hl)
  rw [mul_left_comm b g, mul_comm (10^21)] at hb
  exact (Nat.mul_lt_mul_of_pos_left h.cap hg0).not_ge hb

lemma Live.def {b s p i : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s ((p, i) :: xs)) (hb : 10 ≤ b) :
    s < 2 * b := by
  obtain ⟨e, he, eq⟩ := h.tiny
  have he' : e ≤ 18 := by simp [holes] at he; omega
  have hi : 0 < i := (h.valid.1 _ (.head _)).2
  have hpos : 1 ≤ valF xs :=
    le_trans (List.prod_pos (fun z hz => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
      exact (h.valid.tail.1 a ha).1.pos)) h.valid.tail.min
  have hh : p ^ i + 1 ≤ geom p i := by
    obtain _ | i := i
    · omega
    rw [geom_step, pow_succ]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (geom_lb _ _)) _
  have hs : valF ((p, i) :: xs) + 1 ≤ sumF ((p, i) :: xs) := by
    rw [valF, sumF]
    have := Nat.mul_le_mul hh (sumF_lb xs)
    rw [add_mul, one_mul] at this
    omega
  by_contra! hle
  have hh' := Nat.mul_le_mul hle hs
  rw [eq, mul_add, mul_one, mul_assoc] at hh'
  omega

lemma Live.nocut {b s p : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs)
    (hp : 2 ≤ p) (lo : ∀ a ∈ xs, p ≤ a.1) : cut b s xs.length p = false := by
  obtain ⟨hv, hs⟩ := h.valid.bounds hp lo
  have h1 := lt_of_le_of_lt (Nat.mul_le_mul_left b hv) h.cap
  obtain ⟨e, he, eq⟩ := h.tiny
  have he' : 0 < e := by simp [holes] at he; omega
  have h2 : 2 * b * (p - 1) ^ xs.length < s * p ^ xs.length := by
    have ht : 2 * b * valF xs < s * sumF xs := by rw [eq, mul_assoc]; omega
    have hp' : 0 < (p - 1) ^ xs.length := pow_pos (by omega) _
    have hl := (Nat.mul_lt_mul_of_pos_right ht hp').trans_le
      (by rw [mul_assoc]; exact Nat.mul_le_mul_left s hs :
        s * sumF xs * (p - 1) ^ xs.length ≤ s * (valF xs * p ^ xs.length))
    rw [mul_right_comm (2 * b), mul_comm (valF xs) (p ^ xs.length), ← mul_assoc s] at hl
    exact lt_of_mul_lt_mul_right hl (Nat.zero_le _)
  simp only [cut, decide_eq_false h1.not_ge, decide_eq_false h2.not_ge, Bool.false_or]

lemma powers_extract_from {b s p u e0 i : ℕ} {step : ℕ → ℕ → Bool} (hp : 0 < p)
    (he0 : 1 ≤ e0) (hi : e0 ≤ i) (live : b * p ^ i * u < 10^21)
    (h : powers b s p u step 71 (p ^ (e0 - 1)) (geom p (e0 - 1)) = true) :
    step (b * p ^ i) (s * geom p i) = true := by
  suffices aux : ∀ fuel done : ℕ, done < i →
      powers b s p u step fuel (p ^ done) (geom p done) = true →
      step (b * p ^ i) (s * geom p i) = true by
    exact aux 71 (e0 - 1) (by omega) h
  intro fuel
  induction fuel with
  | zero => simp [powers]
  | succ k ih =>
    intro d hd ok
    have hh := lt_of_le_of_lt (Nat.mul_le_mul_right u
      (Nat.mul_le_mul_left b (Nat.pow_le_pow_right hp hd))) live
    rw [powers, ← pow_succ, ← geom_step, decide_eq_false hh.not_ge, Bool.false_or,
      Bool.and_eq_true] at ok
    rcases eq_or_lt_of_le (show d + 1 ≤ i from hd) with he | hl
    · exact he ▸ ok.1
    · exact ih _ hl ok.2

lemma powers_extract {b s p u i : ℕ} {step : ℕ → ℕ → Bool} (hp : 0 < p)
    (hi : 0 < i) (live : b * p ^ i * u < 10^21)
    (h : powers b s p u step 71 1 1 = true) :
    step (b * p ^ i) (s * geom p i) = true :=
  powers_extract_from hp (e0 := 1) le_rfl hi live (by simpa [geom] using h)

structure Atlas (lo sentinel : ℕ) (ps : List ℕ) : Prop where
  le_sentinel : lo ≤ sentinel
  complete : ∀ p : ℕ, p.Prime → lo ≤ p → p < sentinel → p ∈ ps
  sorted : ps.Pairwise (· < ·)
  bounds : ∀ p ∈ ps, lo ≤ p ∧ p < sentinel

theorem Atlas.tail {lo sentinel x : ℕ} {ps : List ℕ} (h : Atlas lo sentinel (x :: ps)) :
    Atlas (x + 1) sentinel ps := by
  refine ⟨(h.bounds x (by simp)).2, ?_, (List.pairwise_cons.mp h.sorted).2, ?_⟩
  · intro q hq hlt hhi
    have hx := (h.bounds x (by simp)).1
    rcases List.mem_cons.mp (h.complete q hq (by omega) hhi) with eq | mem
    · omega
    · exact mem
  · intro y hy
    exact ⟨(List.pairwise_cons.mp h.sorted).1 y hy,
      (h.bounds y (List.mem_cons_of_mem _ hy)).2⟩

theorem Atlas.head_le {lo sentinel q : ℕ} {ps : List ℕ} (h : Atlas lo sentinel ps)
    (prime : q.Prime) (low : lo ≤ q) : ps.headD sentinel ≤ q := by
  by_cases high : sentinel ≤ q
  · cases ps with
    | nil => exact high
    | cons x ps => exact le_trans (h.bounds x (by simp)).2.le high
  · have mem := h.complete q prime low (by omega)
    cases ps with
    | nil => simp at mem
    | cons x ps =>
      rcases List.mem_cons.mp mem with rfl | mem
      · exact le_rfl
      · exact ((List.pairwise_cons.mp h.sorted).1 _ mem).le

def sieve (a : ℕ) := (List.range' a (2600 - a)).filter fun n => n.gcd factor40 == 1

lemma sieve_sound {a : ℕ} (ha : 41 ≤ a) (hh : a ≤ 2600) : Atlas a 2600 (sieve a) := by
  refine ⟨hh, ?_, ?_, ?_⟩
  · intro p hp hl ht
    apply List.mem_filter.mpr
    refine ⟨List.mem_range'_1.mpr ⟨hl, by omega⟩, ?_⟩
    rw [beq_iff_eq, show factor40 = Nat.factorial 40 by decide +kernel]
    exact hp.coprime_iff_not_dvd.mpr (fun hd => by have := hp.dvd_factorial.mp hd; omega)
  · exact (List.pairwise_lt_range' 1 (by decide)).filter _
  · intro p hp
    obtain ⟨hl, ht⟩ := List.mem_range'_1.mp (List.mem_filter.mp hp).1
    exact ⟨hl, by omega⟩

lemma scan_extract {b s p i r lo : ℕ} {xs : List (ℕ × ℕ)} {ps : List ℕ}
    (h : Live b s ((p, i) :: xs)) (hlen : xs.length = r) (ha : Atlas lo 2600 ps)
    (hl : lo ≤ p) (hlo : 2 ≤ lo) {step : ℕ → ℕ → List ℕ → Bool}
    (hscan : scan b s r step ps = true) :
    ∃ qs, Atlas (p + 1) 2600 qs ∧ step (b * p ^ i) (s * geom p i) qs = true := by
  have hp : p.Prime := (h.valid.1 _ (.head _)).1
  have hi : 0 < i := (h.valid.1 _ (.head _)).2
  have hmin : ∀ a ∈ xs, p ≤ a.1 := fun a ha => Nat.le_trans (Nat.le_succ p) (h.valid.lo a ha)
  subst r
  induction ps generalizing lo with
  | nil =>
    have hh : 2600 ≤ p := ha.head_le hp hl
    have hc := h.nocut (by decide : 2 ≤ 2600) (by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hh
      · exact hh.trans (hmin _ hm))
    rw [List.length_cons] at hc
    rw [scan, hc] at hscan
    contradiction
  | cons q qs ih =>
    have hh : q ≤ p := ha.head_le hp hl
    have hq := (ha.bounds q (.head _)).1
    have hc := h.nocut (hlo.trans hq) (by
      intro a hm
      rcases List.mem_cons.mp hm with rfl | hm
      · exact hh
      · exact hh.trans (hmin _ hm))
    rw [List.length_cons] at hc
    rw [scan, hc, Bool.false_or, Bool.and_eq_true] at hscan
    rcases eq_or_lt_of_le hh with eq | ht
    · subst q
      have hcap := h.tail.cap
      have hlow := (h.valid.tail.bounds hp.two_le hmin).1
      exact ⟨qs, ha.tail, powers_extract hp.pos hi
        (lt_of_le_of_lt (Nat.mul_le_mul_left _ hlow) hcap) hscan.1⟩
    · exact ih ha.tail ht (by omega) hscan.2

lemma run_sound {r b s lo : ℕ} {xs : List (ℕ × ℕ)} {ps : List ℕ}
    (h : Live b s xs) (hb : 10 ≤ b) (hlen : xs.length = r) (ha : Atlas lo 2600 ps)
    (hlo : 2 ≤ lo) (hl : ∀ a ∈ xs, lo ≤ a.1) (hr : run r b s ps = true) : False := by
  induction r generalizing b s lo xs ps with
  | zero => simp [run] at hr
  | succ r ih =>
    obtain _ | ⟨⟨p, i⟩, xs⟩ := xs
    · simp at hlen
    have hp : p.Prime := (h.valid.1 _ (.head _)).1
    have hh := h.def hb
    rw [run, decide_eq_false hh.not_ge, h.uncommon, h.accept] at hr
    simp only [Bool.and_false, Bool.false_or] at hr
    obtain ⟨qs, hat, hgo⟩ := scan_extract h (by simpa using hlen : xs.length = r) ha
      (hl _ (.head _)) hlo hr
    exact ih h.tail (hb.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos i)))
      (by simpa using hlen) hat (by have := hp.two_le; omega) h.valid.lo hgo

lemma valF_append (xs ys : List (ℕ × ℕ)) :
    valF (xs ++ ys) = valF xs * valF ys := by
  simp only [valF_map, List.map_append, List.prod_append]

lemma Valid.left {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid xs :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), (List.pairwise_append.mp h.2).1⟩

lemma Valid.right {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid ys :=
  ⟨fun a ha => h.1 a (List.mem_append_right _ ha), (List.pairwise_append.mp h.2).2.1⟩

lemma Valid.fresh {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) (a : ℕ × ℕ) (ha : a ∈ ys) :
    ¬ a.1 ∣ valF xs := by
  have hp := (h.right.1 _ ha).1
  apply hp.coprime_iff_not_dvd.mp
  rw [valF_map]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro t ht
  obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp ht
  have hq' : q.Prime := (h.left.1 _ hq).1
  have hlt : q < a.1 := (List.pairwise_append.mp h.2).2.2 _ hq _ ha
  exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
    hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd).symm)).pow_right f

def SlotFit (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) : Prop :=
  x.1.Prime ∧ s.1 = x.1 ∧ 1 ≤ s.2.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)

lemma specs_prod_le_valF {specs : List (ℕ × ℕ × Bool)} {xs : List (ℕ × ℕ)}
    (hfit : List.Forall₂ SlotFit specs xs) :
    (specs.map fun (p, e, _) => p ^ e).prod ≤ valF xs := by
  induction hfit with
  | nil => simp [valF]
  | @cons s x qs xs' hx _ ih =>
    obtain ⟨q, e0, ex⟩ := s
    obtain ⟨p, i⟩ := x
    obtain ⟨hp, heq, _, hle, _⟩ := hx
    dsimp only at hp heq hle
    subst p
    simp only [List.map_cons, List.prod_cons, valF]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right hp.pos hle) ih

lemma fixedSpec_sound {r minLo b s : ℕ} {ps : List ℕ} {specs : List (ℕ × ℕ × Bool)} {xs ys : List (ℕ × ℕ)}
    (hfit : List.Forall₂ SlotFit specs xs)
    (h : Live b s (xs ++ ys))
    (hb : 10 ≤ b * valF xs)
    (ha : Atlas minLo 2600 ps) (hlo : 2 ≤ minLo) (hlen : ys.length = r)
    (hl : ∀ a ∈ ys, minLo ≤ a.1)
    (hr : fixedSpec r minLo ps specs b s = true) : False := by
  induction hfit generalizing b s with
  | nil =>
    simp only [List.nil_append] at h
    simp only [valF, mul_one] at hb
    simp only [fixedSpec] at hr
    exact run_sound h hb hlen ha hlo hl hr
  | @cons s0 x0 qs xs' hx hrest ih =>
    obtain ⟨q, e0, ex⟩ := s0
    obtain ⟨p, i⟩ := x0
    obtain ⟨hp, heq, he0, hi, hex⟩ := hx
    dsimp only at hp heq he0 hi hex
    subst p
    rw [List.cons_append] at h
    have hb' : 10 ≤ b * q ^ i * valF xs' := by
      simpa only [valF, mul_assoc] using hb
    cases ex with
    | true =>
      have hi_eq : e0 = i := hex rfl
      subst i
      simp only [fixedSpec, ↓reduceIte] at hr
      exact ih h.tail hb' hr
    | false =>
      simp only [fixedSpec, Bool.false_eq_true, ↓reduceIte] at hr
      have hspecs_le : (qs.map fun (p, e, _) => p ^ e).prod ≤ valF xs' :=
        specs_prod_le_valF hrest
      have hys_le : minLo ^ r ≤ valF ys := by
        rw [← hlen]
        exact (h.tail.valid.right.bounds hlo hl).1
      have hlow : (qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r ≤ valF (xs' ++ ys) := by
        rw [valF_append]
        exact Nat.mul_le_mul hspecs_le hys_le
      have hcap : b * q ^ i * ((qs.map fun (p, e, _) => p ^ e).prod * minLo ^ r) < 10^21 :=
        lt_of_le_of_lt (Nat.mul_le_mul_left (b * q ^ i) hlow) h.tail.cap
      have hh := powers_extract_from hp.pos he0 hi hcap hr
      exact ih h.tail hb' hh

lemma room {n p k : ℕ} (hn : 1284381 ≤ n) (hp : 40 ≤ p)
    (floor : 131000000000000 ≤ n * 40 ^ (k + 1)) (bound : n * p ^ (k + 1) < 10^21) :
    32 * p + 100 ≤ n := by
  by_cases hk : k < 3
  · interval_cases k
    · norm_num at floor bound
      by_contra! h
      have hn' : 3275000000000 ≤ n := by omega
      have hp' : 102343749996 ≤ p := by omega
      have := Nat.mul_le_mul hn' hp'
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 81875000000 ≤ n := by omega
      have hp' : 2558593746 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 2)
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 2046875000 ≤ n := by omega
      have hp' : 63964840 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 3)
      omega
  · have hh := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 4 ≤ k + 1)
    by_contra! h
    have ht : 40133 ≤ p := by omega
    have := Nat.mul_le_mul hn ((Nat.pow_le_pow_left ht 4).trans hh)
    omega

lemma Strong.grow {n : ℕ} {xs : List (ℕ × ℕ)} (h : Strong n)
    (hv : Valid xs) (hl : ∀ a ∈ xs, 40 ≤ a.1)
    (hf : ∀ a ∈ xs, ¬ a.1 ∣ n) (hn : 1284381 ≤ n)
    (floor : 131000000000000 ≤ n * 40 ^ xs.length) (bound : n * valF xs < 10^21) :
    Strong (n * valF xs) := by
  induction xs generalizing n with
  | nil => simpa [valF]
  | cons a xs ih =>
    obtain ⟨p, i⟩ := a
    have hp : p.Prime := (hv.1 _ (.head _)).1
    have hi : 1 ≤ i := (hv.1 _ (.head _)).2
    have hp40 : 40 ≤ p := hl _ (.head _)
    have hmin : ∀ a ∈ (p, i) :: xs, p ≤ a.1 := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      · exact Nat.le_of_lt (hv.lo _ hb)
    have hroom := room hn hp40 floor (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (hv.bounds hp.two_le hmin).1) bound)
    have hpow : 40 ≤ p ^ i := hp40.trans (by simpa using (Nat.pow_le_pow_right hp.pos hi))
    rw [valF, ← mul_assoc] at bound ⊢
    refine ih (h.power hp (hf _ (.head _)) hroom) hv.tail
      (fun a ha => hl a (.tail _ ha)) ?_ (hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))) ?_ bound
    · intro a ha hd
      have ha' := (hv.tail.1 a ha).1
      rcases ha'.dvd_mul.mp hd with hd | hd
      · exact hf a (.tail _ ha) hd
      · have he := (Nat.prime_dvd_prime_iff_eq ha' hp).mp (ha'.dvd_of_dvd_pow hd)
        exact (Nat.ne_of_lt (hv.lo _ ha)) he.symm
    · rw [List.length_cons, pow_succ', ← mul_assoc] at floor
      exact floor.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hpow))

lemma small_budget {q : ℕ} (hq : q ∈ [7, 19, 29]) :
    ∃ u, u ∣ (34713 : ℕ) ∧ ¬ q ∣ u ∧ 32 * q + 100 ≤ u := by
  refine ⟨34713 / q, ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl <;> decide

lemma core {b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Strong (9 * (7 ^ b * (19 ^ c * 29 ^ d))) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show 9 * (7 ^ (b' + 1) * (19 ^ (c' + 1) * 29 ^ (d' + 1))) =
    34713 * (7 ^ b' * (19 ^ c' * 29 ^ d')) by ring]
  apply base_strong.times (by positivity)
  intro q hq hdiv
  apply small_budget
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [hq.dvd_mul, hq.dvd_mul] at hdiv
  rcases hdiv with h | h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h))
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 19)).mp (hq.dvd_of_dvd_pow h)))
  · exact .inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 29)).mp (hq.dvd_of_dvd_pow h)))

lemma Strong.small {n : ℕ} (h : Strong n) (hd : 34713 ∣ n) (hw : n.Weird) :
    (sigma 1 n - 2 * n) ∈ holes := by
  rw [sigma_one_apply]
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  have hn := h.1
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  have ht := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  by_cases hh : 19 ≤ e
  · obtain ⟨t, hsub, he⟩ := h.2.2 e hh (by unfold e; omega)
    exact (hw.2 (pseudoperfect_of_excess_subset hw.1 hsub he)).elim
  by_contra hbad
  have hok : (subsetBits seed).testBit e = true := by
    have table : ∀ x : Fin 19, x.val ∉ holes → (subsetBits seed).testBit x.val = true := by
      decide +kernel
    exact table ⟨e, by omega⟩ hbad
  obtain ⟨t, hsub, he⟩ := testBit_subsetBits (by decide : seed.Nodup) hok
  apply hw.2
  apply pseudoperfect_of_excess_subset hw.1 _ he
  intro x hx
  have hx' := List.mem_toFinset.mp (hsub hx)
  obtain ⟨hx1, hx2⟩ := (show ∀ x ∈ seed, x ∣ 34713 ∧ x < 34713 by decide) x hx'
  exact Nat.mem_properDivisors.mpr ⟨hx1.trans hd, hx2.trans_le hn⟩

lemma tail_data {ys : List (ℕ × ℕ)} {lo : ℕ}
    (h : ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo) : ∀ a ∈ ys, lo ≤ a.1 ∧ 0 < a.2 := by
  induction ys generalizing lo with
  | nil => simp
  | cons a ys ih =>
    rw [List.foldr_cons] at h
    obtain ⟨hl, -, -, -, he, ht⟩ := h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hl, he⟩
    · obtain ⟨h1, h2⟩ := ih ht _ hb
      exact ⟨by omega, h2⟩

def pre4 (b c d : ℕ) : List (ℕ × ℕ) := [(3, 2), (7, b), (19, c), (29, d)]

lemma pre4_dvd {b c d : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    34713 ∣ valF (pre4 b c d) := by
  simp only [pre4, valF, mul_one]
  rw [show (34713 : ℕ) = 3^2 * (7^1 * (19^1 * 29^1)) by decide]
  exact Nat.mul_dvd_mul (dvd_refl _)
    (Nat.mul_dvd_mul (pow_dvd_pow 7 hb)
      (Nat.mul_dvd_mul (pow_dvd_pow 19 hc) (pow_dvd_pow 29 hd)))

lemma live_of_pre5 {b c d q2 i : ℕ} {ys : List (ℕ × ℕ)}
    (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hq2_lo : 37 ≤ q2) (hq2_hi : q2 ≤ 43) (hi : 1 ≤ i)
    (hlen : ys.length = 5) (hl : ∀ x ∈ ys, 40 ≤ x.1)
    (hv : Valid ((pre4 b c d ++ [(q2, i)]) ++ ys))
    (hcap : valF ((pre4 b c d ++ [(q2, i)]) ++ ys) < 10^21)
    (hw : (valF ((pre4 b c d ++ [(q2, i)]) ++ ys)).Weird) :
    Live 1 1 ((pre4 b c d ++ [(q2, i)]) ++ ys) := by
  have hstrong0 : Strong (valF (pre4 b c d)) := by
    simp only [pre4, valF, mul_one]
    exact core hb hc hd
  have hdvd0 := pre4_dvd hb hc hd
  have hq2_prime : q2.Prime := (hv.left.right.1 (q2, i) (.head _)).1
  have hn0 : 34713 ≤ valF (pre4 b c d) := hstrong0.1
  have hs1 : Strong (valF (pre4 b c d ++ [(q2, i)])) := by
    rw [valF_append, valF, valF, mul_one]
    exact hstrong0.power hq2_prime (hv.left.fresh _ (.head _)) (by omega)
  have hn1 : 1284381 ≤ valF (pre4 b c d ++ [(q2, i)]) := by
    rw [valF_append, valF, valF, mul_one]
    have hpow : 37 ≤ q2 ^ i := hq2_lo.trans (by simpa using Nat.pow_le_pow_right hq2_prime.pos hi)
    exact le_trans (by decide : 1284381 ≤ 34713 * 37) (Nat.mul_le_mul hn0 hpow)
  have hfloor : 131000000000000 ≤ valF (pre4 b c d ++ [(q2, i)]) * 40 ^ ys.length := by
    rw [hlen]
    exact le_trans (by decide : 131000000000000 ≤ 1284381 * 40^5)
      (Nat.mul_le_mul_right _ hn1)
  have hstrong : Strong (valF ((pre4 b c d ++ [(q2, i)]) ++ ys)) := by
    rw [valF_append] at hcap ⊢
    exact hs1.grow hv.right hl hv.fresh hn1 hfloor hcap
  have hsmall : (sigma 1 (valF ((pre4 b c d ++ [(q2, i)]) ++ ys)) -
      2 * valF ((pre4 b c d ++ [(q2, i)]) ++ ys)) ∈ holes := by
    apply hstrong.small _ hw
    rw [valF_append, valF_append]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd0 _) _
  have he : 2 * valF ((pre4 b c d ++ [(q2, i)]) ++ ys) <
      sigma 1 (valF ((pre4 b c d ++ [(q2, i)]) ++ ys)) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  refine ⟨hv, by decide, by simpa using hcap,
    sigma 1 (valF ((pre4 b c d ++ [(q2, i)]) ++ ys)) -
      2 * valF ((pre4 b c d ++ [(q2, i)]) ++ ys), hsmall, ?_⟩
  rw [one_mul, one_mul, ← hv.sigma]
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma table41 : Atlas 41 2600 list41 := by
  rw [show list41 = sieve 41 by decide +kernel]
  exact sieve_sound (by decide) (by decide)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
lemma table59 : Atlas 59 2600 list59 := by
  rw [show list59 = sieve 59 by decide +kernel]
  exact sieve_sound (by decide) (by decide)

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma checked37 :
    fixedSpec 5 41 list41 [(3, 2, true), (7, 1, false), (19, 1, false), (29, 1, false), (37, 1, false)] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma checked43_53 :
    fixedSpec 4 59 list59 [(3, 2, true), (7, 1, false), (19, 1, false), (29, 1, false), (43, 1, false), (53, 1, false)] 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 30000000 in
set_option maxRecDepth 8192 in
lemma checked43_7eq1 :
    fixedSpec 5 59 list59 [(3, 2, true), (7, 1, true), (19, 1, false), (29, 1, false), (43, 1, false)] 1 1 = true := by
  decide +kernel

end Odd470Step19_29

open Odd470Step19_29

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H1]
  intro ⟨_, h31, h29_31, h29_41, h29_ge45, h29_43_47, h29_43_7sq⟩ xs ys ⟨hslots, hys, hlen⟩ hpair
  rcases ys with _ | ⟨y1, ys1⟩
  · simp at hlen
  simp only [List.foldr_cons] at hys
  obtain ⟨hy1_lo, hy1_gt2, hy1_prime, hy1_odd, hy1_pos, hys1⟩ := hys
  by_cases hy1_31 : 31 ≤ y1.1
  · exact h31 xs (y1 :: ys1) ⟨hslots, ⟨hy1_31, hy1_gt2, hy1_prime, hy1_odd, hy1_pos, hys1⟩, hlen⟩ hpair
  have hy1_eq : y1.1 = 29 := by
    have h25 : y1.1 ≠ 25 := fun h => (by decide : ¬ Nat.Prime 25) (h ▸ hy1_prime)
    have h26 : y1.1 ≠ 26 := fun h => (by decide : ¬ Nat.Prime 26) (h ▸ hy1_prime)
    have h27 : y1.1 ≠ 27 := fun h => (by decide : ¬ Nat.Prime 27) (h ▸ hy1_prime)
    have h28 : y1.1 ≠ 28 := fun h => (by decide : ¬ Nat.Prime 28) (h ▸ hy1_prime)
    have h30 : y1.1 ≠ 30 := fun h => (by decide : ¬ Nat.Prime 30) (h ▸ hy1_prime)
    omega
  have hlen1 : ys1.length = 6 := Nat.succ.inj hlen
  rcases ys1 with _ | ⟨y2, ys2⟩
  · simp at hlen1
  rw [hy1_eq] at hys1
  simp only [List.foldr_cons] at hys1
  obtain ⟨hy2_lo, hy2_gt2, hy2_prime, hy2_odd, hy2_pos, hys2⟩ := hys1
  have hlen2 : ys2.length = 5 := Nat.succ.inj hlen1
  by_cases hy2_45 : 45 ≤ y2.1
  · have hstep := h29_ge45 (xs ++ [y1]) (y2 :: ys2)
    have happ : (xs ++ [y1]) ++ y2 :: ys2 = xs ++ y1 :: y2 :: ys2 := by simp [List.append_assoc]
    rw [happ] at hstep
    refine hstep ⟨?_, ⟨hy2_45, hy2_gt2, hy2_prime, hy2_odd, hy2_pos, hys2⟩, hlen1⟩ hpair
    rcases hslots with _ | ⟨h3, _ | ⟨h7, _ | ⟨h19, hnil⟩⟩⟩
    cases hnil
    exact .cons h3 (.cons h7 (.cons h19
      (.cons ⟨hy1_prime, hy1_eq.symm, hy1_pos, fun h => by cases h⟩ .nil)))
  by_cases hy2_31 : y2.1 = 31
  · have hstep := h29_31 (xs ++ [y1, y2]) ys2
    have happ : (xs ++ [y1, y2]) ++ ys2 = xs ++ y1 :: y2 :: ys2 := by simp [List.append_assoc]
    rw [happ] at hstep
    rw [hy2_31] at hys2
    refine hstep ⟨?_, hys2, hlen2⟩ hpair
    rcases hslots with _ | ⟨h3, _ | ⟨h7, _ | ⟨h19, hnil⟩⟩⟩
    cases hnil
    exact .cons h3 (.cons h7 (.cons h19
      (.cons ⟨hy1_prime, hy1_eq.symm, hy1_pos, fun h => by cases h⟩
        (.cons ⟨hy2_prime, hy2_31.symm, hy2_pos, fun h => by cases h⟩ .nil))))
  by_cases hy2_41 : y2.1 = 41
  · have hstep := h29_41 (xs ++ [y1, y2]) ys2
    have happ : (xs ++ [y1, y2]) ++ ys2 = xs ++ y1 :: y2 :: ys2 := by simp [List.append_assoc]
    rw [happ] at hstep
    rw [hy2_41] at hys2
    refine hstep ⟨?_, hys2, hlen2⟩ hpair
    rcases hslots with _ | ⟨h3, _ | ⟨h7, _ | ⟨h19, hnil⟩⟩⟩
    cases hnil
    exact .cons h3 (.cons h7 (.cons h19
      (.cons ⟨hy1_prime, hy1_eq.symm, hy1_pos, fun h => by cases h⟩
        (.cons ⟨hy2_prime, hy2_41.symm, hy2_pos, fun h => by cases h⟩ .nil))))
  have hy2_37_or_43 : y2.1 = 37 ∨ y2.1 = 43 := by
    have h32 : y2.1 ≠ 32 := fun h => (by decide : ¬ Nat.Prime 32) (h ▸ hy2_prime)
    have h33 : y2.1 ≠ 33 := fun h => (by decide : ¬ Nat.Prime 33) (h ▸ hy2_prime)
    have h34 : y2.1 ≠ 34 := fun h => (by decide : ¬ Nat.Prime 34) (h ▸ hy2_prime)
    have h35 : y2.1 ≠ 35 := fun h => (by decide : ¬ Nat.Prime 35) (h ▸ hy2_prime)
    have h36 : y2.1 ≠ 36 := fun h => (by decide : ¬ Nat.Prime 36) (h ▸ hy2_prime)
    have h38 : y2.1 ≠ 38 := fun h => (by decide : ¬ Nat.Prime 38) (h ▸ hy2_prime)
    have h39 : y2.1 ≠ 39 := fun h => (by decide : ¬ Nat.Prime 39) (h ▸ hy2_prime)
    have h40 : y2.1 ≠ 40 := fun h => (by decide : ¬ Nat.Prime 40) (h ▸ hy2_prime)
    have h42 : y2.1 ≠ 42 := fun h => (by decide : ¬ Nat.Prime 42) (h ▸ hy2_prime)
    have h44 : y2.1 ≠ 44 := fun h => (by decide : ¬ Nat.Prime 44) (h ▸ hy2_prime)
    omega
  rcases hy2_37_or_43 with hy2_37 | hy2_43
  · -- Sub-branch 1: y2.1 = 37
    rcases xs with _ | ⟨⟨p0, a⟩, _ | ⟨⟨p1, b⟩, _ | ⟨⟨p2, c⟩, _ | ⟨x4, xt⟩⟩⟩⟩ <;> simp at hslots
    obtain ⟨⟨hp0, rfl, _, rfl⟩, ⟨hp1, rfl, hb⟩, ⟨hp2, rfl, hc⟩⟩ := hslots
    obtain ⟨p3, d⟩ := y1
    dsimp only at hy1_eq hy1_prime hy1_pos
    subst p3
    obtain ⟨q2, i⟩ := y2
    dsimp only at hy2_37 hy2_prime hy2_pos hys2
    subst q2
    intro hcap hw _
    have hfs_eq : ([(3, 2), (7, b), (19, c)] : List (ℕ × ℕ)) ++ (29, d) :: (37, i) :: ys2 =
        (pre4 b c d ++ [(37, i)]) ++ ys2 := rfl
    have hv : Valid ((pre4 b c d ++ [(37, i)]) ++ ys2) := by
      rw [← hfs_eq]
      refine ⟨fun x hx => ⟨hpair.1 x hx, ?_⟩, hpair.2⟩
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
      rcases hx with (rfl | rfl | rfl) | rfl | rfl | hx
      · decide
      · omega
      · omega
      · exact hy1_pos
      · exact hy2_pos
      · exact (tail_data hys2 _ hx).2
    have hl41 : ∀ x ∈ ys2, 41 ≤ x.1 := by
      intro x hx
      have hx39 := (tail_data hys2 _ hx).1
      have hxp : x.1.Prime := (hv.right.1 x hx).1
      have h39' : x.1 ≠ 39 := fun h => (by decide : ¬ Nat.Prime 39) (h ▸ hxp)
      have h40' : x.1 ≠ 40 := fun h => (by decide : ¬ Nat.Prime 40) (h ▸ hxp)
      omega
    have hl40 : ∀ x ∈ ys2, 40 ≤ x.1 := fun x hx => le_trans (by decide) (hl41 x hx)
    have hn_eq : ((([(3, 2), (7, b), (19, c)] : List (ℕ × ℕ)) ++ (29, d) :: (37, i) :: ys2).map fun ((p, e) : ℕ × ℕ) => p ^ e).prod =
        valF ((pre4 b c d ++ [(37, i)]) ++ ys2) := by
      rw [hfs_eq, ← valF_map]
    rw [hn_eq] at hcap hw
    have hlive : Live 1 1 ((pre4 b c d ++ [(37, i)]) ++ ys2) :=
      live_of_pre5 hb hc hy1_pos le_rfl (by decide) hy2_pos hlen2 hl40 hv hcap hw
    have hfit : List.Forall₂ SlotFit
        [(3, 2, true), (7, 1, false), (19, 1, false), (29, 1, false), (37, 1, false)]
        (pre4 b c d ++ [(37, i)]) :=
      .cons ⟨hp0, rfl, by decide, by decide, fun _ => rfl⟩
        (.cons ⟨hp1, rfl, by decide, hb, fun h => by cases h⟩
          (.cons ⟨hp2, rfl, by decide, hc, fun h => by cases h⟩
            (.cons ⟨hy1_prime, rfl, by decide, hy1_pos, fun h => by cases h⟩
              (.cons ⟨hy2_prime, rfl, by decide, hy2_pos, fun h => by cases h⟩ .nil))))
    have hb10 : 10 ≤ 1 * valF (pre4 b c d ++ [(37, i)]) := by
      have hmin := specs_prod_le_valF hfit
      exact le_trans (by decide : 10 ≤ ([(3, 2, true), (7, 1, false), (19, 1, false), (29, 1, false), (37, 1, false)].map fun (p, e, _) => p ^ e).prod) (by simpa using hmin)
    exact fixedSpec_sound hfit hlive hb10 table41 (by decide) hlen2 hl41 checked37
  · -- y2.1 = 43: unpack ys2 = y3 :: ys3
    rcases ys2 with _ | ⟨y3, ys3⟩
    · simp at hlen2
    rw [hy2_43] at hys2
    simp only [List.foldr_cons] at hys2
    obtain ⟨hy3_lo, hy3_gt2, hy3_prime, hy3_odd, hy3_pos, hys3⟩ := hys2
    have hlen3 : ys3.length = 4 := Nat.succ.inj hlen2
    by_cases hy3_47 : y3.1 = 47
    · have hstep := h29_43_47 (xs ++ [y1, y2, y3]) ys3
      have happ : (xs ++ [y1, y2, y3]) ++ ys3 = xs ++ y1 :: y2 :: y3 :: ys3 := by simp [List.append_assoc]
      rw [happ] at hstep
      rw [hy3_47] at hys3
      refine hstep ⟨?_, hys3, hlen3⟩ hpair
      rcases hslots with _ | ⟨h3, _ | ⟨h7, _ | ⟨h19, hnil⟩⟩⟩
      cases hnil
      exact .cons h3 (.cons h7 (.cons h19
        (.cons ⟨hy1_prime, hy1_eq.symm, hy1_pos, fun h => by cases h⟩
          (.cons ⟨hy2_prime, hy2_43.symm, hy2_pos, fun h => by cases h⟩
            (.cons ⟨hy3_prime, hy3_47.symm, hy3_pos, fun h => by cases h⟩ .nil)))))
    by_cases hy3_55 : 55 ≤ y3.1
    · -- Either b >= 2 (premise 7) or b = 1 (Sub-branch 3)
      rcases xs with _ | ⟨⟨p0, a⟩, _ | ⟨⟨p1, b⟩, _ | ⟨⟨p2, c⟩, _ | ⟨x4, xt⟩⟩⟩⟩ <;> simp at hslots
      obtain ⟨⟨hp0, rfl, _, rfl⟩, ⟨hp1, rfl, hb⟩, ⟨hp2, rfl, hc⟩⟩ := hslots
      by_cases hb2 : 2 ≤ b
      · have hstep := h29_43_7sq ([(3, 2), (7, b), (19, c)] ++ [y1, y2]) (y3 :: ys3)
        have happ : (([(3, 2), (7, b), (19, c)] : List (ℕ × ℕ)) ++ [y1, y2]) ++ y3 :: ys3 =
            [(3, 2), (7, b), (19, c)] ++ y1 :: y2 :: y3 :: ys3 := rfl
        rw [happ] at hstep
        refine hstep ⟨?_, ⟨hy3_55, hy3_gt2, hy3_prime, hy3_odd, hy3_pos, hys3⟩, hlen2⟩ hpair
        exact .cons ⟨hp0, rfl, by decide, fun _ => rfl⟩
          (.cons ⟨hp1, rfl, hb2, fun h => by cases h⟩
            (.cons ⟨hp2, rfl, hc, fun h => by cases h⟩
              (.cons ⟨hy1_prime, hy1_eq.symm, hy1_pos, fun h => by cases h⟩
                (.cons ⟨hy2_prime, hy2_43.symm, hy2_pos, fun h => by cases h⟩ .nil))))
      · -- Sub-branch 3: b = 1, y2.1 = 43, y3.1 >= 55 (hence >= 59)
        have hb_eq1 : b = 1 := by omega
        subst hb_eq1
        obtain ⟨p3, d⟩ := y1
        dsimp only at hy1_eq hy1_prime hy1_pos
        subst p3
        obtain ⟨q2, i⟩ := y2
        dsimp only at hy2_43 hy2_prime hy2_pos
        subst q2
        intro hcap hw _
        let tail5 : List (ℕ × ℕ) := y3 :: ys3
        have hfs_eq : ([(3, 2), (7, 1), (19, c)] : List (ℕ × ℕ)) ++ (29, d) :: (43, i) :: tail5 =
            (pre4 1 c d ++ [(43, i)]) ++ tail5 := rfl
        have hv : Valid ((pre4 1 c d ++ [(43, i)]) ++ tail5) := by
          rw [← hfs_eq]
          refine ⟨fun x hx => ⟨hpair.1 x hx, ?_⟩, hpair.2⟩
          simp only [tail5, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
          rcases hx with (rfl | rfl | rfl) | rfl | rfl | rfl | hx
          · decide
          · decide
          · omega
          · exact hy1_pos
          · exact hy2_pos
          · exact hy3_pos
          · exact (tail_data hys3 _ hx).2
        have hl59 : ∀ x ∈ tail5, 59 ≤ x.1 := by
          intro x hx
          have hxp : x.1.Prime := (hv.right.1 x hx).1
          have hx55 : 55 ≤ x.1 := by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hy3_55
            · have := (tail_data hys3 _ hx).1
              omega
          have h55 : x.1 ≠ 55 := fun h => (by decide : ¬ Nat.Prime 55) (h ▸ hxp)
          have h56 : x.1 ≠ 56 := fun h => (by decide : ¬ Nat.Prime 56) (h ▸ hxp)
          have h57 : x.1 ≠ 57 := fun h => (by decide : ¬ Nat.Prime 57) (h ▸ hxp)
          have h58 : x.1 ≠ 58 := fun h => (by decide : ¬ Nat.Prime 58) (h ▸ hxp)
          omega
        have hl40 : ∀ x ∈ tail5, 40 ≤ x.1 := fun x hx => le_trans (by decide) (hl59 x hx)
        have hn_eq : ((([(3, 2), (7, 1), (19, c)] : List (ℕ × ℕ)) ++ (29, d) :: (43, i) :: tail5).map fun ((p, e) : ℕ × ℕ) => p ^ e).prod =
            valF ((pre4 1 c d ++ [(43, i)]) ++ tail5) := by
          rw [hfs_eq, ← valF_map]
        rw [hn_eq] at hcap hw
        have hlive : Live 1 1 ((pre4 1 c d ++ [(43, i)]) ++ tail5) :=
          live_of_pre5 le_rfl hc hy1_pos (by decide) le_rfl hy2_pos (by simp [tail5, hlen3]) hl40 hv hcap hw
        have hfit : List.Forall₂ SlotFit
            [(3, 2, true), (7, 1, true), (19, 1, false), (29, 1, false), (43, 1, false)]
            (pre4 1 c d ++ [(43, i)]) :=
          .cons ⟨hp0, rfl, by decide, by decide, fun _ => rfl⟩
            (.cons ⟨hp1, rfl, by decide, by decide, fun _ => rfl⟩
              (.cons ⟨hp2, rfl, by decide, hc, fun h => by cases h⟩
                (.cons ⟨hy1_prime, rfl, by decide, hy1_pos, fun h => by cases h⟩
                  (.cons ⟨hy2_prime, rfl, by decide, hy2_pos, fun h => by cases h⟩ .nil))))
        have hb10 : 10 ≤ 1 * valF (pre4 1 c d ++ [(43, i)]) := by
          have hmin := specs_prod_le_valF hfit
          exact le_trans (by decide : 10 ≤ ([(3, 2, true), (7, 1, true), (19, 1, false), (29, 1, false), (43, 1, false)].map fun (p, e, _) => p ^ e).prod) (by simpa using hmin)
        exact fixedSpec_sound hfit hlive hb10 table59 (by decide) (by simp [tail5, hlen3]) hl59 checked43_7eq1
    · -- Sub-branch 2: 45 <= y3.1 < 55, y3.1 != 47, prime => y3.1 = 53
      have hy3_53 : y3.1 = 53 := by
        have h45 : y3.1 ≠ 45 := fun h => (by decide : ¬ Nat.Prime 45) (h ▸ hy3_prime)
        have h46 : y3.1 ≠ 46 := fun h => (by decide : ¬ Nat.Prime 46) (h ▸ hy3_prime)
        have h48 : y3.1 ≠ 48 := fun h => (by decide : ¬ Nat.Prime 48) (h ▸ hy3_prime)
        have h49 : y3.1 ≠ 49 := fun h => (by decide : ¬ Nat.Prime 49) (h ▸ hy3_prime)
        have h50 : y3.1 ≠ 50 := fun h => (by decide : ¬ Nat.Prime 50) (h ▸ hy3_prime)
        have h51 : y3.1 ≠ 51 := fun h => (by decide : ¬ Nat.Prime 51) (h ▸ hy3_prime)
        have h52 : y3.1 ≠ 52 := fun h => (by decide : ¬ Nat.Prime 52) (h ▸ hy3_prime)
        have h54 : y3.1 ≠ 54 := fun h => (by decide : ¬ Nat.Prime 54) (h ▸ hy3_prime)
        omega
      rcases xs with _ | ⟨⟨p0, a⟩, _ | ⟨⟨p1, b⟩, _ | ⟨⟨p2, c⟩, _ | ⟨x4, xt⟩⟩⟩⟩ <;> simp at hslots
      obtain ⟨⟨hp0, rfl, _, rfl⟩, ⟨hp1, rfl, hb⟩, ⟨hp2, rfl, hc⟩⟩ := hslots
      obtain ⟨p3, d⟩ := y1
      dsimp only at hy1_eq hy1_prime hy1_pos
      subst p3
      obtain ⟨q2, i⟩ := y2
      dsimp only at hy2_43 hy2_prime hy2_pos
      subst q2
      obtain ⟨q3, j⟩ := y3
      dsimp only at hy3_53 hy3_prime hy3_pos hys3
      subst q3
      intro hcap hw _
      let tail5 : List (ℕ × ℕ) := (53, j) :: ys3
      have hfs_eq : ([(3, 2), (7, b), (19, c)] : List (ℕ × ℕ)) ++ (29, d) :: (43, i) :: tail5 =
          (pre4 b c d ++ [(43, i)]) ++ tail5 := rfl
      have hv : Valid ((pre4 b c d ++ [(43, i)]) ++ tail5) := by
        rw [← hfs_eq]
        refine ⟨fun x hx => ⟨hpair.1 x hx, ?_⟩, hpair.2⟩
        simp only [tail5, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
        rcases hx with (rfl | rfl | rfl) | rfl | rfl | rfl | hx
        · decide
        · omega
        · omega
        · exact hy1_pos
        · exact hy2_pos
        · exact hy3_pos
        · exact (tail_data hys3 _ hx).2
      have hl59 : ∀ x ∈ ys3, 59 ≤ x.1 := by
        intro x hx
        have hxp : x.1.Prime := (hv.right.tail.1 x hx).1
        have hx55 := (tail_data hys3 _ hx).1
        have h55 : x.1 ≠ 55 := fun h => (by decide : ¬ Nat.Prime 55) (h ▸ hxp)
        have h56 : x.1 ≠ 56 := fun h => (by decide : ¬ Nat.Prime 56) (h ▸ hxp)
        have h57 : x.1 ≠ 57 := fun h => (by decide : ¬ Nat.Prime 57) (h ▸ hxp)
        have h58 : x.1 ≠ 58 := fun h => (by decide : ¬ Nat.Prime 58) (h ▸ hxp)
        omega
      have hl40 : ∀ x ∈ tail5, 40 ≤ x.1 := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact (by decide : 40 ≤ 53)
        · exact le_trans (by decide) (hl59 x hx)
      have hn_eq : ((([(3, 2), (7, b), (19, c)] : List (ℕ × ℕ)) ++ (29, d) :: (43, i) :: tail5).map fun ((p, e) : ℕ × ℕ) => p ^ e).prod =
          valF ((pre4 b c d ++ [(43, i)]) ++ tail5) := by
        rw [hfs_eq, ← valF_map]
      rw [hn_eq] at hcap hw
      have hlive : Live 1 1 ((pre4 b c d ++ [(43, i)]) ++ tail5) :=
        live_of_pre5 hb hc hy1_pos (by decide) le_rfl hy2_pos (by simp [tail5, hlen3]) hl40 hv hcap hw
      have hlive6 : Live 1 1 ([(3, 2), (7, b), (19, c), (29, d), (43, i), (53, j)] ++ ys3) := by
        simpa [pre4, tail5] using hlive
      have hfit : List.Forall₂ SlotFit
          [(3, 2, true), (7, 1, false), (19, 1, false), (29, 1, false), (43, 1, false), (53, 1, false)]
          [(3, 2), (7, b), (19, c), (29, d), (43, i), (53, j)] :=
        .cons ⟨hp0, rfl, by decide, by decide, fun _ => rfl⟩
          (.cons ⟨hp1, rfl, by decide, hb, fun h => by cases h⟩
            (.cons ⟨hp2, rfl, by decide, hc, fun h => by cases h⟩
              (.cons ⟨hy1_prime, rfl, by decide, hy1_pos, fun h => by cases h⟩
                (.cons ⟨hy2_prime, rfl, by decide, hy2_pos, fun h => by cases h⟩
                  (.cons ⟨hy3_prime, rfl, by decide, hy3_pos, fun h => by cases h⟩ .nil)))))
      have hb10 : 10 ≤ 1 * valF [(3, 2), (7, b), (19, c), (29, d), (43, i), (53, j)] := by
        have hmin := specs_prod_le_valF hfit
        exact le_trans (by decide : 10 ≤ ([(3, 2, true), (7, 1, false), (19, 1, false), (29, 1, false), (43, 1, false), (53, 1, false)].map fun (p, e, _) => p ^ e).prod) (by simpa using hmin)
      exact fixedSpec_sound hfit hlive6 hb10 table59 (by decide) hlen3 hl59 checked43_53
