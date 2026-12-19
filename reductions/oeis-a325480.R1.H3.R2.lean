import OMAReductions.R_oeis_a325480_R1
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Data.Int.ModEq

/-!
# Close the bounded-divisor branch for window lengths 21 through 39

Source: https://oeis.org/A325480
Credit: @parton69 (Codex, gpt-6).
The parent reduction is by @TunaTuskW in PR #117314. The smooth-entry count
uses @kjeisy note #773880. The dichotomy between bounded divisors and
prime-power owners follows @tannerbahora note #778325.

The five divisor scans and the fifteen prime-witness exceptions are proved
in this file. The four remaining hypotheses concern only the arithmetic
filters for relative owner positions and translations modulo 47.
-/

/-!
Source: https://oeis.org/A325480
Credit: @parton69 (Codex, gpt-6).
The smooth-entry count uses @kjeisy note #773880. The dichotomy between bounded
entries and high prime-power owners follows @tannerbahora note #778325.
The parent reduction is by @TunaTuskW in PR #117314.

Every high power belongs to a unique owner. Comparing two owners determines
the other prime valuation from their distance. The relative offsets and exact
cofactors give a finite modular test with smaller divisor caps. Modulo 47
removes the two layouts surviving the local prime-power tests. In the bounded
branch, exact prime certificates exclude the fifteen candidates that pass the
smooth-entry count in the independent computation.
-/

-- uses note #773880
-- uses note #778325


namespace SunitWindows
open Finset

theorem many {m n : ℕ} (hm : 0 < m)
    (admissible : (∏ j ∈ range n, (m+j)).primeFactors.card ≤ n) :
    (Nat.primesLE n).card ≤ ((range n).filter (fun i => (m+i).primeFactors ⊆ Nat.primesLE n)).card := by
  classical
  let P := ∏ j ∈ range n, (m+j)
  have hP : 0 < P := prod_pos fun j _ => by omega
  let A := Nat.primesLE n
  have sub : A ⊆ P.primeFactors := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    apply Nat.mem_primeFactors.mpr ⟨hp,?_,hP.ne'⟩
    exact (hp.dvd_factorial.mpr hle).trans (by
      simpa [P,← Nat.ascFactorial_eq_prod_range] using Nat.factorial_dvd_ascFactorial m n)
  let B := (range n).filter fun i => ¬ (m+i).primeFactors ⊆ A
  have get (i : ℕ) (hi : i ∈ B) : ∃ p ∈ (m+i).primeFactors, p ∉ A :=
    Finset.not_subset.mp (mem_filter.mp hi).2
  choose! f hf using get
  have maps (i : ℕ) (hi : i ∈ B) : f i ∈ P.primeFactors \ A := by
    obtain ⟨hp,hnot⟩ := hf i hi
    exact mem_sdiff.mpr ⟨Nat.primeFactors_mono
      (dvd_prod_of_mem (fun j => m+j) (mem_filter.mp hi).1) hP.ne' hp,hnot⟩
  have inj : Set.InjOn f B := by
    intro i hi j hj hij
    have hi' := Nat.mem_primeFactors.mp (hf i hi).1
    have hj' := Nat.mem_primeFactors.mp (hf j hj).1
    have gt : n < f i := by
      by_contra! h
      exact (hf i hi).2 (Nat.mem_primesLE.mpr ⟨h,hi'.1⟩)
    rw [← hij] at hj'
    have eq : m+i ≡ m+j [MOD f i] :=
      (Nat.modEq_zero_iff_dvd.mpr hi'.2.1).trans (Nat.modEq_zero_iff_dvd.mpr hj'.2.1).symm
    have bi := mem_range.mp (mem_filter.mp hi).1
    have bj := mem_range.mp (mem_filter.mp hj).1
    have := eq.le_of_lt_add (by omega)
    have := eq.symm.le_of_lt_add (by omega)
    omega
  have c := (card_le_card_of_injOn f maps inj)
  rw [card_sdiff_of_subset sub] at c
  have h := card_filter_add_card_filter_not (s:=range n) (fun i => (m+i).primeFactors ⊆ A)
  change ((range n).filter (fun i => (m+i).primeFactors ⊆ Nat.primesLE n)).card + B.card = _ at h
  rw [card_range] at h
  change P.primeFactors.card ≤ n at admissible
  have := card_le_card sub
  change A.card ≤ _
  omega

private theorem equal_of_two_dvd {m i j M n : ℕ} (hi : i < n) (hj : j < n)
    (hn : n ≤ M) (hdi : M ∣ m+i) (hdj : M ∣ m+j) : i = j := by
  have he : m+i ≡ m+j [MOD M] :=
    (Nat.modEq_zero_iff_dvd.mpr hdi).trans (Nat.modEq_zero_iff_dvd.mpr hdj).symm
  have h₁ := he.le_of_lt_add (by omega)
  have h₂ := he.symm.le_of_lt_add (by omega)
  omega

private theorem large_pow_of_not_dvd {x D : ℕ} (hx : x ≠ 0) (hD : D ≠ 0)
    (h : ¬ x ∣ D) : ∃ p ∈ x.primeFactors, D.factorization p < x.factorization p := by
  rw [← Nat.factorization_le_iff_dvd hx hD] at h
  change ¬∀ p, x.factorization p ≤ D.factorization p at h
  push Not at h
  obtain ⟨p,hp⟩ := h
  refine ⟨p,?_,hp⟩
  change p ∈ x.factorization.support
  exact Finsupp.mem_support_iff.mpr ((Nat.zero_le _).trans_lt hp).ne'

/-- If no smooth entry divides D, each small prime owns a distinct entry divisible by a power
larger than the whole window. The other prime powers of that entry divide the corresponding
nonzero distances to their owners. -/
private theorem high_owners {m n D : ℕ} (hm : 0 < m) (hD : D ≠ 0)
    (admissible : (∏ j ∈ range n, (m+j)).primeFactors.card ≤ n)
    (hlarge : ∀ p ∈ Nat.primesLE n, n ≤ p^(D.factorization p + 1))
    (hdiv : ∀ j < n, ¬ (m+j) ∣ D) :
    ∃ owner : ℕ → ℕ, Set.InjOn owner (Nat.primesLE n) ∧
      (∀ p ∈ Nat.primesLE n, owner p < n ∧ (m+owner p).primeFactors ⊆ Nat.primesLE n ∧
        p^(D.factorization p + 1) ∣ m+owner p) ∧
      ∀ p ∈ Nat.primesLE n, ∀ q ∈ Nat.primesLE n, p ≠ q →
        (m+owner p).factorization q = ((owner p - owner q) + (owner q - owner p)).factorization q := by
  classical
  let P := Nat.primesLE n
  let A := (range n).filter (fun i => (m+i).primeFactors ⊆ Nat.primesLE n)
  have hcard : P.card ≤ A.card := many hm admissible
  have choosePrime (i : ℕ) (hi : i ∈ A) :
      ∃ p ∈ P, p^(D.factorization p + 1) ∣ m+i := by
    obtain ⟨hiN,hiP⟩ := mem_filter.mp hi
    have hin := mem_range.mp hiN
    obtain ⟨p,hp,hvp⟩ := large_pow_of_not_dvd (by omega : m+i ≠ 0) hD (hdiv i hin)
    have hpP := hiP hp
    have hpPrime := (Nat.mem_primesLE.mp hpP).2
    exact ⟨p,hpP,(hpPrime.pow_dvd_iff_le_factorization (by omega)).mpr hvp⟩
  choose! f hf using choosePrime
  have hmaps : Set.MapsTo f A P := fun i hi => (hf i hi).1
  have hinj : Set.InjOn f A := by
    intro i hi j hj h
    have hin := mem_range.mp (mem_filter.mp hi).1
    have hjn := mem_range.mp (mem_filter.mp hj).1
    exact equal_of_two_dvd hin hjn (hlarge _ (hf i hi).1) (hf i hi).2 (h ▸ (hf j hj).2)
  have hsurj := surjOn_of_injOn_of_card_le f hmaps hinj hcard
  have existsOwner (p : ℕ) (hp : p ∈ P) : ∃ i ∈ A, f i = p := hsurj hp
  choose! owner ho using existsOwner
  have hownerInj : Set.InjOn owner P := by
    intro p hp q hq h
    rw [← (ho p hp).2, ← (ho q hq).2, h]
  have hprops (p : ℕ) (hp : p ∈ P) : owner p < n ∧
      (m+owner p).primeFactors ⊆ P ∧ p^(D.factorization p + 1) ∣ m+owner p := by
    have hi := (ho p hp).1
    have hf' := (hf _ hi).2
    rw [(ho p hp).2] at hf'
    exact ⟨mem_range.mp (mem_filter.mp hi).1,(mem_filter.mp hi).2,hf'⟩
  refine ⟨owner,hownerInj,hprops,?_⟩
  intro p hp q hq hpq
  obtain ⟨hi,_,_⟩ := hprops p hp
  obtain ⟨hj,_,hdj⟩ := hprops q hq
  have hne : owner p ≠ owner q := fun h => hpq (hownerInj hp hq h)
  let d := (owner p - owner q) + (owner q - owner p)
  let k := D.factorization q + 1
  have hdpos : 0 < d := by dsimp [d]; omega
  have hdlt : d < q^k := by
    have h := hlarge q hq
    dsimp [d,k]
    omega
  have hqP := (Nat.mem_primesLE.mp hq).2
  have hmpos : m + owner p ≠ 0 := by omega
  have hiVal : (m + owner p).factorization q < k := by
    by_contra! h
    have hd := (hqP.pow_dvd_iff_le_factorization hmpos).mpr h
    exact hne (equal_of_two_dvd hi hj (hlarge q hq) hd hdj)
  have hdVal : d.factorization q < k := by
    by_contra! h
    exact hdlt.not_ge (Nat.le_of_dvd hdpos ((hqP.pow_dvd_iff_le_factorization hdpos.ne').mpr h))
  have hypos : m + owner q ≠ 0 := by omega
  have hyVal : k ≤ (m + owner q).factorization q :=
    (hqP.pow_dvd_iff_le_factorization hypos).mp hdj
  have hgcd : Nat.gcd (m + owner p) (m + owner q) = Nat.gcd d (m + owner q) := by
    rcases le_total (owner p) (owner q) with h | h
    · have hdiff : m + owner q - (m + owner p) = d := by dsimp [d]; omega
      rw [← hdiff, Nat.gcd_comm (m + owner p), Nat.gcd_comm _ (m + owner q),
        Nat.gcd_self_sub_right (by omega : m + owner p ≤ m + owner q)]
    · have hdiff : m + owner p - (m + owner q) = d := by dsimp [d]; omega
      rw [← hdiff, Nat.gcd_sub_self_left (by omega : m + owner q ≤ m + owner p)]
  have he := congrArg (fun x : ℕ => x.factorization q) hgcd
  simp only [Nat.factorization_gcd hmpos hypos, Nat.factorization_gcd hdpos.ne' hypos,
    Finsupp.inf_apply] at he
  change min _ _ = min _ _ at he
  simpa only [min_eq_left (hiVal.le.trans hyVal), min_eq_left (hdVal.le.trans hyVal)] using he


open Finset
open OMA.S_oeis_a325480

private theorem cap_eq_lcm {n : ℕ} (hn : 21 ≤ n ∧ n ≤ 39) :
    (if n ≤ 22 then 232792560 else if n ≤ 28 then 80313433200 else
    if n ≤ 30 then 2329089562800 else if n ≤ 36 then 144403552893600 else 5342931457063200) = (Finset.Ico 1 (if n ≤ 22 then 22 else if n ≤ 28 then 28 else if n ≤ 30 then 30 else if n ≤ 36 then 36 else 39)).lcm id := by
  obtain ⟨hl,hu⟩ := hn
  interval_cases n <;> decide +kernel

private theorem layout_of_no_divisor {m n N D : ℕ} (hm : 0 < m) (hN : n ≤ N)
    (hD : 0 < D) (hcap : D = (Finset.Ico 1 N).lcm id)
    (admissible : (∏ j ∈ range n, (m+j)).primeFactors.card ≤ n)
    (hh : ∀ j < n, ¬ (m+j) ∣ D) :
  ∃ (owner exponent cofactor : ℕ → ℕ),
    ∃ anchor : ℤ, Set.InjOn owner (Nat.primesLE n) ∧
    (∀ p ∈ Nat.primesLE n, owner p < n ∧ 0 < cofactor p ∧
      (cofactor p).primeFactors ⊆ Nat.primesLE n ∧ (¬ p ∣ cofactor p) ∧
      Int.ModEq 47 ((p : ℤ)^exponent p * cofactor p) (anchor + owner p)) ∧
    ∀ p ∈ Nat.primesLE n, ∀ q ∈ Nat.primesLE n, p ≠ q →
      (cofactor p).factorization q = ((owner p - owner q) + (owner q - owner p)).factorization q ∧
      Int.ModEq ((q ^ (Nat.log q (N-1)+1) : ℕ) : ℤ)
        ((p : ℤ) ^ exponent p * cofactor p) ((owner p : ℤ) - owner q) := by
  have hsmall (p : ℕ) (hp : p ∈ Nat.primesLE n) :
      Nat.log p (N-1) + 1 ≤ D.factorization p + 1 ∧ n ≤ p^(Nat.log p (N-1)+1) := by
    have hprime := (Nat.mem_primesLE.mp hp).2
    have hNp : 1 < N := hprime.one_lt.trans_le ((Nat.mem_primesLE.mp hp).1.trans hN)
    have he := Nat.pow_log_le_self p (show N-1 ≠ 0 by omega)
    have hdiv : p^Nat.log p (N-1) ∣ D := by
      rw [hcap]
      exact Finset.dvd_lcm (f := id) (Finset.mem_Ico.mpr ⟨Nat.one_le_pow _ _ hprime.pos,by omega⟩)
    have hv := (hprime.pow_dvd_iff_le_factorization hD.ne').mp hdiv
    have hh : N-1 < p^(Nat.log p (N-1)+1) := by
      simpa only [Nat.succ_eq_add_one] using Nat.lt_pow_succ_log_self hprime.one_lt (N-1)
    exact ⟨by omega,by omega⟩
  have hlarge (p : ℕ) (hp : p ∈ Nat.primesLE n) : n ≤ p^(D.factorization p+1) :=
    (hsmall p hp).2.trans (Nat.pow_le_pow_right (Nat.mem_primesLE.mp hp).2.pos (hsmall p hp).1)
  obtain ⟨owner,hinj,hold,hgap⟩ := high_owners hm hD.ne' admissible hlarge hh
  let exponent := fun p => (m+owner p).factorization p
  let cofactor := fun p => ordCompl[p] (m+owner p)
  have hpos (p : ℕ) : m+owner p ≠ 0 := by omega
  have hexact (p : ℕ) : (p : ℤ)^exponent p * cofactor p = (m : ℤ) + owner p := by
    exact_mod_cast (Nat.ordProj_mul_ordCompl_eq_self (m+owner p) p)
  refine ⟨owner,exponent,cofactor,(m : ℤ),hinj,?_,?_⟩
  · intro p hp
    have hprime := (Nat.mem_primesLE.mp hp).2
    exact ⟨(hold p hp).1,Nat.ordCompl_pos p (hpos p),
      (Nat.primeFactors_mono (Nat.ordCompl_dvd _ _) (hpos p)).trans (hold p hp).2.1,
      Nat.not_dvd_ordCompl hprime (hpos p), (hexact p) ▸ Int.ModEq.refl _⟩
  · intro p hp q hq hne
    constructor
    · simpa only [cofactor, Nat.factorization_ordCompl, Finsupp.erase_ne hne.symm] using hgap p hp q hq hne
    have hd := dvd_trans (pow_dvd_pow q (hsmall q hq).1) (hold q hq).2.2
    have hdZ : ((q ^ (Nat.log q (N-1)+1) : ℕ) : ℤ) ∣ (m : ℤ) + (owner q : ℤ) := by exact_mod_cast hd
    rw [hexact, Int.modEq_iff_dvd]
    rw [show (owner p : ℤ) - owner q - ((m : ℤ) + owner p) = -((m : ℤ) + owner q) by ring]
    exact dvd_neg.mpr hdZ

private theorem overPrimeBudget {m n : ℕ} (hm : 0 < m) (P : Finset ℕ) (hc : n < P.card)
    (hv : ∀ p ∈ P, p.Prime ∧ ∃ j ∈ range n, p ∣ m+j) : ¬ m ∈ S n := by
  intro h
  have hp0 : 0 < ∏ j ∈ range n, (m+j) := prod_pos (fun _ _ => by omega)
  have hsub : P ⊆ (∏ j ∈ range n, (m+j)).primeFactors := by
    intro p hp
    obtain ⟨hprime,j,hj,hd⟩ := hv p hp
    exact Nat.mem_primeFactors.mpr ⟨hprime,hd.trans (dvd_prod_of_mem _ hj),hp0.ne'⟩
  exact (not_lt_of_ge ((card_le_card hsub).trans h.2)) hc

private theorem overBudget_of_witnesses {m n : ℕ} (hm : 0 < m) (W : List (ℕ × ℕ))
    (hc : n < (W.map Prod.fst).toFinset.card)
    (hv : ∀ w ∈ W, w.1.Prime ∧ w.2 < n ∧ w.1 ∣ m+w.2) : ¬ m ∈ S n := by
  apply overPrimeBudget hm (W.map Prod.fst).toFinset hc
  intro p hp
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact ⟨(hv w hw).1,w.2,mem_range.mpr (hv w hw).2.1,(hv w hw).2.2⟩

private theorem overBudget_27_874 : ¬ 874 ∈ S 27 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,2), (5,1), (7,1), (11,6), (13,10), (17,10), (19,0), (23,0), (29,25), (31,25), (37,14), (47,19), (59,11), (73,2), (89,16), (127,15), (149,20), (179,21), (223,18), (293,5), (439,4), (443,12), (449,24), (877,3), (881,7), (883,9), (887,13)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_30_1443 : ¬ 1443 ∈ S 30 :=
  overBudget_of_witnesses (by decide) [(2,1), (3,0), (5,2), (7,6), (11,9), (13,0), (17,2), (19,1), (23,6), (29,7), (31,14), (37,0), (43,19), (47,14), (61,21), (73,17), (97,12), (113,26), (163,24), (181,5), (241,3), (293,22), (367,25), (487,18), (727,11), (733,23), (1447,4), (1451,8), (1453,10), (1459,16), (1471,28)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_30_1444 : ¬ 1444 ∈ S 30 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,2), (5,1), (7,5), (11,8), (13,12), (17,1), (19,0), (23,5), (29,6), (31,13), (43,18), (47,13), (61,20), (73,16), (97,11), (113,25), (163,23), (181,4), (241,2), (293,21), (367,24), (487,17), (491,29), (727,10), (733,22), (1447,3), (1451,7), (1453,9), (1459,15), (1471,27)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_29_1444 : ¬ 1444 ∈ S 29 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,2), (5,1), (7,5), (11,8), (13,12), (17,1), (19,0), (23,5), (29,6), (31,13), (43,18), (47,13), (61,20), (73,16), (97,11), (113,25), (163,23), (181,4), (241,2), (293,21), (367,24), (487,17), (727,10), (733,22), (1447,3), (1451,7), (1453,9), (1459,15), (1471,27)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_35_2174 : ¬ 2174 ∈ S 35 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,1), (5,1), (7,3), (11,4), (13,10), (17,2), (19,11), (23,11), (29,1), (31,27), (37,9), (43,19), (59,9), (61,22), (71,27), (73,16), (109,6), (137,18), (157,24), (199,15), (311,3), (313,17), (367,28), (439,21), (547,14), (727,7), (733,25), (1087,0), (1091,8), (1093,12), (1097,20), (1103,32), (2179,5), (2203,29), (2207,33)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_35_2175 : ¬ 2175 ∈ S 35 :=
  overBudget_of_witnesses (by decide) [(2,1), (3,0), (5,0), (7,2), (11,3), (13,9), (17,1), (19,10), (23,10), (29,0), (31,26), (37,8), (43,18), (47,34), (59,8), (61,21), (71,26), (73,15), (109,5), (137,17), (157,23), (199,14), (311,2), (313,16), (367,27), (439,20), (547,13), (727,6), (733,24), (1091,7), (1093,11), (1097,19), (1103,31), (2179,4), (2203,28), (2207,32)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_34_2175 : ¬ 2175 ∈ S 34 :=
  overBudget_of_witnesses (by decide) [(2,1), (3,0), (5,0), (7,2), (11,3), (13,9), (17,1), (19,10), (23,10), (29,0), (31,26), (37,8), (43,18), (59,8), (61,21), (71,26), (73,15), (109,5), (137,17), (157,23), (199,14), (311,2), (313,16), (367,27), (439,20), (547,13), (727,6), (733,24), (1091,7), (1093,11), (1097,19), (1103,31), (2179,4), (2203,28), (2207,32)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_36_2176 : ¬ 2176 ∈ S 36 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,2), (5,4), (7,1), (11,2), (13,8), (17,0), (19,9), (23,9), (29,28), (31,25), (37,7), (43,17), (47,33), (59,7), (61,20), (67,35), (71,25), (73,14), (109,4), (137,16), (157,22), (199,13), (311,1), (313,15), (367,26), (439,19), (547,12), (727,5), (733,23), (1091,6), (1093,10), (1097,18), (1103,30), (2179,3), (2203,27), (2207,31)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_35_2176 : ¬ 2176 ∈ S 35 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,2), (5,4), (7,1), (11,2), (13,8), (17,0), (19,9), (23,9), (29,28), (31,25), (37,7), (43,17), (47,33), (59,7), (61,20), (71,25), (73,14), (109,4), (137,16), (157,22), (199,13), (311,1), (313,15), (367,26), (439,19), (547,12), (727,5), (733,23), (1091,6), (1093,10), (1097,18), (1103,30), (2179,3), (2203,27), (2207,31)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_39_2869 : ¬ 2869 ∈ S 39 :=
  overBudget_of_witnesses (by decide) [(2,1), (3,2), (5,1), (7,1), (11,2), (13,4), (17,4), (19,0), (23,6), (29,2), (31,14), (37,17), (41,1), (43,12), (59,22), (67,12), (83,36), (103,15), (107,20), (131,13), (137,8), (151,0), (181,27), (193,26), (223,30), (241,23), (263,24), (359,3), (479,5), (577,16), (719,7), (967,32), (1439,9), (1447,25), (1451,33), (1453,37), (2879,10), (2887,18), (2897,28), (2903,34)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_39_2870 : ¬ 2870 ∈ S 39 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,1), (5,0), (7,0), (11,1), (13,3), (17,3), (19,18), (23,5), (29,1), (31,13), (37,16), (41,0), (43,11), (59,21), (67,11), (83,35), (103,14), (107,19), (131,12), (137,7), (181,26), (193,25), (223,29), (241,22), (263,23), (359,2), (479,4), (577,15), (719,6), (727,38), (967,31), (1439,8), (1447,24), (1451,32), (1453,36), (2879,9), (2887,17), (2897,27), (2903,33)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_38_2870 : ¬ 2870 ∈ S 38 :=
  overBudget_of_witnesses (by decide) [(2,0), (3,1), (5,0), (7,0), (11,1), (13,3), (17,3), (19,18), (23,5), (29,1), (31,13), (37,16), (41,0), (43,11), (59,21), (67,11), (83,35), (103,14), (107,19), (131,12), (137,7), (181,26), (193,25), (223,29), (241,22), (263,23), (359,2), (479,4), (577,15), (719,6), (967,31), (1439,8), (1447,24), (1451,32), (1453,36), (2879,9), (2887,17), (2897,27), (2903,33)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_39_2871 : ¬ 2871 ∈ S 39 :=
  overBudget_of_witnesses (by decide) [(2,1), (3,0), (5,4), (7,6), (11,0), (13,2), (17,2), (19,17), (23,4), (29,0), (31,12), (37,15), (43,10), (59,20), (67,10), (83,34), (103,13), (107,18), (131,11), (137,6), (181,25), (193,24), (223,28), (241,21), (263,22), (359,1), (479,3), (577,14), (719,5), (727,37), (967,30), (1439,7), (1447,23), (1451,31), (1453,35), (2879,8), (2887,16), (2897,26), (2903,32), (2909,38)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_38_2871 : ¬ 2871 ∈ S 38 :=
  overBudget_of_witnesses (by decide) [(2,1), (3,0), (5,4), (7,6), (11,0), (13,2), (17,2), (19,17), (23,4), (29,0), (31,12), (37,15), (43,10), (59,20), (67,10), (83,34), (103,13), (107,18), (131,11), (137,6), (181,25), (193,24), (223,28), (241,21), (263,22), (359,1), (479,3), (577,14), (719,5), (727,37), (967,30), (1439,7), (1447,23), (1451,31), (1453,35), (2879,8), (2887,16), (2897,26), (2903,32)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem overBudget_37_2871 : ¬ 2871 ∈ S 37 :=
  overBudget_of_witnesses (by decide) [(2,1), (3,0), (5,4), (7,6), (11,0), (13,2), (17,2), (19,17), (23,4), (29,0), (31,12), (37,15), (43,10), (59,20), (67,10), (83,34), (103,13), (107,18), (131,11), (137,6), (181,25), (193,24), (223,28), (241,21), (263,22), (359,1), (479,3), (577,14), (719,5), (967,30), (1439,7), (1447,23), (1451,31), (1453,35), (2879,8), (2887,16), (2897,26), (2903,32)]
    (by decide +kernel) (by
      intro w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num)

private theorem countExceptions_invalid {m n : ℕ} (h : (n,m) ∈
    ([(27,874),(30,1443),(30,1444),(29,1444),(35,2174),(35,2175),(34,2175),
      (36,2176),(35,2176),(39,2869),(39,2870),(38,2870),(39,2871),(38,2871),(37,2871)] : List (ℕ × ℕ))) : ¬ m ∈ S n := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact overBudget_27_874
  · exact overBudget_30_1443
  · exact overBudget_30_1444
  · exact overBudget_29_1444
  · exact overBudget_35_2174
  · exact overBudget_35_2175
  · exact overBudget_34_2175
  · exact overBudget_36_2176
  · exact overBudget_35_2176
  · exact overBudget_39_2869
  · exact overBudget_39_2870
  · exact overBudget_38_2870
  · exact overBudget_39_2871
  · exact overBudget_38_2871
  · exact overBudget_37_2871

end SunitWindows

namespace A325480WindowReduction

open OMA.S_oeis_a325480 SunitWindows

/-- The numerically bounded owner configurations are impossible. Cyclic groups
modulo prime powers make the exponent conditions finite. -/
private def OwnerConditions : Prop := ∀ n : ℕ, 21 ≤ n → n ≤ 39 →
  let N := if n ≤ 22 then 22 else if n ≤ 28 then 28 else if n ≤ 30 then 30 else if n ≤ 36 then 36 else 39
  ¬ ∃ (owner exponent cofactor : ℕ → ℕ) (anchor : ℤ),
    Set.InjOn owner (Nat.primesLE n) ∧
    (∀ p ∈ Nat.primesLE n, owner p < n ∧ 0 < cofactor p ∧
      (cofactor p).primeFactors ⊆ Nat.primesLE n ∧ (¬ p ∣ cofactor p) ∧
      Int.ModEq 47 ((p : ℤ)^exponent p * cofactor p) (anchor + owner p)) ∧
    ∀ p ∈ Nat.primesLE n, ∀ q ∈ Nat.primesLE n, p ≠ q →
      (cofactor p).factorization q = ((owner p - owner q) + (owner q - owner p)).factorization q ∧
      Int.ModEq ((q ^ (Nat.log q (N - 1) + 1) : ℕ) : ℤ)
        ((p : ℤ) ^ exponent p * cofactor p) ((owner p : ℤ) - owner q)

/-- Enumerate divisors of the five explicit caps and exclude the resulting windows by the
smoothness count, apart from the fifteen windows already excluded by prime certificates. -/
private def DivisorScan : Prop := ∀ i : ℕ, 18 ≤ i → i < terms.length → ∀ d j : ℕ,
  let n := i+3
  let cap := if n ≤ 22 then 232792560 else if n ≤ 28 then 80313433200 else
    if n ≤ 30 then 2329089562800 else if n ≤ 36 then 144403552893600 else 5342931457063200
  d ∣ cap → j < n → terms.getD i 0 < d-j →
  (Nat.primesLE n).card ≤ ((Finset.range n).filter
    (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE n)).card →
  (n,d-j) ∈ ([(27,874),(30,1443),(30,1444),(29,1444),(35,2174),(35,2175),(34,2175),
    (36,2176),(35,2176),(39,2869),(39,2870),(38,2870),(39,2871),(38,2871),(37,2871)] : List (ℕ × ℕ))

private theorem window_of_conditions : OwnerConditions → DivisorScan → OMA.R_oeis_a325480_R1.H3 := by
  intro h1 h2 i hi hil m hm
  have hlen : terms.length = 37 := by decide
  have hn : 21 ≤ i+3 ∧ i+3 ≤ 39 := by omega
  let n := i+3
  let N := (if n ≤ 22 then 22 else if n ≤ 28 then 28 else if n ≤ 30 then 30 else if n ≤ 36 then 36 else 39)
  let D := (if n ≤ 22 then 232792560 else if n ≤ 28 then 80313433200 else
    if n ≤ 30 then 2329089562800 else if n ≤ 36 then 144403552893600 else 5342931457063200)
  have hN : n ≤ N := by
    dsimp [N]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  have hD : 0 < D := by
    dsimp [D]
    split <;> try omega
    split <;> try omega
    split <;> try omega
    split <;> omega
  have hcap : D = (Finset.Ico 1 N).lcm id := cap_eq_lcm hn
  by_contra! hmt
  obtain ⟨j,hj,hdiv⟩ : ∃ j < n, (m+j) ∣ D := by
    by_contra! h
    exact h1 n hn.1 hn.2 (layout_of_no_divisor hm.1 hN hD hcap hm.2 h)
  have hexc := h2 i hi hil (m+j) j hdiv hj (by simpa) (by simpa using many hm.1 hm.2)
  rw [Nat.add_sub_cancel] at hexc
  exact countExceptions_invalid hexc hm

end A325480WindowReduction


/-!
This file exhaustively checks the bounded-divisor branch of the reduction for A325480.
A sliding count starts in the intervals that can contain a divisor of the group cap.
Every smooth entry divides the product of prime powers up to the group bound. The smooth
count is reused when a window moves one place, using the departing and entering bits.
Credit: @parton69 (Codex, gpt-6). Prior work: @kjeisy and @tannerbahora.
-/

namespace A325480Replay

open Finset

private def divisorChoices : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: rest => (List.range (e+1)).flatMap fun k =>
      (divisorChoices rest).map fun d => p^k*d

private def indicator (radicalPower x : ℕ) : ℕ := if radicalPower % x = 0 then 1 else 0

private def smoothTotal (radicalPower : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => indicator radicalPower x + smoothTotal radicalPower n (x+1)

private theorem smoothTotal_shift (v n x : ℕ) :
    smoothTotal v n (x+1) = smoothTotal v n x + indicator v (x+n) - indicator v x := by
  induction n generalizing x with
  | zero => simp [smoothTotal]
  | succ n ih =>
    rw [smoothTotal, smoothTotal, ih]
    have he : indicator v (x+1) ≤ smoothTotal v n (x+1) + indicator v (x+1+n) := by
      cases n with
      | zero => simp [smoothTotal]
      | succ n => rw [smoothTotal]; omega
    rw [show x+1+n = x+(n+1) by omega] at he ⊢
    omega

private theorem mem_divisorChoices {factors : List (ℕ × ℕ)} {d : ℕ}
    (hp : ∀ a ∈ factors, a.1.Prime) (hd : d ∣ (factors.map fun a => a.1^a.2).prod) :
    d ∈ divisorChoices factors := by
  induction factors generalizing d with
  | nil => simpa [divisorChoices] using hd
  | cons a rest ih =>
    rw [List.map_cons, List.prod_cons] at hd
    obtain ⟨x,y,hx,hy,he⟩ := Nat.dvd_mul.mp hd
    subst d
    obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow (hp _ (List.mem_cons_self ..))).mp hx
    rw [divisorChoices, List.mem_flatMap]
    exact ⟨k,List.mem_range.mpr (by omega),List.mem_map.mpr
      ⟨y,ih (fun a ha => hp a (List.mem_cons_of_mem _ ha)) hy,rfl⟩⟩

private theorem smoothTotal_eq_sum (v n x : ℕ) :
    smoothTotal v n x = ∑ j ∈ Finset.range n, indicator v (x+j) := by
  induction n generalizing x with
  | zero => simp [smoothTotal]
  | succ n ih =>
    rw [smoothTotal, ih, Finset.sum_range_succ']
    simp [Nat.add_left_comm, Nat.add_comm]

/-- Each case records a window length, the proposed maximum, and exceptional starts. -/
private def testCases (v cutoff : ℕ) (cases : List (ℕ × ℕ × List ℕ)) (x total : ℕ) : Bool :=
  if total < cutoff then true else
    cases.all fun (n,b,allowed) => x ≤ b || allowed.contains x || smoothTotal v n x < cutoff

private theorem smoothTotal_length_mono (v x : ℕ) {n N : ℕ} (h : n ≤ N) :
    smoothTotal v n x ≤ smoothTotal v N x := by
  rw [smoothTotal_eq_sum, smoothTotal_eq_sum]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

private def bitsAt (v : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, x => indicator v x + 2 * bitsAt v n (x+1)

private theorem indicator_le_one (v x : ℕ) : indicator v x ≤ 1 := by
  unfold indicator
  split <;> omega

private theorem bitsAt_append (v n x : ℕ) :
    bitsAt v (n+1) x = bitsAt v n x + indicator v (x+n)*2^n := by
  induction n generalizing x with
  | zero => simp [bitsAt]
  | succ n ih =>
    change indicator v x + 2*bitsAt v (n+1) (x+1) =
      indicator v x + 2*bitsAt v n (x+1) + indicator v (x+(n+1))*2^(n+1)
    rw [ih (x+1), pow_succ, show x+1+n = x+(n+1) by omega]
    ring

private theorem bitsAt_old_indicator (v n x : ℕ) (hn : 0 < n) :
    bitsAt v n x % 2 = indicator v x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have := indicator_le_one v x
  rw [bitsAt]
  omega

private theorem bitsAt_shift (v n x : ℕ) (hn : 0 < n) :
    bitsAt v n (x+1) = bitsAt v n x / 2 + indicator v (x+n)*2^(n-1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h := indicator_le_one v x
  have hd : bitsAt v (k+1) x / 2 = bitsAt v k (x+1) := by
    rw [bitsAt]
    omega
  rw [hd, bitsAt_append]
  simp [Nat.add_comm, Nat.add_left_comm]

private def initialState (v : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0,0)
  | n+1, x =>
    let (bits,count) := initialState v n (x+1)
    let digit := indicator v x
    (digit+2*bits,digit+count)

private theorem initialState_eq (v n x : ℕ) :
    initialState v n x = (bitsAt v n x, smoothTotal v n x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp only [initialState, ih, bitsAt, smoothTotal]

private def slidePacked (v N cutoff : ℕ) (cases : List (ℕ × ℕ × List ℕ)) :
    ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | k+1, x, bits, count =>
    testCases v cutoff cases x count &&
      let digit := indicator v (x+N)
      slidePacked v N cutoff cases k (x+1) (bits/2+digit*2^(N-1))
        (count + digit - bits%2)

private theorem slidePacked_sound (v N cutoff : ℕ) (cases : List (ℕ × ℕ × List ℕ)) (k x : ℕ)
    (hN : 0 < N)
    (h : slidePacked v N cutoff cases k x (bitsAt v N x) (smoothTotal v N x) = true) :
    ∀ m : ℕ, x ≤ m → m < x+k →
      ∀ n b allowed, (n,b,allowed) ∈ cases → n ≤ N → b < m →
      cutoff ≤ smoothTotal v n m → m ∈ allowed := by
  induction k generalizing x with
  | zero => intros; omega
  | succ k ih =>
    intro m hx hm n b allowed hcase hn hb hc
    simp only [slidePacked, Bool.and_eq_true_iff, bitsAt_old_indicator _ _ _ hN,
      ← bitsAt_shift v N x hN, ← smoothTotal_shift v N x] at h
    by_cases hxm : x=m
    · subst x
      have ht := h.1
      rw [testCases, if_neg (not_lt_of_ge (hc.trans (smoothTotal_length_mono v m hn)))] at ht
      have he := (List.all_eq_true.mp ht) _ hcase
      simpa [not_le_of_gt hb, not_lt_of_ge hc, List.contains_iff_mem] using he
    · exact ih (x+1) h.2 m (by omega) (by omega) n b allowed hcase hn hb hc

private def checkPackedDivisor (v N bound cutoff : ℕ) (cases : List (ℕ × ℕ × List ℕ)) (d : ℕ) : Bool :=
  let first := max (bound+1) (d+1-N)
  let (bits,count) := initialState v N first
  slidePacked v N cutoff cases (d+1-first) first bits count


private def checkScale (base : List (ℕ × ℕ)) (v N bound cutoff : ℕ)
    (cases : List (ℕ × ℕ × List ℕ)) (scale : ℕ) : Bool :=
  (divisorChoices base).all fun d => checkPackedDivisor v N bound cutoff cases (scale*d)

private theorem checkScaledGroup_sound {base extra : List (ℕ × ℕ)} {v N bound cutoff : ℕ}
    {cases : List (ℕ × ℕ × List ℕ)}
    (hbase : ∀ a ∈ base, a.1.Prime) (hextra : ∀ a ∈ extra, a.1.Prime)
    (h : ∀ scale ∈ divisorChoices extra, checkScale base v N bound cutoff cases scale = true)
    {m j n b : ℕ} {allowed : List ℕ}
    (hN : 0 < N) (hm : bound < m) (hj : j < n) (hd : (m+j) ∣ (base.map fun a => a.1^a.2).prod *
      (extra.map fun a => a.1^a.2).prod)
    (hcase : (n,b,allowed) ∈ cases) (hn : n ≤ N) (hb : b < m)
    (hc : cutoff ≤ smoothTotal v n m) : m ∈ allowed := by
  obtain ⟨d,k,hd',hk,he⟩ := Nat.dvd_mul.mp hd
  have h' := (List.all_eq_true.mp (h k (mem_divisorChoices hextra hk))) _ (mem_divisorChoices hbase hd')
  rw [Nat.mul_comm, he] at h'
  simp only [checkPackedDivisor, initialState_eq] at h'
  exact slidePacked_sound _ _ _ _ _ _ hN h' m (by omega) (by omega) n b allowed hcase hn hb hc

/-- Prime powers below the common size bound suffice to test smoothness. -/
private theorem smooth_dvd_bounded_product {P : Finset ℕ} {m B : ℕ} (hm : 0 < m)
    (hb : m ≤ B) (hs : m.primeFactors ⊆ P) (hP : ∀ p ∈ P, p.Prime) :
    m ∣ ∏ p ∈ P, p ^ Nat.log p B := by
  have hw : (∏ p ∈ P, p ^ Nat.log p B) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => pow_ne_zero _ (hP p hp).ne_zero)
  apply (Nat.factorization_le_iff_dvd hm.ne' hw).mp
  intro p
  by_cases hz : m.factorization p = 0
  · rw [hz]; exact Nat.zero_le _
  have hsupp : p ∈ m.primeFactors := Finsupp.mem_support_iff.mpr hz
  have hmem := hs hsupp
  have hp := hP p hmem
  have hl := Nat.le_log_of_pow_le hp.one_lt ((Nat.ordProj_le p hm.ne').trans hb)
  apply (hp.pow_dvd_iff_le_factorization hw).mp
  exact (pow_dvd_pow _ hl).trans (Finset.dvd_prod_of_mem _ hmem)

private theorem card_le_smoothTotal_bounded {P : Finset ℕ} {m n B : ℕ} (hm : 0 < m)
    (hb : m+n ≤ B) (hP : ∀ p ∈ P, p.Prime) :
    ((Finset.range n).filter (fun j => (m+j).primeFactors ⊆ P)).card ≤
      smoothTotal (∏ p ∈ P, p ^ Nat.log p B) n m := by
  rw [smoothTotal_eq_sum]
  calc
    _ = ∑ j ∈ (Finset.range n).filter (fun j => (m+j).primeFactors ⊆ P), (1 : ℕ) := by simp
    _ = ∑ j ∈ (Finset.range n).filter (fun j => (m+j).primeFactors ⊆ P),
        indicator (∏ p ∈ P, p ^ Nat.log p B) (m+j) := by
      apply Finset.sum_congr rfl
      intro j hj
      obtain ⟨hj,hs⟩ := Finset.mem_filter.mp hj
      have hj' := Finset.mem_range.mp hj
      have hd := smooth_dvd_bounded_product (by omega : 0 < m+j) (show m+j ≤ B by omega) hs hP
      simp [indicator, Nat.mod_eq_zero_of_dvd hd]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

private theorem checkedGroup_excludes_bounded
    {base extra : List (ℕ × ℕ)} {B N bound cutoff : ℕ} {cases : List (ℕ × ℕ × List ℕ)}
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hbase : ∀ a ∈ base, a.1.Prime) (hextra : ∀ a ∈ extra, a.1.Prime)
    (hN : 0 < N) (hcard : P.card = cutoff)
    (hcapPos : 0 < (base.map fun a => a.1^a.2).prod * (extra.map fun a => a.1^a.2).prod)
    (hcap : (base.map fun a => a.1^a.2).prod * (extra.map fun a => a.1^a.2).prod + N ≤ B)
    (h : ∀ scale ∈ divisorChoices extra,
      checkScale base (∏ p ∈ P, p ^ Nat.log p B) N bound cutoff cases scale = true)
    {d j n b : ℕ} {allowed : List ℕ} (hj : j < n) (hd : d ∣ (base.map fun a => a.1^a.2).prod *
      (extra.map fun a => a.1^a.2).prod)
    (hcase : (n,b,allowed) ∈ cases) (hn : n ≤ N) (hbb : bound ≤ b) (hb : b < d-j)
    (hc : P.card ≤ ((Finset.range n).filter (fun k => (d-j+k).primeFactors ⊆ P)).card) : d-j ∈ allowed := by
  have hdle := Nat.le_of_dvd hcapPos hd
  have hs := card_le_smoothTotal_bounded (show 0 < d-j by omega) (show d-j+n ≤ B by omega) hP
  have hp := hc.trans hs
  rw [hcard] at hp
  apply checkScaledGroup_sound hbase hextra h hN (hbb.trans_lt hb) hj _ hcase hn hb hp
  rwa [Nat.sub_add_cancel (by omega)]


private def base22 : List (ℕ × ℕ) := [(2, 4), (3, 2), (5, 1), (7, 1), (11, 1), (13, 1)]
private def extra22 : List (ℕ × ℕ) := [(17, 1), (19, 1)]
private def cases22 : List (ℕ × ℕ × List ℕ) := [(21, 494, []), (22, 714, [])]
private def power22 : ℕ := 521655393965180186482028110518581822446319780973772800000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group22_scale1 :
    checkScale base22 power22 22 494 8 cases22 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group22_scale19 :
    checkScale base22 power22 22 494 8 cases22 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group22_scale17 :
    checkScale base22 power22 22 494 8 cases22 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group22_scale323 :
    checkScale base22 power22 22 494 8 cases22 323 = true := by
  decide +kernel

private theorem group22_scales : ∀ scale ∈ divisorChoices extra22,
    checkScale base22 power22 22 494 8 cases22 scale = true := by
  intro s hs
  have he : divisorChoices extra22 = [1, 19, 17, 323] := by decide +kernel
  rw [he] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · exact group22_scale1
  · exact group22_scale19
  · exact group22_scale17
  · exact group22_scale323

private theorem certified21 {d j : ℕ} (hd : d ∣ 232792560) (hj : j < 21) (hb : 494 < d-j)
    (hc : (Nat.primesLE 21).card ≤ ((Finset.range 21).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 21)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 21, p ^ Nat.log p 232792582) = power22 := by
    decide +kernel
  have h := group22_scales
  rw [← hpow] at h
  have hcap : (base22.map fun a => a.1^a.2).prod * (extra22.map fun a => a.1^a.2).prod = 232792560 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base22) (extra := extra22) (B := 232792582)
    (N := 22) (bound := 494) (cutoff := 8) (cases := cases22)
    (P := Nat.primesLE 21) (n := 21) (b := 494)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified22 {d j : ℕ} (hd : d ∣ 232792560) (hj : j < 22) (hb : 714 < d-j)
    (hc : (Nat.primesLE 22).card ≤ ((Finset.range 22).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 22)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 22, p ^ Nat.log p 232792582) = power22 := by
    decide +kernel
  have h := group22_scales
  rw [← hpow] at h
  have hcap : (base22.map fun a => a.1^a.2).prod * (extra22.map fun a => a.1^a.2).prod = 232792560 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base22) (extra := extra22) (B := 232792582)
    (N := 22) (bound := 494) (cutoff := 8) (cases := cases22)
    (P := Nat.primesLE 22) (n := 22) (b := 714)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private def base28 : List (ℕ × ℕ) := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)]
private def extra28 : List (ℕ × ℕ) := [(17, 1), (19, 1), (23, 1)]
private def cases28 : List (ℕ × ℕ × List ℕ) := [(23, 714, []), (24, 714, []), (25, 714, []), (26, 825, []), (27, 832, [874]), (28, 1078, [])]
private def power28 : ℕ := 2324523184188018520426945907757935801898483846092204072296881833957566609096704000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale1 :
    checkScale base28 power28 28 714 9 cases28 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale23 :
    checkScale base28 power28 28 714 9 cases28 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale19 :
    checkScale base28 power28 28 714 9 cases28 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale437 :
    checkScale base28 power28 28 714 9 cases28 437 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale17 :
    checkScale base28 power28 28 714 9 cases28 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale391 :
    checkScale base28 power28 28 714 9 cases28 391 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale323 :
    checkScale base28 power28 28 714 9 cases28 323 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group28_scale7429 :
    checkScale base28 power28 28 714 9 cases28 7429 = true := by
  decide +kernel

private theorem group28_scales : ∀ scale ∈ divisorChoices extra28,
    checkScale base28 power28 28 714 9 cases28 scale = true := by
  intro s hs
  have he : divisorChoices extra28 = [1, 23, 19, 437, 17, 391, 323, 7429] := by decide +kernel
  rw [he] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group28_scale1
  · exact group28_scale23
  · exact group28_scale19
  · exact group28_scale437
  · exact group28_scale17
  · exact group28_scale391
  · exact group28_scale323
  · exact group28_scale7429

private theorem certified23 {d j : ℕ} (hd : d ∣ 80313433200) (hj : j < 23) (hb : 714 < d-j)
    (hc : (Nat.primesLE 23).card ≤ ((Finset.range 23).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 23)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 23, p ^ Nat.log p 80313433228) = power28 := by
    decide +kernel
  have h := group28_scales
  rw [← hpow] at h
  have hcap : (base28.map fun a => a.1^a.2).prod * (extra28.map fun a => a.1^a.2).prod = 80313433200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base28) (extra := extra28) (B := 80313433228)
    (N := 28) (bound := 714) (cutoff := 9) (cases := cases28)
    (P := Nat.primesLE 23) (n := 23) (b := 714)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified24 {d j : ℕ} (hd : d ∣ 80313433200) (hj : j < 24) (hb : 714 < d-j)
    (hc : (Nat.primesLE 24).card ≤ ((Finset.range 24).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 24)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 24, p ^ Nat.log p 80313433228) = power28 := by
    decide +kernel
  have h := group28_scales
  rw [← hpow] at h
  have hcap : (base28.map fun a => a.1^a.2).prod * (extra28.map fun a => a.1^a.2).prod = 80313433200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base28) (extra := extra28) (B := 80313433228)
    (N := 28) (bound := 714) (cutoff := 9) (cases := cases28)
    (P := Nat.primesLE 24) (n := 24) (b := 714)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified25 {d j : ℕ} (hd : d ∣ 80313433200) (hj : j < 25) (hb : 714 < d-j)
    (hc : (Nat.primesLE 25).card ≤ ((Finset.range 25).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 25)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 25, p ^ Nat.log p 80313433228) = power28 := by
    decide +kernel
  have h := group28_scales
  rw [← hpow] at h
  have hcap : (base28.map fun a => a.1^a.2).prod * (extra28.map fun a => a.1^a.2).prod = 80313433200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base28) (extra := extra28) (B := 80313433228)
    (N := 28) (bound := 714) (cutoff := 9) (cases := cases28)
    (P := Nat.primesLE 25) (n := 25) (b := 714)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified26 {d j : ℕ} (hd : d ∣ 80313433200) (hj : j < 26) (hb : 825 < d-j)
    (hc : (Nat.primesLE 26).card ≤ ((Finset.range 26).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 26)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 26, p ^ Nat.log p 80313433228) = power28 := by
    decide +kernel
  have h := group28_scales
  rw [← hpow] at h
  have hcap : (base28.map fun a => a.1^a.2).prod * (extra28.map fun a => a.1^a.2).prod = 80313433200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base28) (extra := extra28) (B := 80313433228)
    (N := 28) (bound := 714) (cutoff := 9) (cases := cases28)
    (P := Nat.primesLE 26) (n := 26) (b := 825)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified27 {d j : ℕ} (hd : d ∣ 80313433200) (hj : j < 27) (hb : 832 < d-j)
    (hc : (Nat.primesLE 27).card ≤ ((Finset.range 27).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 27)).card) : d-j ∈ ([874] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 27, p ^ Nat.log p 80313433228) = power28 := by
    decide +kernel
  have h := group28_scales
  rw [← hpow] at h
  have hcap : (base28.map fun a => a.1^a.2).prod * (extra28.map fun a => a.1^a.2).prod = 80313433200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base28) (extra := extra28) (B := 80313433228)
    (N := 28) (bound := 714) (cutoff := 9) (cases := cases28)
    (P := Nat.primesLE 27) (n := 27) (b := 832)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified28 {d j : ℕ} (hd : d ∣ 80313433200) (hj : j < 28) (hb : 1078 < d-j)
    (hc : (Nat.primesLE 28).card ≤ ((Finset.range 28).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 28)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 28, p ^ Nat.log p 80313433228) = power28 := by
    decide +kernel
  have h := group28_scales
  rw [← hpow] at h
  have hcap : (base28.map fun a => a.1^a.2).prod * (extra28.map fun a => a.1^a.2).prod = 80313433200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base28) (extra := extra28) (B := 80313433228)
    (N := 28) (bound := 714) (cutoff := 9) (cases := cases28)
    (P := Nat.primesLE 28) (n := 28) (b := 1078)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private def base30 : List (ℕ × ℕ) := [(2, 4), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)]
private def extra30 : List (ℕ × ℕ) := [(17, 1), (19, 1), (23, 1), (29, 1)]
private def cases30 : List (ℕ × ℕ × List ℕ) := [(29, 1078, [1444]), (30, 1078, [1443, 1444])]
private def power30 : ℕ := 288952439881188793665532036693110873242256393336623047485349244145646007490173429943909616675638686515200000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale1 :
    checkScale base30 power30 30 1078 10 cases30 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale29 :
    checkScale base30 power30 30 1078 10 cases30 29 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale23 :
    checkScale base30 power30 30 1078 10 cases30 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale667 :
    checkScale base30 power30 30 1078 10 cases30 667 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale19 :
    checkScale base30 power30 30 1078 10 cases30 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale551 :
    checkScale base30 power30 30 1078 10 cases30 551 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale437 :
    checkScale base30 power30 30 1078 10 cases30 437 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale12673 :
    checkScale base30 power30 30 1078 10 cases30 12673 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale17 :
    checkScale base30 power30 30 1078 10 cases30 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale493 :
    checkScale base30 power30 30 1078 10 cases30 493 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale391 :
    checkScale base30 power30 30 1078 10 cases30 391 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale11339 :
    checkScale base30 power30 30 1078 10 cases30 11339 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale323 :
    checkScale base30 power30 30 1078 10 cases30 323 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale9367 :
    checkScale base30 power30 30 1078 10 cases30 9367 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale7429 :
    checkScale base30 power30 30 1078 10 cases30 7429 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group30_scale215441 :
    checkScale base30 power30 30 1078 10 cases30 215441 = true := by
  decide +kernel

private theorem group30_scales : ∀ scale ∈ divisorChoices extra30,
    checkScale base30 power30 30 1078 10 cases30 scale = true := by
  intro s hs
  have he : divisorChoices extra30 = [1, 29, 23, 667, 19, 551, 437, 12673, 17, 493, 391, 11339, 323, 9367, 7429, 215441] := by decide +kernel
  rw [he] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group30_scale1
  · exact group30_scale29
  · exact group30_scale23
  · exact group30_scale667
  · exact group30_scale19
  · exact group30_scale551
  · exact group30_scale437
  · exact group30_scale12673
  · exact group30_scale17
  · exact group30_scale493
  · exact group30_scale391
  · exact group30_scale11339
  · exact group30_scale323
  · exact group30_scale9367
  · exact group30_scale7429
  · exact group30_scale215441

private theorem certified29 {d j : ℕ} (hd : d ∣ 2329089562800) (hj : j < 29) (hb : 1078 < d-j)
    (hc : (Nat.primesLE 29).card ≤ ((Finset.range 29).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 29)).card) : d-j ∈ ([1444] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 29, p ^ Nat.log p 2329089562830) = power30 := by
    decide +kernel
  have h := group30_scales
  rw [← hpow] at h
  have hcap : (base30.map fun a => a.1^a.2).prod * (extra30.map fun a => a.1^a.2).prod = 2329089562800 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base30) (extra := extra30) (B := 2329089562830)
    (N := 30) (bound := 1078) (cutoff := 10) (cases := cases30)
    (P := Nat.primesLE 29) (n := 29) (b := 1078)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified30 {d j : ℕ} (hd : d ∣ 2329089562800) (hj : j < 30) (hb : 1078 < d-j)
    (hc : (Nat.primesLE 30).card ≤ ((Finset.range 30).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 30)).card) : d-j ∈ ([1443, 1444] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 30, p ^ Nat.log p 2329089562830) = power30 := by
    decide +kernel
  have h := group30_scales
  rw [← hpow] at h
  have hcap : (base30.map fun a => a.1^a.2).prod * (extra30.map fun a => a.1^a.2).prod = 2329089562800 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base30) (extra := extra30) (B := 2329089562830)
    (N := 30) (bound := 1078) (cutoff := 10) (cases := cases30)
    (P := Nat.primesLE 30) (n := 30) (b := 1078)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private def base36 : List (ℕ × ℕ) := [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)]
private def extra36 : List (ℕ × ℕ) := [(17, 1), (19, 1), (23, 1), (29, 1), (31, 1)]
private def cases36 : List (ℕ × ℕ × List ℕ) := [(31, 1078, []), (32, 1425, []), (33, 1440, []), (34, 1440, [2175]), (35, 1856, [2174, 2175, 2176]), (36, 2175, [2176])]
private def power36 : ℕ := 1561936508548731816275549383722932562193941587664390684145126152768284661625930298091729442172216209596281177220303571144118422732800000000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale1 :
    checkScale base36 power36 36 1078 11 cases36 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale31 :
    checkScale base36 power36 36 1078 11 cases36 31 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale29 :
    checkScale base36 power36 36 1078 11 cases36 29 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale899 :
    checkScale base36 power36 36 1078 11 cases36 899 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale23 :
    checkScale base36 power36 36 1078 11 cases36 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale713 :
    checkScale base36 power36 36 1078 11 cases36 713 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale667 :
    checkScale base36 power36 36 1078 11 cases36 667 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale20677 :
    checkScale base36 power36 36 1078 11 cases36 20677 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale19 :
    checkScale base36 power36 36 1078 11 cases36 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale589 :
    checkScale base36 power36 36 1078 11 cases36 589 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale551 :
    checkScale base36 power36 36 1078 11 cases36 551 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale17081 :
    checkScale base36 power36 36 1078 11 cases36 17081 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale437 :
    checkScale base36 power36 36 1078 11 cases36 437 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale13547 :
    checkScale base36 power36 36 1078 11 cases36 13547 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale12673 :
    checkScale base36 power36 36 1078 11 cases36 12673 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale392863 :
    checkScale base36 power36 36 1078 11 cases36 392863 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale17 :
    checkScale base36 power36 36 1078 11 cases36 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale527 :
    checkScale base36 power36 36 1078 11 cases36 527 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale493 :
    checkScale base36 power36 36 1078 11 cases36 493 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale15283 :
    checkScale base36 power36 36 1078 11 cases36 15283 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale391 :
    checkScale base36 power36 36 1078 11 cases36 391 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale12121 :
    checkScale base36 power36 36 1078 11 cases36 12121 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale11339 :
    checkScale base36 power36 36 1078 11 cases36 11339 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale351509 :
    checkScale base36 power36 36 1078 11 cases36 351509 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale323 :
    checkScale base36 power36 36 1078 11 cases36 323 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale10013 :
    checkScale base36 power36 36 1078 11 cases36 10013 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale9367 :
    checkScale base36 power36 36 1078 11 cases36 9367 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale290377 :
    checkScale base36 power36 36 1078 11 cases36 290377 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale7429 :
    checkScale base36 power36 36 1078 11 cases36 7429 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale230299 :
    checkScale base36 power36 36 1078 11 cases36 230299 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale215441 :
    checkScale base36 power36 36 1078 11 cases36 215441 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group36_scale6678671 :
    checkScale base36 power36 36 1078 11 cases36 6678671 = true := by
  decide +kernel

private theorem group36_scales : ∀ scale ∈ divisorChoices extra36,
    checkScale base36 power36 36 1078 11 cases36 scale = true := by
  intro s hs
  have he : divisorChoices extra36 = [1, 31, 29, 899, 23, 713, 667, 20677, 19, 589, 551, 17081, 437, 13547, 12673, 392863, 17, 527, 493, 15283, 391, 12121, 11339, 351509, 323, 10013, 9367, 290377, 7429, 230299, 215441, 6678671] := by decide +kernel
  rw [he] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group36_scale1
  · exact group36_scale31
  · exact group36_scale29
  · exact group36_scale899
  · exact group36_scale23
  · exact group36_scale713
  · exact group36_scale667
  · exact group36_scale20677
  · exact group36_scale19
  · exact group36_scale589
  · exact group36_scale551
  · exact group36_scale17081
  · exact group36_scale437
  · exact group36_scale13547
  · exact group36_scale12673
  · exact group36_scale392863
  · exact group36_scale17
  · exact group36_scale527
  · exact group36_scale493
  · exact group36_scale15283
  · exact group36_scale391
  · exact group36_scale12121
  · exact group36_scale11339
  · exact group36_scale351509
  · exact group36_scale323
  · exact group36_scale10013
  · exact group36_scale9367
  · exact group36_scale290377
  · exact group36_scale7429
  · exact group36_scale230299
  · exact group36_scale215441
  · exact group36_scale6678671

private theorem certified31 {d j : ℕ} (hd : d ∣ 144403552893600) (hj : j < 31) (hb : 1078 < d-j)
    (hc : (Nat.primesLE 31).card ≤ ((Finset.range 31).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 31)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 31, p ^ Nat.log p 144403552893636) = power36 := by
    decide +kernel
  have h := group36_scales
  rw [← hpow] at h
  have hcap : (base36.map fun a => a.1^a.2).prod * (extra36.map fun a => a.1^a.2).prod = 144403552893600 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base36) (extra := extra36) (B := 144403552893636)
    (N := 36) (bound := 1078) (cutoff := 11) (cases := cases36)
    (P := Nat.primesLE 31) (n := 31) (b := 1078)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified32 {d j : ℕ} (hd : d ∣ 144403552893600) (hj : j < 32) (hb : 1425 < d-j)
    (hc : (Nat.primesLE 32).card ≤ ((Finset.range 32).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 32)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 32, p ^ Nat.log p 144403552893636) = power36 := by
    decide +kernel
  have h := group36_scales
  rw [← hpow] at h
  have hcap : (base36.map fun a => a.1^a.2).prod * (extra36.map fun a => a.1^a.2).prod = 144403552893600 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base36) (extra := extra36) (B := 144403552893636)
    (N := 36) (bound := 1078) (cutoff := 11) (cases := cases36)
    (P := Nat.primesLE 32) (n := 32) (b := 1425)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified33 {d j : ℕ} (hd : d ∣ 144403552893600) (hj : j < 33) (hb : 1440 < d-j)
    (hc : (Nat.primesLE 33).card ≤ ((Finset.range 33).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 33)).card) : d-j ∈ ([] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 33, p ^ Nat.log p 144403552893636) = power36 := by
    decide +kernel
  have h := group36_scales
  rw [← hpow] at h
  have hcap : (base36.map fun a => a.1^a.2).prod * (extra36.map fun a => a.1^a.2).prod = 144403552893600 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base36) (extra := extra36) (B := 144403552893636)
    (N := 36) (bound := 1078) (cutoff := 11) (cases := cases36)
    (P := Nat.primesLE 33) (n := 33) (b := 1440)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified34 {d j : ℕ} (hd : d ∣ 144403552893600) (hj : j < 34) (hb : 1440 < d-j)
    (hc : (Nat.primesLE 34).card ≤ ((Finset.range 34).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 34)).card) : d-j ∈ ([2175] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 34, p ^ Nat.log p 144403552893636) = power36 := by
    decide +kernel
  have h := group36_scales
  rw [← hpow] at h
  have hcap : (base36.map fun a => a.1^a.2).prod * (extra36.map fun a => a.1^a.2).prod = 144403552893600 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base36) (extra := extra36) (B := 144403552893636)
    (N := 36) (bound := 1078) (cutoff := 11) (cases := cases36)
    (P := Nat.primesLE 34) (n := 34) (b := 1440)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified35 {d j : ℕ} (hd : d ∣ 144403552893600) (hj : j < 35) (hb : 1856 < d-j)
    (hc : (Nat.primesLE 35).card ≤ ((Finset.range 35).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 35)).card) : d-j ∈ ([2174, 2175, 2176] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 35, p ^ Nat.log p 144403552893636) = power36 := by
    decide +kernel
  have h := group36_scales
  rw [← hpow] at h
  have hcap : (base36.map fun a => a.1^a.2).prod * (extra36.map fun a => a.1^a.2).prod = 144403552893600 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base36) (extra := extra36) (B := 144403552893636)
    (N := 36) (bound := 1078) (cutoff := 11) (cases := cases36)
    (P := Nat.primesLE 35) (n := 35) (b := 1856)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified36 {d j : ℕ} (hd : d ∣ 144403552893600) (hj : j < 36) (hb : 2175 < d-j)
    (hc : (Nat.primesLE 36).card ≤ ((Finset.range 36).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 36)).card) : d-j ∈ ([2176] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 36, p ^ Nat.log p 144403552893636) = power36 := by
    decide +kernel
  have h := group36_scales
  rw [← hpow] at h
  have hcap : (base36.map fun a => a.1^a.2).prod * (extra36.map fun a => a.1^a.2).prod = 144403552893600 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base36) (extra := extra36) (B := 144403552893636)
    (N := 36) (bound := 1078) (cutoff := 11) (cases := cases36)
    (P := Nat.primesLE 36) (n := 36) (b := 2175)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private def base39 : List (ℕ × ℕ) := [(2, 5), (3, 3), (5, 2), (7, 1), (11, 1), (13, 1)]
private def extra39 : List (ℕ × ℕ) := [(17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1)]
private def cases39 : List (ℕ × ℕ × List ℕ) := [(37, 2175, [2871]), (38, 2175, [2870, 2871]), (39, 2175, [2869, 2870, 2871])]
private def power39 : ℕ := 1085656840335851709219477231565820164258173284880150143809704150646012859719595604452520483044819293240719411634588664235671493173526768194487335309358456027217920000000000000000000000

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale1 :
    checkScale base39 power39 39 2175 12 cases39 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale37 :
    checkScale base39 power39 39 2175 12 cases39 37 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale31 :
    checkScale base39 power39 39 2175 12 cases39 31 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale1147 :
    checkScale base39 power39 39 2175 12 cases39 1147 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale29 :
    checkScale base39 power39 39 2175 12 cases39 29 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale1073 :
    checkScale base39 power39 39 2175 12 cases39 1073 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale899 :
    checkScale base39 power39 39 2175 12 cases39 899 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale33263 :
    checkScale base39 power39 39 2175 12 cases39 33263 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale23 :
    checkScale base39 power39 39 2175 12 cases39 23 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale851 :
    checkScale base39 power39 39 2175 12 cases39 851 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale713 :
    checkScale base39 power39 39 2175 12 cases39 713 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale26381 :
    checkScale base39 power39 39 2175 12 cases39 26381 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale667 :
    checkScale base39 power39 39 2175 12 cases39 667 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale24679 :
    checkScale base39 power39 39 2175 12 cases39 24679 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale20677 :
    checkScale base39 power39 39 2175 12 cases39 20677 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale765049 :
    checkScale base39 power39 39 2175 12 cases39 765049 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale19 :
    checkScale base39 power39 39 2175 12 cases39 19 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale703 :
    checkScale base39 power39 39 2175 12 cases39 703 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale589 :
    checkScale base39 power39 39 2175 12 cases39 589 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale21793 :
    checkScale base39 power39 39 2175 12 cases39 21793 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale551 :
    checkScale base39 power39 39 2175 12 cases39 551 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale20387 :
    checkScale base39 power39 39 2175 12 cases39 20387 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale17081 :
    checkScale base39 power39 39 2175 12 cases39 17081 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale631997 :
    checkScale base39 power39 39 2175 12 cases39 631997 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale437 :
    checkScale base39 power39 39 2175 12 cases39 437 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale16169 :
    checkScale base39 power39 39 2175 12 cases39 16169 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale13547 :
    checkScale base39 power39 39 2175 12 cases39 13547 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale501239 :
    checkScale base39 power39 39 2175 12 cases39 501239 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale12673 :
    checkScale base39 power39 39 2175 12 cases39 12673 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale468901 :
    checkScale base39 power39 39 2175 12 cases39 468901 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale392863 :
    checkScale base39 power39 39 2175 12 cases39 392863 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale14535931 :
    checkScale base39 power39 39 2175 12 cases39 14535931 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale17 :
    checkScale base39 power39 39 2175 12 cases39 17 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale629 :
    checkScale base39 power39 39 2175 12 cases39 629 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale527 :
    checkScale base39 power39 39 2175 12 cases39 527 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale19499 :
    checkScale base39 power39 39 2175 12 cases39 19499 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale493 :
    checkScale base39 power39 39 2175 12 cases39 493 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale18241 :
    checkScale base39 power39 39 2175 12 cases39 18241 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale15283 :
    checkScale base39 power39 39 2175 12 cases39 15283 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale565471 :
    checkScale base39 power39 39 2175 12 cases39 565471 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale391 :
    checkScale base39 power39 39 2175 12 cases39 391 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale14467 :
    checkScale base39 power39 39 2175 12 cases39 14467 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale12121 :
    checkScale base39 power39 39 2175 12 cases39 12121 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale448477 :
    checkScale base39 power39 39 2175 12 cases39 448477 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale11339 :
    checkScale base39 power39 39 2175 12 cases39 11339 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale419543 :
    checkScale base39 power39 39 2175 12 cases39 419543 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale351509 :
    checkScale base39 power39 39 2175 12 cases39 351509 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale13005833 :
    checkScale base39 power39 39 2175 12 cases39 13005833 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale323 :
    checkScale base39 power39 39 2175 12 cases39 323 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale11951 :
    checkScale base39 power39 39 2175 12 cases39 11951 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale10013 :
    checkScale base39 power39 39 2175 12 cases39 10013 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale370481 :
    checkScale base39 power39 39 2175 12 cases39 370481 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale9367 :
    checkScale base39 power39 39 2175 12 cases39 9367 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale346579 :
    checkScale base39 power39 39 2175 12 cases39 346579 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale290377 :
    checkScale base39 power39 39 2175 12 cases39 290377 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale10743949 :
    checkScale base39 power39 39 2175 12 cases39 10743949 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale7429 :
    checkScale base39 power39 39 2175 12 cases39 7429 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale274873 :
    checkScale base39 power39 39 2175 12 cases39 274873 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale230299 :
    checkScale base39 power39 39 2175 12 cases39 230299 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale8521063 :
    checkScale base39 power39 39 2175 12 cases39 8521063 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale215441 :
    checkScale base39 power39 39 2175 12 cases39 215441 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale7971317 :
    checkScale base39 power39 39 2175 12 cases39 7971317 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale6678671 :
    checkScale base39 power39 39 2175 12 cases39 6678671 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem group39_scale247110827 :
    checkScale base39 power39 39 2175 12 cases39 247110827 = true := by
  decide +kernel

private theorem group39_scales : ∀ scale ∈ divisorChoices extra39,
    checkScale base39 power39 39 2175 12 cases39 scale = true := by
  intro s hs
  have he : divisorChoices extra39 = [1, 37, 31, 1147, 29, 1073, 899, 33263, 23, 851, 713, 26381, 667, 24679, 20677, 765049, 19, 703, 589, 21793, 551, 20387, 17081, 631997, 437, 16169, 13547, 501239, 12673, 468901, 392863, 14535931, 17, 629, 527, 19499, 493, 18241, 15283, 565471, 391, 14467, 12121, 448477, 11339, 419543, 351509, 13005833, 323, 11951, 10013, 370481, 9367, 346579, 290377, 10743949, 7429, 274873, 230299, 8521063, 215441, 7971317, 6678671, 247110827] := by decide +kernel
  rw [he] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact group39_scale1
  · exact group39_scale37
  · exact group39_scale31
  · exact group39_scale1147
  · exact group39_scale29
  · exact group39_scale1073
  · exact group39_scale899
  · exact group39_scale33263
  · exact group39_scale23
  · exact group39_scale851
  · exact group39_scale713
  · exact group39_scale26381
  · exact group39_scale667
  · exact group39_scale24679
  · exact group39_scale20677
  · exact group39_scale765049
  · exact group39_scale19
  · exact group39_scale703
  · exact group39_scale589
  · exact group39_scale21793
  · exact group39_scale551
  · exact group39_scale20387
  · exact group39_scale17081
  · exact group39_scale631997
  · exact group39_scale437
  · exact group39_scale16169
  · exact group39_scale13547
  · exact group39_scale501239
  · exact group39_scale12673
  · exact group39_scale468901
  · exact group39_scale392863
  · exact group39_scale14535931
  · exact group39_scale17
  · exact group39_scale629
  · exact group39_scale527
  · exact group39_scale19499
  · exact group39_scale493
  · exact group39_scale18241
  · exact group39_scale15283
  · exact group39_scale565471
  · exact group39_scale391
  · exact group39_scale14467
  · exact group39_scale12121
  · exact group39_scale448477
  · exact group39_scale11339
  · exact group39_scale419543
  · exact group39_scale351509
  · exact group39_scale13005833
  · exact group39_scale323
  · exact group39_scale11951
  · exact group39_scale10013
  · exact group39_scale370481
  · exact group39_scale9367
  · exact group39_scale346579
  · exact group39_scale290377
  · exact group39_scale10743949
  · exact group39_scale7429
  · exact group39_scale274873
  · exact group39_scale230299
  · exact group39_scale8521063
  · exact group39_scale215441
  · exact group39_scale7971317
  · exact group39_scale6678671
  · exact group39_scale247110827

private theorem certified37 {d j : ℕ} (hd : d ∣ 5342931457063200) (hj : j < 37) (hb : 2175 < d-j)
    (hc : (Nat.primesLE 37).card ≤ ((Finset.range 37).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 37)).card) : d-j ∈ ([2871] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 37, p ^ Nat.log p 5342931457063239) = power39 := by
    decide +kernel
  have h := group39_scales
  rw [← hpow] at h
  have hcap : (base39.map fun a => a.1^a.2).prod * (extra39.map fun a => a.1^a.2).prod = 5342931457063200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base39) (extra := extra39) (B := 5342931457063239)
    (N := 39) (bound := 2175) (cutoff := 12) (cases := cases39)
    (P := Nat.primesLE 37) (n := 37) (b := 2175)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified38 {d j : ℕ} (hd : d ∣ 5342931457063200) (hj : j < 38) (hb : 2175 < d-j)
    (hc : (Nat.primesLE 38).card ≤ ((Finset.range 38).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 38)).card) : d-j ∈ ([2870, 2871] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 38, p ^ Nat.log p 5342931457063239) = power39 := by
    decide +kernel
  have h := group39_scales
  rw [← hpow] at h
  have hcap : (base39.map fun a => a.1^a.2).prod * (extra39.map fun a => a.1^a.2).prod = 5342931457063200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base39) (extra := extra39) (B := 5342931457063239)
    (N := 39) (bound := 2175) (cutoff := 12) (cases := cases39)
    (P := Nat.primesLE 38) (n := 38) (b := 2175)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

private theorem certified39 {d j : ℕ} (hd : d ∣ 5342931457063200) (hj : j < 39) (hb : 2175 < d-j)
    (hc : (Nat.primesLE 39).card ≤ ((Finset.range 39).filter
      (fun k => (d-j+k).primeFactors ⊆ Nat.primesLE 39)).card) : d-j ∈ ([2869, 2870, 2871] : List ℕ) := by
  have hpow : (∏ p ∈ Nat.primesLE 39, p ^ Nat.log p 5342931457063239) = power39 := by
    decide +kernel
  have h := group39_scales
  rw [← hpow] at h
  have hcap : (base39.map fun a => a.1^a.2).prod * (extra39.map fun a => a.1^a.2).prod = 5342931457063200 := by
    decide +kernel
  refine checkedGroup_excludes_bounded (base := base39) (extra := extra39) (B := 5342931457063239)
    (N := 39) (bound := 2175) (cutoff := 12) (cases := cases39)
    (P := Nat.primesLE 39) (n := 39) (b := 2175)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide) (by decide +kernel) (by rw [hcap]; decide) (by rw [hcap])
    h hj (by rwa [hcap]) (by decide +kernel) (by decide) (by decide) hb hc

end A325480Replay

open A325480Replay OMA.S_oeis_a325480

private theorem certified_divisor_scan : A325480WindowReduction.DivisorScan := by
  intro i hi hil d j
  dsimp only
  intro hd hj hb hc
  have hlen : terms.length = 37 := by decide
  have hhi : i < 37 := by simpa only [hlen] using hil
  interval_cases i
  · have h := certified21 hd hj hb hc
    simp at h
  · have h := certified22 hd hj hb hc
    simp at h
  · have h := certified23 hd hj hb hc
    simp at h
  · have h := certified24 hd hj hb hc
    simp at h
  · have h := certified25 hd hj hb hc
    simp at h
  · have h := certified26 hd hj hb hc
    simp at h
  · have h := certified27 hd hj hb hc
    rw [List.mem_singleton] at h
    rw [h]
    decide
  · have h := certified28 hd hj hb hc
    simp at h
  · have h := certified29 hd hj hb hc
    rw [List.mem_singleton] at h
    rw [h]
    decide
  · have h := certified30 hd hj hb hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rw [h] <;> decide
  · have h := certified31 hd hj hb hc
    simp at h
  · have h := certified32 hd hj hb hc
    simp at h
  · have h := certified33 hd hj hb hc
    simp at h
  · have h := certified34 hd hj hb hc
    rw [List.mem_singleton] at h
    rw [h]
    decide
  · have h := certified35 hd hj hb hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h] <;> decide
  · have h := certified36 hd hj hb hc
    rw [List.mem_singleton] at h
    rw [h]
    decide
  · have h := certified37 hd hj hb hc
    rw [List.mem_singleton] at h
    rw [h]
    decide
  · have h := certified38 hd hj hb hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h <;> rw [h] <;> decide
  · have h := certified39 hd hj hb hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with h | h | h <;> rw [h] <;> decide


/-!
# Finite modular tests for consecutive smooth integers

Source: https://oeis.org/A325480
Credit: @parton69 (Codex, gpt-6).
The owner equations come from the reductions of @TunaTuskW and @parton69.
The smooth-entry argument uses @kjeisy note #773880 and @tannerbahora note #778325.

Each state records the offsets of selected prime owners relative to the
owner of 2 and a bit set of viable translations modulo 47. For each owner,
its visible prime valuations are determined by distances to selected owners.
The width of the window bounds the remaining valuations. Local discrete
logarithms rule out inconsistent exponent residues and constrain the
translation. The packed logarithm tables are checked by the kernel on
one period, and the proof below shows that each update preserves any
actual layout. Each seed fixes the relative position of the owners of 2 and 3.
-/

namespace A325480Modular

private def period (p M : ℕ) : ℕ :=
  ((List.range M).findIdx fun i => p^(i+1) % M == 1) + 1

private theorem unit_pow_test {p M k : ℕ} (hm : 1 < M) (hcop : p.Coprime M) :
    ZMod.unitOfCoprime p hcop ^ k = 1 ↔ p^k % M = 1 := by
  rw [← Nat.mod_eq_of_lt hm, ← Nat.ModEq, ← ZMod.natCast_eq_natCast_iff]
  constructor
  · intro h
    have he := congrArg (fun u : (ZMod M)ˣ => (u : ZMod M)) h
    simpa using he
  · intro h
    apply Units.val_injective
    simpa using h

private theorem rank_period_eq_order {p M : ℕ} (hm : 1 < M) (hcop : p.Coprime M) :
    period p M = orderOf (ZMod.unitOfCoprime p hcop) := by
  let u := ZMod.unitOfCoprime p hcop
  let L := orderOf u
  have hL : 0 < L := by
    have hu : u^M.totient = 1 := ZMod.pow_totient u
    exact (isOfFinOrder_iff_pow_eq_one.mpr ⟨_,Nat.totient_pos.mpr (by omega),hu⟩).orderOf_pos
  have hb : L ≤ M :=
    (Nat.le_of_dvd (Nat.totient_pos.mpr (by omega))
      (orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_totient u))).trans (Nat.totient_le _)
  have he : (List.range M).findIdx (fun i => p^(i+1) % M == 1) = L-1 := by
    apply (List.findIdx_eq (by simp; omega)).mpr
    constructor
    · simpa only [List.getElem_range, beq_iff_eq, Nat.sub_add_cancel hL] using
        (unit_pow_test hm hcop).mp (pow_orderOf_eq_one u)
    · intro j hj
      simp only [List.getElem_range, beq_eq_false_iff_ne]
      intro hj'
      have hd : L ∣ j+1 := orderOf_dvd_iff_pow_eq_one.mpr ((unit_pow_test hm hcop).mpr hj')
      have h := Nat.le_of_dvd (by omega : 0 < j+1) hd
      omega
  rw [period, he, Nat.sub_add_cancel hL]

private def readRank (table r : ℕ) : ℕ := (table >>> (11*r)) % 2048

private def validRankTable (p m T table : ℕ) : Bool :=
  1 < m && 0 < T && p^T % m == 1 &&
    (List.range T).all fun e => readRank table (p^e%m) == e

private theorem reduce_pow_period {p m T : ℕ} (h : p^T ≡ 1 [MOD m]) (a : ℕ) :
    p^a ≡ p^(a%T) [MOD m] := by
  have hh := (Nat.ModEq.refl (p^(a%T))).mul (h.pow (a/T))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at hh
  exact hh

private theorem validRankTable_read {p m T table a : ℕ}
    (h : validRankTable p m T table = true) : readRank table (p^a%m) = a%T := by
  unfold validRankTable at h
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨hm,hT⟩,hp⟩,ht⟩ := h
  have hperiod : p^T ≡ 1 [MOD m] := by
    change p^T%m = 1%m
    rwa [Nat.mod_eq_of_lt hm]
  have he := (List.all_eq_true.mp ht) (a%T) (List.mem_range.mpr (Nat.mod_lt _ hT))
  rw [show p^a%m=p^(a%T)%m from reduce_pow_period hperiod a]
  simpa only [beq_iff_eq] using he

/-- Table records are `(modulus, period, packed ranks)`, with 11 bits per residue. -/
private def tables2 : List (ℕ × ℕ × ℕ) :=
  [
    (3, 2, 4196351),
    (5, 4, 35210146088959),
    (7, 3, 151115691475799600269311),
    (9, 6, 929210534494514807637542911),
    (11, 10, 6494174954482723007002711938828287),
    (13, 12, 32685729402164760170358329725708696291327),
    (17, 8, 383404470772929272848087312138665456151982662972606463),
    (19, 18, 3617572577513530158095951564195315731740137633691547773962239),
    (23, 11, 14474011154663704487613609451900822161314094351223260472553053903323849033727),
    (25, 20, 296587082760690856056225095202460606375431823462851977579323175926665115917617151),
    (27, 18, 1119645044870267824550921565346257873127325317517377638145262333577008935051402445588479),
    (29, 28, 7304558744895370119060069373337333480878059838862591244739957329831010079283153527852096292863),
    (31, 5, 4479489484355608421114884561136888556243290994273618545425665018325952305698479426803571938376896481279),
    (37, 36, 2906528697287221286467026950792949244328006969894650373935413125245069932286892456330855837785908927676402540866894301183),
    (47, 23, 429049853758138837611076044844838741824949984840343321006824928989212292093366922791176566139784374515487856535744086170996159535120011323103422568416151551),
    (49, 21, 1799565092538268981744119497520813959010180046950277343445759053936142945966474306339058688697315760951313500345082080848785542556530546985525396718790358098511871),
    (81, 54, 217764784997554153105486289370983782364199942219291534815755958029579592509816962612570622857568993317311762937948996161319070901125927592609012956923677526669037812391909999406127431390138633932564252520481236150361630367571906566923762882575484672447492476211562495),
    (121, 110, 1259426676027454601179144861025229423908408041258336355352584100591122148623604384172127814944129047856573186299227862252159850099077258926603815707417463890737234938148407809999691051505433101167566485390940843656169264708675835731769051464821365279773437745692861561332730504311083565802798855525504764044084671549585261472316984077183318110095276355784767905686823176160714307886617930184788019199),
    (125, 100, 20141900822865461515249067354972409088792743412606121160032075004783212598489275436518626365356474853588848591303916154868124298477263475856923447902662823041454327749469510490073436075395600398813852593627676920063566082999078142058917847773440647994342532953077593894155754284219874924906394797876167577467692794335292031442285301101638601905132592625416119908530105707209543877696332850192560220503876183263231),
    (169, 156, 1569427919491899220699760046515098073324510429519609182115725238143922778998134316676852444369052243402638332724433977582658146855037215029344612794706006918651694339883328971028440733966823390243076360012345756780593239009077276468536386947101444302370063822865519285105833859014663433399508799682721816670851275355965010884939025054930145146944440743311531077030601293238104493635155998794174917896364297094168629246219202047231572414390930026341255166632827416288791043242544945769862267951688053725778859299989996271219922105819496534147675014953477081087),
    (289, 136, 31315072011549855505597219005898157328872862677178417194089783850193633129771146572409630365213241524320358614866060022202554830426019333078444857627698103892457555188812615618624129387058737440688277464551934338546508784351483002833131817465196843014955126530593193883244379826734858742857854961014536608099486924206481494815936897931513530726273957893546751220179828460265235942561627860338792681713535790680655736200574847474247694329311349833240648221214750026859764027533392998887539257288207271091384873893733090849258696648874188868475215507904414928198976012133505758166857994467936602738154145958957878252746813553925683440176316292452949038404377496748429964681781150480535298238319767220183308915130170730035647573613341208211815427166040452979784239402011935739430393467600999400397434679593405128147274337074055858664178137986886272934649811454099658865444670598333759219106973949856956113073792548028845752773150618264183096938732393913649151),
    (361, 342, 2051126157114604857166424720514489430541810318078896849687537772380317140016704106234870013109200619758581462130664812623092260033008295515635219999173944123770605815924185957647553996636726490264218230832088958994464384416318157633482321515180943263472878370902772486991775562598453660607465162090210167446322404042736602602138237596383138212410219314167301225691868903200531702094274676306421236913970532434030916109926423096478514368519253327060744262895179344817097443423101743330864306066665304640109882957851741002278581418404741537234766235615515337060855937762342633225406855200845416590393123726259199324825842853815143348843637651960614044712606359349836582203098657200638626787632479240027565077064099325138355020175944508258567050209338695409632814193615808401347000293980530599015197348499522980276167280275055067938757533562918671000217879502733197310455615506568980323658123873935219987688063618687435257826339802009547043422231458390002257317681073381938498105043387376709109570526590299856327634193517000563098639008720925335255700090897090434573842987338082107647532901508993942838517490249568147656631678610039944096977751608833006198172659838170293344953132569201061677500415),
    (529, 253, 493792817644681724864406340033190573552293901655280424974370068438827776390514277555183013774205170752504091778549789770079572823434663295608064525733932227720295031123479934358182836348505409662662899168938454762928832281750422318505070516608687835356293070451716231847574894806308732890541099560998718848112688252705034915483932762478526359190727545818084359389998157250197105857127558646377717376821069796009113503770226677905164113577517150963350093360995505846794420845394713047812118873381955220187060323230578606989887393938654169218518969150574201565812441797417392732851167611371015254945777929052566026522391122116491600793459285463500055248615023050775554921461678577570301316032038173640410485317088291995992841202604121628306512225129463476872226894825612551978332176938600238432139711121910704561181936702989976728354122763517957960338642308444277011743507870671826450914060603202060662088468333744935975788856076699905067193255385944256635329620011370385072633131390714696529678486713717140515817835444245864084001477797640931483355171953407878599824219100429955364995179369823103884222282334400438496817512926100382485455549489937980709144403751864772573970243503126721322777678611740988613845862862708539350996928024843286669314027303593029284948988021247535705783335126620376810380881774566728043007613991189174921640099722541348593164227621923628242343705300106701181151214228007657217832783142427737058455648992785192449311104313961108752463075500099084356252811577887975909456846783254190778334706995802291189340901483087271396941430467845970554453097942423471811925167351032282698824459649048807966030063016028863099850029545901790204616827290520164517749843120292455102761237516709115439956785799806018707702676017834001535338495),
    (841, 812, 1336283267531953311237041145119814407679852584726343043112421254632394501531642951464518882860436233842081142211795632731325800056955888321420169254336024486584141388592995677176629075238450887617869923645340856279697446048797602339287136060497698113863939611011263106366178920940063150925994089576818452573724768010679428789560937316525637560948414914462964586048271889326794080352962826338894031975572455546438137890862831490871947070272210763719365203427199421411448099354705937641699879631269535590573266349959776921358322913617217621804246736396045173545041608392891479097334758145458911169921086272675524635208664725025938715253659818056863189044421128732588688084622667592806320098731643294936169362527271700176806702901102952123006876318428949999187616103363660832874236128919063140561102069538173318537592095399652745215776347731195353206028718182775492229986265028780751801216472863559672744389721941947268646350845088908588021343836265490549415282785005639835067378796425969553925538335587389655652198984349286402888742131686480247801520922242970265918823593710487173364033396946925952137302989119949748878557932654652076615989096116199166950960187776468369175513691875461575279214121035401539024703478000975656898809168468508572066232270587680415900966273645365601679827608559757777879308324199611277588262807674613368355687601062087608896095914821868447488894376609185998576835581958183801292335977955707702318813071565662522266238661181693460112092459653191038573973155472945530206126622018743863389239030246733880282826469967771406018257058680384675598899665388524149597720071048222479368028694858549553584820275325570805635749237240842872418443646729443752689888978468161666850448727942622953699087690030100987285649944138258696058709050248638130050394317348742119228357435836456151082288323345360216007899173005816623823157801961473164429363573336569604800230975051681337039029469599215098684659074412939717600151132837299372241568765360416893620473424362464141623473337085901820612912587578400648978611518605810092959880397960562901484756368852153734560058118833938576841672959267661930803018863038426498353982763320399704109267616754482963373009529775787062676947796750437861391886176894574211449957539510323906951823902111187936821915003819506513179298067849720097285952970892392159831330506488657642546057159236029119130074203971831039253226840001694266666327746008271906262146941563053766974922611566160785431729043924606082462199271449262168156644180817801797540213977494231162868516949198909987395971116205909784375229316007522042408896583416158812643535153347742754488255873830836948189657476161173375596308021009943178951262269844193394583452323164631499117051909644222487035213608040329666463124887752391279280346439033002765374311115383737340887621653497855),
    (961, 155, 154199925519469139640804176527735855568451941903320417304809959559712238162784428525994238415855868125774555981169513833287116282155922236382139608253908190102072131982950575459469011304524399651445018847984159575340595215536165026826852582349858687815415529805811188779517923250378099385841296218290283239445295884545838375569402971190590661050682880277172572299540897761879906137535714047121399703649873107831718536977041977713535447220043247025009529564735716895919345654216903317596235691793166972315286253226696426597772309008677053925648094415639159386138667449054506376223883426226981602107882932442281036957796917786620621373195785310737602817535028748282741890223008714559250562310762580165666289582725378322703982676305906800179894870412048064054558444121980436643718280203591791415313072515626453149829095324525502142664672454772164931222070227961749710753151035100665815419448191323269161514805532355147353790991730532111610569826529613879451274056123193056214003278994585930295788495450250661042083605470005900198730340072469988656528309095667608373483574489549236438231098804373899756695825943110393410517218818440461045484194197439774976713136125135089467463746305782092501261438959312430390273788683046531803942412004466626095244578521859937783337100144310185064618067145393619470462588584237580046844311940933939261058709530924464548198826497674316794684341580506733290022683657316962091647614508223512069225160772758921813237627178367926206594502457512732993779936206336234516285819492863100582943036945435756033686065366479476897931701086645029205010763782247376020149718663133193883721051008368840281942364174416086809243294474798283319461236958445335231555058935341269794358391964919313128691611950990734014111462878449183719851530125317231100827728615254558229726754199017002873871136618519206959467946092588432289054878617464377719801073753383935478692759457976636436889647134194742755581033248692840060728416193922150748461146532093882787644051758217143193010566988066475228918725850432978219171199115757958922672440213634303726857493826564350754618864724301478743042300663013769992887006200660477343537216099589360036328322003250812252241071200921024235075674411776498175386236192210128298115488930752545477201793473635342197451546359999287169308526616264959919924715323700853387037052032198304807621377990533710220176821236866943527975559054792163598194080471360842815641758677549310371734019812673892390072966797798041420417644836049824262459186379978441188826469831278556432184503445394067998090670198407718280119546760231345034195964079084121389692546046046296243270977041340332152804009419944797543033853641748430050093234764752145045583796777079039815797496579850958883503239409770309536896054294857112768030154229654716885917921917262365492445777335470192185689853020198424264271200336790660212302516417765640645540952658671814596857605675091121033723325869065733176707395371219191503951036229601321498284573612554661420744141103824751451557208939905597284989802942828227272337621493001831339974827161101114501905361545074766893593942531995743972891682692143417418373341199210541125168372781559978246933207757485148718241071111572351832396610777647103),
    (1369, 1332, 528520037880217530824331795601140858377386019189439829818071750791595616473373901565596086208933944587139121097823547507714308452579105559266862837515356324360373060381575475626476049527621425419485154757879067372957524193068432163652459642086403993842049037868880414801526636123963426067830373960760580795361121880477261216520690788281293578526454519739123919125750575487121876491862197611107913982281670699945033636236367877704931705077829474715001814873343141221006933490514288094719418580774151367312054132492154486454403118246436412661714811581234656205383767332904957327798356951533514438701601734797890007212932737234098044995229777426633395081756259803986316524331740116466409912905505098724581129321344407634942834851136890733402823720062581298073131506650257532610282678416269666286433708533150218418312484511343155941278733626253606755623269403190266655910094699905803217229938387662711804934946856034896236248066639472988823279287453085082756382200838875311149375178380438174186260861351498446579418981622538809679003311603000412390837836426077682139818858945763900854943527683422192371153892550945224264564648515331024941694261415394523344228205431282034042564738350685469633288563573754017631411518278846136221409571432195842105661975702473500993240363388591077156318154783068627163819556313019416263867257182395051125297269044188503027312663745934215748617347351554885643710251322772011929073460056069788487709132598953086772904707755946383053652103678319408852639771769911627941666488576436058562023795363475116101621401973482977395952154783729713402679913261789400154575152981799020415755701944713466714890558308082268179004593594825670709339532371539283232974695131501525462967092331004824451651716108097397805154588776049014603688826434181505977869177213331831783813307289130350369926747923679633501829752105115338209423630780219614913614494159124615497495890458752162262598970526265326345149527187994449979318106528488785900655487717080678148380655357327769593686789153805851495117550602594742088459251860139294961522617544188024439594401949148712951257365084293961040084253837668914785678387891880802755845814518949339025968578149491986955625677905487796991282471891791954433486131746173747698639225153352382432489415765918693797361194069241790491160827704979635894208156167343098515048750815664206073928418932967051231114922365037304656563318864644729117863691905020955706628369750699424203846792335737701862675878266427036568399895781595873883307698232527691327705054989711354462329024609605020044949877312077347527477775932574249915126033390309137664844865603735202782622529315538160936868843010330074889542345432662459865375916960322670466097218077217106431472403592210729459867923628140265253813453950160597480571707824109430789073396758114092772877516459398526017549208294907617470763554490466310527988377431203406778387607974377710336831271330066898001506448571246255461615536043319019047319590683216927980172999036488417575143948754661153472568423521626476783492915075120436293069233206484102313204464283194862153363993893693861255275618641162218407256187387393455823654960343852061689433436245523879023253562067623999175006638476971697389248697249529960859881853274915672735968247545696413789186870140511299675981727341579953758935223268208122298179632410337283362388940325771244544020361556122315145945937735575192779870736351039458859380315102670146600053167842192417427199807647534259253814700661281099816837575924866814801485944735076236406649054014344670567821851134011133393657043845205248161795571741684314189794337753741821438287251982385931645690230368186131841624677986359754789843923556479087715805996413680721968144980068026292031444073960112967456253181414891742998691690169560346928843078687860436918564150119872233306519666139386588748678862180818473925129365410762939063545431503916845289311612209657894339526594773920301730734222471813492373260683754073145739767074387547552895367209582574717693859730163534786156201919779649643936942007641828330167923786011216106795068243662251112912116529770014610305816955246130157235129849021969065962490781644300878271729366102152279740618210598549736249437382932176950492306082520539464213867591337052721116132671793978974293464196016542250161590997423582215880534083504257199026067242487968215145458988780446548367033085563043278394778947297756349896578358749611744112373728353756199044613969881170954429794924176377012495566401461240738558924307335206160580797191226278635185328422031693450150941424922112496307686646131708343444558401238992895)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables2_valid :
    tables2.all (fun (m,T,table) => validRankTable 2 m T table) = true := by
  decide +kernel

private def tables3 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (4, 2, 17175676927),
    (5, 4, 35192974608383),
    (7, 6, 221541143246951942143),
    (8, 2, 309485009821327493714413567),
    (11, 5, 2657159818831098307565764223671732223),
    (13, 3, 11150372597969138832034494573276226715125759),
    (16, 4, 95780971304112619762053747722072528649860815049983999),
    (17, 16, 766528584315651999940159729319524585144604207842592767),
    (19, 18, 3618750108494271820662930254337267067741581845021313648822271),
    (23, 11, 14474011154663705692817334208086114720480652643541062619303634975470756300799),
    (25, 20, 296615988392474119822412923494206141692944534090813062605354364024253900308613119),
    (29, 28, 7301502693850939644457281082292947682668902000892726750573518291333101873210489219527462619135),
    (31, 30, 32818381157870692779654040687717972663684333057064434102521588456286280938726063982064961592903075839),
    (32, 8, 9173994463959765583627424269731033893006609370254609614223854076075404209256810006032666454669450706683903),
    (37, 18, 1613827754896543628049733264362046203654717752290733340651540191889910578750900765501782098476215950855996863273926395903),
    (47, 23, 429049853758138909062229998000178179212130615381250328175204183400890293655739424258005452225997606093220167091487675633152430334813718715664630248791607295),
    (49, 42, 18454725971805342553097664659825431695938007320941173166557558499579422343720645706953957774438026654315100521594687120103086914951900869349016690877565100886015),
    (64, 16, 84162174424769220080625672909749688805989590716103340239279764158391134855194463785004099566519047066433929449663115221094549261284647296071173557197057163572038877815011397406473219337547428391157164346550781951),
    (121, 5, 46873159553587976341932035982459227365230873389012313732317587060800292406374274351641271688192726096903468215568615780026064418998827487724192695035942227564777632623727665062136954713009108075533861812724838795890094266157031824347509419733477462474908678306767298250115769823590736303477285844347016413604027914620444099603742023979852320238821119653358952773493443340794272716456010231477771962367),
    (125, 100, 20150157457923653365122489218475510439374493452226747527455829481492577815610430933295156816541173179509700999122896204171436815221459365860661316661296157019547108740428619845779105375481466227770493728302675835337613316206791256547709982399414947771495690852420306183155955737413184221052974008474519042240756952181566016508027308412060087135686236044611340614653131016798175813087532071505982583201592888002559),
    (169, 39, 41187168766626457192636228082582832055923980785732079687229112070638063264126771709616571040063172486956773645698478302551740999517618362645240039105145020531944801802341213554347684391809661362827486795225665139691158784230147830257644631876265486854169636578262449638337445402104417543263108101728004487545637269062000140254268967980770010135459752581674205982138733429084290494813572814472378616968849091988075075416869558167535682538557704925126939398084359235263471915281428223289268972531036674734366807203664388670751855447112724732495093468170020718591),
    (289, 272, 62610830933315254417821035823276773073315325732462348344785774098001630437442295334867845894354571558123439673574995777659568571406948928734603381400247006203864900347289955941784188441238026455147869378534032778539726165781405485822554759668477537944577642147490668837677632507535703074021120276488572975256442969006605831496596419709242651734771907802713299430099140196929844417052915382809771173791110749099578442068765066072242155350916804792252393090474095779761188120446638459421413637915300538958724994585844040765801681423436932205946014488574902670218710756362419012904592689814886311101558684625308957811750809187544875195133021740082758160069505443535592649696660311639909736982665539125495697837277693045037489447906423035613640524664377942293266482119557663908972075946184050832126623120911533240083109898496277086050828086980504322588394937507589589175482290917926780584353132408186895825699168890602661118225044303636188493679597527526017023),
    (361, 342, 2050212538363122306753358054428082657847360436412706883017443637659113707547183427025695455772658177886684323049325520814193968112563478399437601832425246672549736329061888007716692858624797946349658482827045475354275841729457679928180219609676840573129028817506947900142378121682874021978856235641984637652645420934525450610746172720575359676916895957697399532805917069393240263848075281478888806557864130163024994804359567404941628889894360069654286983178813784773585839132543168331614319424215839660816010534410533656200329539231657378067510348546646388915524657836482351378395248717408154760008736671933242672953448033698314644460186976125695073392393316175305106973767382575563396153367254348382093677280502438569744387273931158035428331362540280519973374076377072881097897356507304332663809009964453183421836525499090692014259464339967274052418156219204770670494110766391138126151186839241968453978598020042948209131354621827357949498315505391481806378690367138943640116747147039206100623455925816271788395204742890509581745963857492263378111265382965828956630563232835234875568694828055142521134948397616783671481073292322963931016467075489507977569852475576943063317569511734131615074303),
    (529, 253, 493792817644682670544324964643416617028364380096350201642213399417558733296138558962662816853325609983111211071705217859498613828434542894198400454154296876828884203741050935685521309151315939547099236558538246641149660427956700245314988588516680252035954806967972660004466596757477557140272996383183512544450703469048484046666307425826234842218115434986663092275298096991842553520460990924798062378345333440718626215291319310744355617037390251295003621672728109581241736194049837605617086898521970013942849845137247705427140019177987639442164573949965355236758472921708564246482020543560409914906514745818321033413240291645971711609554021539787675918482347998419556016537672773044936555345943716193246185536966029867526272672763022586129477189523109391680717195978541759200232703465506746643560358202213077108301775642222556333797852637655030093303780882832986830793344172282032050951679032710201082630432412167518688721681155192210911402285852209244581608727844496120328232259896687199837834398697068647119096391046627451338819539622977325393550898993913250059418024774628025188384785317427550195538899485142740829704451740015503939600161884013876115040039283965583868589495004723518018139603484852483818871887605865725074554841134074004715035419053639954035055992487350085808566463425760237297856641362543042902134775805889274301337778090969211451349395746377819702461790926355062118992436766611582530594123956570725559812208679119430791416694498330990269358589771638422945727385492458425046553851711180714225174675854484175393988701616332801565336124580033196816583673713231952369041998302730725351406289846252760622981079662590932938067500452635145654512640396626876707372214239824418000428107249033186687516732409888628192740410099463362233501695),
    (841, 812, 1335679510608477369091158484117713096041978576448894983636979253173005262526396741041228357905803564662298625546108978435486564797679595893616573111458142740838261441827363828597699419217734283004744490387243478835679877508235708978414685935995432552341706508334090616339442558824113548644039965138057846184882382754553449476792402167424746186978217471017857002191471970378792880365902894943670513539381013485256853439145478821953307220642216675177980562687004749038798576160886671892942176632756632908258534981918552491618120432671611266783656819536268115385934595002206526444257305527333408648353042499586864328512303434644826396996765474262926958363891013661402378784387558384991178046306491005563494093763643646173142370917989648632821046680355237505343167682076435751092660534291266400088791788551248078534195252017381378833758525997473318394370461136476688591522908509318538537480501197356257508239882084258191004369602495653580815116608349591977422305065374094816765671095391780268302562224528348596209928657470828784394548610999916555059538072269258596873966023287394994760949944769593974705496328180678558148864145134470540968870642793520677742987851510477549553747924625185213402973871316448569755208736949490260155666968955689354421068220868733382397988586430190399399850541277699822740299440058533195821027306323733727437052937552986399840098989833109199020938464157050201896736080411013429015954147710163760498078802366845338259316958583717589938154199054248208803075663536567483214437654023278483952146394040931000968390273737415919912992451149201776408521704273820711183921141645948131329978161864974376698169087274860586782396316835149406987908588736167261673422785747690479088710725983296500916387522213092446863667090389013550393021668992236380244148543442729015027198748646560749485070514588450922335200668241460052638570187566335403614944406669757589572937012679003586299125004214394640881009229605548648596813114933599584127185538676926284049606088339674174029171773725914191136949405401136149144650053725338956871837023286031099177351560656369725981772215867479329350490265510373862023558889004858149778839220924544453908847243913302225168879248076657804080758468569095759538742481719623292081681681955338731638597349226667349308898608990305727098120215470540133793505096176799944495227780121201760822900048916862191207136625600577701202130836744747404446845091955642997556662170765429591560490251121103441538227441563217821967018699155157975661956519051672506751573447905028446758123907584321378165489620020348675610556844254292199756545118477513212520194792172156142870665039069215158831503489201226776580328870216287697625479022223640876112404415819035248554949011029066177762475332857502903378981396910956150599483709490518556434456496609099598287932447787007),
    (961, 930, 35017067426244615494327496962836380669646826215792167916791602270878342246194289360079946652681310874768922989878289670082611415847062894394377036578584755421181479147998594563047013253771824405710124794891292484485272471238583371090276968662610778949289220099432161554754450700133794193739355145007211346285449290697621798926758536934713375829247268566359606064948086916388347264377663891179418822216548185920925123168900676402317353564883195507958556032682874778230165719246623617682182324380450741127840706541688870856999286186290131589123449013807962906111183856016655918527046741544164101811969612187817929007455414497634920827089898141063668297988537135722745121260128278311090977694692879157146392877598649071834776915237271419209472372759984785987628255577949387757635449632696917228868011976879216332993706104616422005041245532839830376974445393627517089842029625280570371720669169474783642361943186075857330190674361277714548965729571278172130922032297616282435396702921539202050662437396981373762107604699943223526894412443676418422605007336719307384218510272445917904261683825635127784338337159483101798316919791897673791370626680392397328459453551330037101506221215270819013421448923807707566420886994577810165193160447117953918140981526710663036596687639769744938093763862479379564364908315155708440599996080671309923649044161684876741786927898638217043946471783746423784488201943038551932486613373889669553407102916539613400311894273446810575852078746024389999567636225429039598868392759001715289270485448297406596479394753609730467385554608452999274450097573496495646320560677628479629475914399456348248765731316738356916819852521240176919844963126309522633978762869938868424259180559804366433654490564135751598442711628413002926574902987447519201400666982284404707428956131428050045573517310399337660692237286545719430565713079779586497875188239613558061378570496485542775048290729389531396957094497064732012971252170798793828491045525287772631103710637986865847177572198289353057279807507369746377408202165799897792853699333229696014482072973677131616992668961374588871875953697537553254148920757281700955618727557812883434231310785714007895688724975895541702530688284337605230949217167150427139276494867371854071208506880072625938407723473634641587093990445831442036646026325880003237605666179896377454605042106746529848576326994526057289392582395995450731509069354604922667887456158975069294680924942269126634799878308487419699576980359412144844152055898576795700380125285682703237957031119365281150667066741306974419107835081412427410468299314493397962189087717493695527089025551288050562633933148781818025183320747941380131978455120206076338042896444104286044897253432856333658223490273779329711682435917049151861465484911715064583607895695859984735078952529709338963119089176204046443345311958274884063167288687115681809581858955669643738521168375856787786521561792416362144314535157361164659023783356891914864477460633270955305667140282851182316698283218952974561719881468004455740132348179427007496041840974642997938211795860466301556287046090704076146621546588758444105781626326763505683754208358015513994089082089421780702034137729727195964437924629448703),
    (1369, 666, 264923623842326061888185109723358755883264002013247503792988224725622298017510160859051182831563848458666330489746366951223572663896116660640530596591308265775954980124368101113009100335435935796607290453538677249987949981108683689778432484853594682423760755102889056196054777297169665271390621042747020880015657658086117862322342434209826103529659870314241101348763100357162232964416612549085278726507083510332031115134102630209787458682669526648401263659108422787892661504288580527580922014058006590975029809561485619049950026305678840806425782569435434753355055057255860175422976315298131209713357079142771820816786597053437688683067379347940168269067112632021124348530654423855337602224345559683497919236987837463416921457084459952300451628988071945705071601393969353016437919870404829823503862576485002857448908410711814770156625089274351695721329377791982811647927250555973580982622870470807090145117502421980884214788087721997994306735150960561870572426178932961609554115609576804392663770008036792260224143908182072371505903603816898762933052931940923709900070682499636050509720642844847188284235253270407179192207320120540291183142952590777054957485350961869386710865815805623126280516873582980720235209836499217354376038419551931380320361275694035140418590982013258801102423161376057299367838910639261579062812677251762534909011757169943292096195524095022263870520999412811974400054739943390031702066261803113019788973003756054981828451011483869723578484658900079351395612357671522757961404050217566390872116465388148597425897112089201020138359746034542148385519751873661732664222457160727321848918993292497745202651958722648848239628028684094552018046658653978929692336895970875350282354681601428862694164364172770883961358495838441496468324666832217047470309854144447591533967958124573993938530928368809523844133631975514594657742352522992486204834316556916652173394555026974223894177975952867514667389405099767693051126841664895437393882216984719037792494565339599388301073003020142827879462012814418518243803989364727807445031229413174629092881960507011241250111584580961228917280570527402382490103922116990449161815657043869976589529147466560525682284137866390036700602501435899846430320657866599593964144073828390895267856811432586233062010699967288424426862682810607246101822138938666443770105863269025508381579788178319863808590218699745363697969792741760733123220619505493511951694501767417617229458416643444644610307475715382982290737638118869162628518833699787185533183367564865306070027135608820677321456500129629035636532859592367022244007961129631534357956983059858872057664862165606901962377999311805891472622149637692030404826937459255321786959382358297973334438034098147920957853369913264125725794957105512321720959607278137246606525238297552294834204973531119047971628066231523323443991254025742770768468116341217398914142052173044735385627070939245309708234531418970032409315928613157842784324723673765017542271481485731903602263510166554332795229209937422176342062527447479330692878659944774817532462725852638679920748409501553461921630612167312593586526473282609740472709103647683503338699874716038146824923109799440717556915520239379087246981572306692136920386858862766585921941668151605492047414632180283906671497232989595254354253177708644490702494677347199500238999826035543065021473882640693255884393882824222367817952278994006899470247605434226710384808996052783589928384482191906077559964408429778628530260047190260413955909311189514415311493830686128549020527340532907276405694204001222035782507172714698865109547186979461588250371605062545497475316746569711723746162450114951625536443138353907449163086275280249488000738080070909314346003020060797933207990469941640227352182459214672913396459142199533335296445429558387955681009102233928114256645343927923872425830380204676078198462707705695176622473557316240446834213882526625665969274559734458328589261783190745584339703412593075662535571849871207837946603750167896508785450684837784439618305045707368910571514467681533676433630044025680794531188495702957139193353059565314810507025840332707775823057648628061593358404968555642080964105440990124045429785334209621340166387490926714152558352248139270914861882545819016232565364532214581126826753117382182471172834712937167015874436076017184174065752278563213637793904232891621129530244923114844922848391887565830281458304580735786114827306634074944263607411207719675761768920024459542598676158309607270737646073546424358586874094552960983418063117331514617659051440257316011011254424390600703)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables3_valid :
    tables3.all (fun (m,T,table) => validRankTable 3 m T table) = true := by
  decide +kernel

private def tables5 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 2, 4196351),
    (4, 1, 17592181852159),
    (7, 6, 221396992908872124415),
    (8, 2, 309484936106426367920310271),
    (9, 6, 928908302895531146656876543),
    (11, 5, 2657161086481698535723090542740899839),
    (13, 4, 16333553611572458886093436917550617200639),
    (16, 4, 95780948512756460747803665808656811051596656192522239),
    (17, 16, 766902637390934610473325876109722475382880871997507583),
    (19, 9, 822351329553502967276633575523100336066694365843459412062111743),
    (23, 22, 77786140638832489018783221989095833220267227687201554690185185556449724415),
    (27, 18, 1119159377676131145036109364726752083273251905039188384510282354026823810157252542728191),
    (29, 14, 4171849555323872437080450146721156009458693483206620992267121301515098784260494459426798831615),
    (31, 3, 4479489484355608296966200667336390117796428511528793942183666143751792462361685080811188091447054174207),
    (32, 8, 9173992280981535335149030689602356512782531896659781456519256627993761882665964004972227740177298813356031),
    (37, 36, 2907317044938837651332641465476949758777914175883209402212857613794105324836433516463079090787054504686097196336050866175),
    (47, 46, 4822627154619828860836548233202600615397064469526869556707492261056922477104891100615050249049506205009828185959892740308496660929721146977547111494584319),
    (49, 42, 18460729735368563042375867045065293103795680713706408163105179481809347729396208232408321619169462412630308007248910887165951734596725422402642049829640343652351),
    (64, 16, 84162154398139002147505472052935518446161456089090988186530373315859986627237740699787892900324773511581136669521162481442004682630611897006786946446818662397041176849080170906197057700749849066524413388790958079),
    (81, 54, 217733296174663915682117961549571900716506066803290311823758654920475297697835120964914713489586422378603570877127219335470853480867587283233059374792290061879227693462610209513875060381131525531503134472707646657557544130658908417261466836442128231186093556707100671),
    (121, 55, 46850607531612662712524975371110796668202138689178703305844098662780359575522399331095663437137238814525762064474319327118993631430528385142110696698129509552755812913367464346646743180694837145961393637512827347404868342139618764782437960978431958730571572650304287922686334164476565938647692653051243178949901783953365419792568252796781873324577483856653783589076743618901093647649649574085673355263),
    (169, 52, 542994900792239902771059702772747193391644601244853589048002422810438742601439142420041108689803599193635006951776604904613149235980691911182662647791235227256530195302614211734722829205971862135801893198934841588733692583166137756496711174033311753702752384802309543169960904934687743598794628472575666029712536361157627726368706939466245130413408128275466714333876907294590577716298362767943477832939886959702021264336395146357966488705406944067088545991329389175954315755350867780169420812517221086435486648210825752645916439296455481577652907301576640511),
    (289, 272, 62612626725335196726971775063506536373589041135032490841795930964173501276315616568455161568300133457838355619326662770694485116008818499931502656300196726262897864774919312623021939060465252743565290566504590756405816885063922191278893859901916947105685975078592679241020945680869666048660660439231716483502925347191870583537465389283261793861597958208054035773231994017083595039871123086970424424142329404908375253632470591924631000522099884192575796559270548357138049895129159722926992898051939022320829835332794216071569355743272612411731123559031417906182186409764265671792445955162461364320087121497937700760968983051418731230855933191759252745553507408359112333794720407347381836052028507612760723028574772170877233833712886195920146762904967997804709646169252314407174014296941191249104328695349658483161433392784540517423604594976508891597687135424258197017355981434074708789987570209920010314028517037979236662307164600157869906358977990525716479),
    (361, 171, 24542394991052219231531537148233886751482191813091735759430516840331088934257946850464186951689518713572017006198782458271087426930916496338989999163620389172648666801737872188883170209284849053285192335874033971756235000228436558254725462960418166080937627756535775270539444556631673479105778623483892249275720245217271839398502361483107049680869665814994577253646335739118038791263762197413093673596306973315430502176762421273347653490760611931022114633925759483121434568327434601326566877588456541737463352240114570261539709604784622770665898371878982209570420336012527815030524726631297550746885820113708416208866992362459591755287425598439851305044942500793361508525110625771420722282253988468249926795539893807259462123743153076534393019123952773022437807328698391732585482162559931401813095586541912054327906836841216624319336958438138940417608809988559417388776716539138525673818975850850705608697478831535960933962915067945924041924551264095701113002989240201657099346367037535125577904487563513490233031610383835701584154663718585646632827032363546531368523356163798856829167316450327312836881462383261652975973746861480907869058258940788772281151721926193145075232800540561488599844863),
    (529, 506, 61054119760499695713958675776950288303813720908604974916631096553030124249243254042661492143161257143789631435542277941966713118805342717185595895796239324681652178363537207909242159936696837514517461581860599330776811186799546698280570529175817582907582554082959898853197951808237048387791468342829801983829446583576503690006367849765043133049168605207204000087042740219060132196179013909671228860925351553778931552750550454365395857434143385462765880270312560891262086690772272050098300531297563664326686095945008468994241232046987097583963407996874824801143530797080702554444464934375480126430797762827118302567125580113783415264967525917466772619410028727566565069574817374328162177485797892703235871217489611652179976494109506435629060502239545103900721084537178587485235706999924396767788186807383196067112110342057921317510445036845286059167107790032868224168540825008988033375720628859202890395868699746062418073247843517331508832853408697980983801043522646821251241063553260782662669281533421485704500415600376122581562565661850511673064965861207258696724027701649637730710407110635306016763127058446262324061601473452464408726390174944056864816808353476800560302785293288588056377322398969460031861512713521941108870230572098913971713748494309951740815303064969288281984132306394977046723235000600534836743595936599351593891875506406487956843009620829144226243452363801740949383478848262931855891735901742808604133502900495879198038505269181098910518789082358791701478184606491555641331284122417445862160692224974195295312690768681530439757498480114797893965579544047760757260110876959538512413297711106666428655122245513137303655256452482211677835320924823805156443378175549308852987218017618083193240374773867497917189169083369474754611199),
    (841, 406, 671104424677462554907081574623659056763971460939211950305761943954816668138011867223278285168988371128134283451186535553195114343138186789200681929322842194069337479755606318081813400417495958677069516970076123260546545356708827480523207640660623688622642701039453008807593620525343633946069814473029161191884111227969488240560937617284737096260474136712244458576208464785940839518828652636283026323066065707420390806767853780942386655034059206655430220585438715086826984565692871196385468749792360621578762777752445834300087961109750008003357238818983270096090189121236110342410897385117658118672506222598803792474405065568746945625297617403710098575457643535502967822683282798772679959555494979936765758794292379029810799195173388631723300691260486864253006964319349779704307979904545787887775485170324521456012368861927266031626805016064136238052876466741672091327028471894078040944152857636042181973129170912279166654468954547478719019920015807064398571881858275111826154807854246308506408664891169815409777453828564259341995118334409726949847300863159644349467589673033523357021167809643145173196572497168548357139408324202737227241373452897596616943097944123044871481842643933043290837379329635867978938353931900135408790867485701986787281370171123782148018223512617058185671206693483628916686700054731295877785142778403517816037656022404456286468085262749281443096978978657079904586716433499717306382306037696278623821032618867295492103890366077420695960227039136443869298741402211675983443257921782952216905508374783742858790187986676555744491762736497940603674632053774804097940200030428589146384222567877118681619912799626112785758145129287839150587403851401715101840121171332440029782719280295011934359655596642974418030274761747089945106419515765106143756211828001495587756061311422315572672214527949311377008564556942045302260024234885710583817029579476515930508724013205176275723564878846415288740034849643921256272775373221098171311412584831163026505831655642658015562678314415914993002932297016799674260376547389590780822195240858170630170150118964285073307358455046905729808950245209017680395659223782508601514858135450978681729879802676470516393915418335492943335109091506125731228196918249178130574884669442668445669836111742371524139166407897553089869127227068934801909404178286808374024853905841556345403622499642872933727741762096725069636641365702064969253132935453183215028552319760730547296080912279819384323562267224004859282099600419038977507014777413750516259872979593937496132333057770427378065586269060129107094555817937792541154656593097548302679577379320015645458799049901932765645297023480889583108653730206635828888003820466295187925233180659567272583173935527365844839119879060405742989831847121889456495722820023675370625648402351205692673055787007),
    (961, 93, 154199925519469135505092592634344676322464955307166090165987787791884217029106365432742148521931224459465306858966755529127809431862861504097813128022075695145904125683352191445484334684081742473923172174556152408913362393908963896284853165050654771252936384060407955098530568065217981923944797294425913532873514014739937512802806235057186615991326346385307332133982022240469618642636623486847622114038814003842272476958552151577025978735536491197058513506565073712041023365261443067117677717688297107783655164886856494606287245931457153709580666640987297294340998189960585934628332481952100448768969120408837999181654223344721247086651376383297956547558675750308135260672693043058979452486854151046129894339901737676935062328960148362458381612497936385776178154914124085787083169431221969500798632176558514383636482580532980466387080672179511138981348124319936154994810749232638447952702134167042308940124433915114894712508658112349421720578895024987380171976947267700223699343154017076409403071252596758395038386602103514841130588336474780866744586113658846067873178806027369345093158884269510311505711288425301239447795287600151916352407189407776141565577495170520936210168451976125470722825366315672608853111713243139954517910806204959751600219091069145316104205388742586499119568192103189111514307579406773963913539795986051426525135537952079265014531221385850136414430913283203323645855736971756250107677283377440754924485830881933932891627143403344840894176226765760519074480529871004182307197563840702221502772778314000870053184344830302289690993763393965988982393289948668205661696262959685693716404084607054777626701609209201426715335528937245849448297145810654165604724489265634683357996106224510564384194713245840273090715165441217837186041421502737546933174866437882149561632846459739931150091542465044193969803867838741790295660341885484839678445004029112773451368942107323117791769394923217238097209330516016317262587688363651352548526378416823796051879044498396855793223726704242865866721531879903661793826438974709859054625338367801723506346860291809204726963401562363079654302082818139548937723813305569808083809578767593460522158824213024919834066076538695691768676641212976883597392266817637250211110485313742085559209059409029408960044965260182665011432599822011849724194924930072889380481178514296680560320548771041511194371389502198615537594826768448128067668213391673549090156288927746961208120275075958240225123090811523836607191516383180235938684056390016665044402042940006778189555528406740835655587272213137581780453570654933029909981029425528024791930576661107122630061239821013177316952985690951808472525292713073514765057009323094595841878781410871223604331587615381225372983134769548738039107966552089706770770654532932079774137259850134529604382859899602145588056724006705469779963877374030106415742762881768132553095140103272584430979575008422351768459167629997591952196729365793293562754441818793857903412614093254912721252515661611181223423190007776478067507253992855828336713300686221070513505542264630111462497375627468440756854183969297470766433197446766298253883492784086751215849560372267002379521850064997257325103848557095631206997865531391),
    (1369, 1332, 528523748979720672657187084236188934004021623278534346977085175940161674373231154419493980206839136511743762067328815873753957636183618685530086283616574598774541274752895176366480893982308875490505154270049590686261693461947406698787536541802715381720792902964990910720375102611728863311160609876440010662203355454676860607104590277643398597623968217648474675535976453600452262616337194601935734095200079737855448794049802090152078060066027600206636210948529721766717550442321454288245680685163391479808026948758208193477993062617449985998076342367011126811376278117183402453409424322204414634115156944585086367955967153177874764842678616820526984749633398640700434616428238439901981046658701281160118889417911590692755315555569248950609710224351221919121403944419292060613145550930560253986198032546987366992371522385742354103195706952292059628691982647818710658369814242071380696140001773516535267508289252230385762181150509029636780665471682703539367427472528770531549165875572795382437988181619010990710433886167814898774734719788844558045139516976100977947155153805544243063747489220672668894390642063771070190978774182525420171341879197023887107115904394929856387929738264444013997010758203594913422908124179059286735736524880287807517224065574601368847988531436521019697182601957937453434002719119879060065759523302165034014820276644872202140871290637744183598763117578207763558433097824968425444385844592340590207768588338070291906393285758105387533166234499078776994234239026669131401057906231708335273163789902851386590555758751753687868423222791455314207482705068721713466185797055484212138398913448554783334197233787713695390424435274743730038300857869311419954227490556961920449797582779852465280992107823079360591868208895594103060598076532654603371175837594178120302219939577403023265949394114855345921580599506098805638968582694918071616581935179792556692802949023818438314934727359923992774730598730969168213425976416277126560044810860772930302385642585454750489540485815449286571643009287159352476213965175356687428682819033711269753993977220387555422379075590726381397223468192146877977954564908621540987049812362723916279961321236267381180811445165930337246280810726058326860229003994224809587480647962027258354130798211158959028861549661516692365147782810457615483479623560036967476523016809779738014837660025393244008473296779548621601860686560992796217887260370095886886378042078818573339438252554128594898218032717517131897567721386502814017364113529540298326166789605233947181168218146811755090666255912018553098667786266482958293150601293392356726792273017488062919660372115511904600700867132770220909960747176626350763172136145809221395397499559429172617687735987920519143864605950599207160563720904469904555617666379895316425628498364902981553501068320231725431790534763244234220841827164336475254395685590226279811989813607307853645608454456960162678495865514391371339341225678367303906942953697694098076231636541873071080527013157484209679812906458652025689484079191844947670277505289609356156052141085180149664105540684090613874326565201049891103280947744453404770060257651544667611247600415820685825439754938121192714896416412861879385076104916611110997685798918712408617459578659356107596824334360420597157533006300531838744143309070063984146844605316729428807727543236500213542194179541580753275066005605253360724679622241762459381350988689559576707003002058376480674092218516528998520933157343111223275464791117156154951546344842323367199434820864200890814943823942636014545615622724901051064506197528507627237257712105281163354725115035628396208450799382335595458495328744518424551498461461893930736175015763142468864589601438869732379223405429733148521212731859222593958060347870975961778768899702323554093919962553055241202337159292256750401978379743851264529953269452816044085377530164916879006579435276135707578331343718900913928190740090705882257089255211668324261007074760599107545452150777866404197850080703902809438514293321782536764927933322271653991202097633250107152458010107358323607660807508942973737044254217331557230115340877564167084577985328436966416637230274601417755905550657297272296603579888651648460418838444226730045750587736481041825384101599592285008839375558439723682639330239823686873737105262665038553882858091049737893691723879358996296993500442359415412605790971771470287336703886573767329901120143853872985489332599961012781065254938522179998646725736176456434715715002913876572190774975779707209969766792470908580614901442891847826036700752693487480333253629446143)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables5_valid :
    tables5.all (fun (m,T,table) => validRankTable 5 m T table) = true := by
  decide +kernel

private def tables7 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 1, 8585742335),
    (4, 2, 17175676927),
    (5, 4, 35210146088959),
    (8, 2, 302231454903657289484287),
    (9, 3, 633516117335712283316455475199),
    (11, 10, 6495444461086168153823799788177407),
    (13, 12, 32680402103054457635804010106186843031551),
    (16, 2, 95780971304118053647396688887711545609729783701178367),
    (17, 16, 766341557867170119335122932685506253513639754398173183),
    (19, 3, 822752278660603021077479154736172491876264977879471973629691903),
    (23, 22, 77751645388719784347617431212929596194446121677667168052016125659381237759),
    (25, 4, 88928324534258837264157175870328282429368719036877862984274916328628733289170943),
    (27, 9, 254505469774708271584192627765584737056924955424756962828083439302663438419398795554981887),
    (29, 7, 1067993517836488571513051103333070418419038079751670097400903584825619229423637325131117643171839),
    (31, 15, 4479488420533940016529854197559742638285130083731197612460323192920784051497493963093587407204597630975),
    (32, 4, 9173994463960286046443283551623468963051972025549591792453539833473329504455909879111841979354506982328319),
    (37, 9, 330527905860555500123475568027609395776240411705785216398792666951593207050419354759420613835938906245095384828039877625855),
    (47, 23, 429049853758138944787806974577851698977541917084041580250640921780906813793184238088790074053185973215227970347667916801409547391855296138985054943584454655),
    (64, 8, 84162174424773976115855837855201682312254216509800684926277159869868203928679876330650984158112660216775203663385500701924173314314730333224739276181172967366393251999933645084516875953668562519197271113770993663),
    (81, 27, 16501233493497750905263429228814509453574737236951525259223681402375159251181983244888340731167622011718853553223829830388890500129229074064799639943477410459108024583336920613447956470920814520775807449701954241596608119725682653417214120124037381666936625094216124415),
    (121, 110, 1258890615469878285169080044470334414655381441579927127805861101400118692248698789941226191161891019379995429720632203794655320179009517621018264795379231885950120464021733221991105525961207060947510249308731119473554855816133684883084453085363289717394824069840627161017330998755204077480778987141897356429880991400871766710779672589788404179799557628303502991693539430854440781439190933130530785279),
    (125, 20, 4429011121542706981533284724672307009616126735363907028513561958397316667556649178140649119577210368976868168979342823145326674622145254966631221437980995270757098651418325154131203767157659723914718595202034483769593276269818147227547419289115940486561869733821011207807841584310642964425510227561456091188662833550658682438992959894099247711159273316625490226528715381630676985431629410227558691711144949712895),
    (169, 156, 1569761811563058746241683467290722998011258049078013732993993103218630922582156377232284800088391472391055882876475127400668035583334674189968448288315071147687793659097118494714993093407992469538015495619421799060668486524819018215591164065595857063766443083056181321264886031519528434768136490433565171665296284838458549056224338474456665109331518256837506986587580882300568681499858160518466936195466766141756581909822058020705538472627861829690730261430825823344137444696244490995508385597111205222484281594044986087266872983335251247107513868454748751871),
    (289, 272, 62631497451643683952540112505132098631095631942613533920353715253974460240670512931219313325608807404264421159076412337063520777397950273111652603663223385270022353833873435571824868990819691935335031217947628498517744986388239120012371555363966127129374495137492608374882486787267929739101429304154494735730475659198602562097437433146819706124197537401860996493164988698671279889246953733396374763273207439318923105558712053398450703231165557803009945020404747033094743006118634532257145228894097310334826355296730781392940019473082207752818822964310100239867056351833259494033741028797123856655334702762372130624196393688321822544476318685658907923781397195198681567612867568538509002066342453564274868383633267514736040771424564980569310686858938946065978165291177847784209278579624629488472863467912167489961204197041340792364223915409134612400918836411495181870222186414381427479339734844211318766673607923898179662108570406105275527919140356447275007),
    (361, 57, 24553464603255374359039237898360190674992786593908108123361779428297334096444698647011968651404489879869309306143736158248161189665236897167163121773131233205669636990560209610982117212581182351654424320471129481209814531289720570568985428593672888220502474567917880845923914988454256698126767363428956768099746187147379237634435116154082350790344309393370654119219502760699241433581136896288215474932092753778570349117354904456642318504185852789354229553096734848535643359571841618712126126602219379507501824142990664878402847049323068531619390728050102492340066298293292318111602919716936112842550798405414905136258975016538951169561494911463107248400849308636318867977038317264049838011998334126562485124128787995718145807222136015608612712416242848505342951119670249811608800104838635634903028558018054966034183150143975427664232985009018110690992465100169774390191385284361955245538184140634405338656505523027204106321484886554356580487319286056998122150785786700756260340671641181035594810443282136454337239111678286179942937834703446551165315263393858761814349870202440252644281000672512274515252920943728610779308386015994672286188571139658887924411129916229444924547102074848609312966655),
    (529, 506, 61039980055301735939834036769722393532403837459692737431366589537114677034345016793891237581444063519564923725967855406720829829952316501992085226811728096171662867524408671788510244167343178341104510994817452031614042577639353597678191419759607431025842425754009375810818246654611904330942901372647922431253713807143934192431471817431766378547825885584392758187749563400155661987634672484366712044017402120470475747703445531337347272453521864815468954237407820305740326183189476753951857672472119797941677398477659636003783365244365539171975952972913742392878108222278183927168806331373544874092913254331080433418962302701457196463812053012168619837972148915539710898602540202894249960948420759347458790136440469908310953369720997456703009029825681112377875865251448298459425681096107851946182122946423675173011981343789838234238300674723148566015598032588103143186202144616733772316524827803046054368862557781633999795019316700021819486762640297243619004906953731578254434875668308360765784066925586423728329110924222045142844575003330052233534945904362070448846331594216702163934680045821586778756575803405009791812145803300351689980146749909399369256054228264605559504448949810618944394377760900376530602020710633446582433761424005665230437800761135282959754462484724881611105972219037855276174285988197169992499844804820692219899413490559033943054930393889826043634793788897251532442895437590123873721444132135253376167579799048821240454956994647213747427112338185530653278335644733620486255650129998214660123243663979195459011743514090757273595559325324835320373637953578443525866045710633333467329836445639159243177511107591289656347636539820949979612919936437462875749657929897678150153954206020191457440078263998242003637024025137592030726143),
    (841, 203, 6737362073204216252269237936508340127802620134409565640740559718362876143664938230678973628168154935664494206541094071319196280575360981099864508832572917425010002603019236561607366524367203062587380416280676249736628556860981895157024925692347518798591338716447198989923983836322637977460028399186140143221270552742393554476706210827904241997458220731259142209589395901113631497040784218025510765025544069112287512150749242202143414722026611756553870500779535036236935588604709866963855553073903808242382455030292972517130838871357136122602758978271580400346642556398386479262869851599053274969876191866856608547009272885095156670496004538468773284020692053704942593024521601523559147883288774755036123121790741037535417346799711003291033602620234350519655598756806942792221874600366367485347848982950348019960943382475309301311790552573333368633125712296005131035214566361226517933589104733049626418872764543742786242422627024338425148640776910217153801425590448934911698408115619779703085604254187939067347065815561249771861682806143043705505096128939264875175089392150943520464223057965733259301530729898025759216659270552958017282399352785728699047413075364136776932240902569408810511419266443621323404245198858661593845802107678781830988338398286790462002695868631318261821452746863215075404533516442763138459899703163717102882721622593569310825544505710879256985064982116322499219929609792724551765346976593545139653559535012322746478830515913209444226571234267437420147338846864866727080607578430408952977165723726038940969801565278007342462199390824439763086668340169456680728990360180951062124180141065107145981403278863415324167442746849078297988935943467034831136273224901025525090191825803308743691592778670567677323127891486105124648566549065244781939215545677932729495608614257907867276805364624335387448042566728383808344049555092317397882511266395880371080539777596245618733667563951637372281318777053216628175844998468213273393229120450130153715111556679793436604512725375727656986478991980849802440609928112051134317921175305714486451733911137385363641121981265641231855554515219795038831669323269852090305286736168970054968393181433494125500694408931217834802805165461734668085896142178214019957823626198687673509386048015205654330579032895996842310916696844027488491565728536764823667128572023829158682369115521849494022745857438175207229253015789127469905314189564330841051226231577072291360452935548852682193264355310669775997169319211890804526340834634530226070073983013094515546522285035365936653829561328096593740526904576108723234907812240437168572953894824972789496373279170190752573024784143570969793323355082213919869078514019175556631914417387110509943826464762438007285705723139552579660566706308085954633419902357396050882631367340701329798739569674239),
    (961, 465, 154199896169201619617116065464670159161579904786910283308050448279848858675283322020107506328785182246632071943074800803605215822071939632847427597223432115893504481497399163327112706363867460982968528016259046276875216918479703508294838957219152100876144693161788961870342173971503984447751330524866125229202540984082871468672738681309110037618301196763719823529979944243407163214375086527559359128292704926317396106924992230874671581989306701530846239106066361639889953815892485106371469576052403094598170608779516024997228492173772841477133565692721513007551967640904291427625522041815781682213978116679822155114843017722908077732644441771060885002134119462582270176356385612318203096013170491172001721278601015657084994640689740855644744538881484088414553230829145785802783987765363812330050116825329382030135717025970409981505143737127143678064244863279539840948196800597645292167080908511924742570093908708485051512515966298355158559870600630111734275214078200678738769038325225558283138330484669621648207524165713667680403205382656561160348695696051387316520372820582015483562633084247861767161082678626279694710424584950245246113220705356528961785141661981688968404896574407204708865923454200208231904607685610355568951414878979698629701944382103785155217961216392381887894245437042042545251134261941206173615746016069230420800621241074287947749667680944813021412026633624813285162149537836987370942173408734669609673627324688660727305715756867350213794262424139618152531740070766629552999939786959902501740739489198587343209804130222271868594438969306360108095011122209370662713828953611987872344923408025018948787022600945339879179461534912678036977206365516603979779102779493022207264870065683395950336011000384594835589069036931809046504607846194764903645447888565120732611989320333412306229305440577921086766741544140376943563049863396623702923231573662813047883897182787930269818615905843725089372183627249621872497320010862900766608816267545726344581182949541163828335443318809778754613453491157774870705174249678314210248330391548484307833790578326858907244397383444411334774491944045565352755774556394319991442731913325678630551921659540837714401257576839501715039265694055039968775305678611271661307899652503830792969600514654679192157715809482846862210087133215247638279600109384176313361399816352260042847601369436565969216758630161057072064477465903532979428419903601134676013951836372752105704155382942159862684085702692758456155846465655183717676450005487222946417325051993543486410110515141013250757825950552077575546667483771812583587011782016269433071365125557003850222279179304800987109454287501712840562797706277211481641550142298660618869016485927706116286926719477858578694230830122247647856080873652122368922866659740461979081412409725078514449015790481346195371789213564256771572035285153488984458217778675253255764762384392721384613994510001882734473297691476323712694802547021643823874859533994427038178905852777146129990276527412306197125864926368339051368233750008910648282421948951597323726062409944392485586044444800534370646882924204304081899778989933107538962539128858883967252743672151608057500455866755553713589792498066988287213399984572415),
    (1369, 333, 1624443518853711265233091914042861006471373497915983603116836190105371374697999167132684049731636643664202232676722667383399368397503645981613280721007617325478446309537976506841023807765153385796021841130605280124993105526192980049481935058494893116778190866779900097190992804227911924375780810755304372892752693178019342386300129739867387451101007718069271426815030091188162456653390327536670292515769020980308749683377164290804296402598354619025563643902180415576629613597749376572409143253601554031068706011774546772873578246388080521416296839154797908707304494571167561381489212331539709860728941936642543035214025358679848481414987251643119811268849849246679325305601474438180993830123978429570113853328726952105018688076878043004526622183647261124282525098200654827529852747397466164284044584866391445520284950361945338912432743721536290394241128973630790954561231639328357570200291033025141614049105489811078263258503018411827421613575652464141800578269425923787085331215002124964707522625991141543574743205845836525609715439391069155168352002370141345054549917519543510662973603088254639877131507460534939085482408556677058682307871011709748542337472574416637120552921647663669744947633013035488776982856498437171484178017406580523077522656997844875532768360748450198189032444481554495487207805567580391746447099150618933326816088957895161113080902065603239378032389707133404619261278389102826596468727431823081956409294949643560040777838526593149272084292951582891651792269037101725000549527312314251939298085036312454109449899724993832760121042787416406797969256905528823923757063954424823233900531042058533199295399993380198829725033520273700271294786201030077669178265311926807028950126323014815922402859308855830711131384084921366850647500030107485855357760608441605189935398305387470398849150723957070705869927890781874838175908334186256125110157170383536941370000248649115524664288251315645527038338977889710576064842520525718506022308562330763033888318632907929509343507210071981499903273731893985554437513368591380058133637505248675466717131252727143597720430527205541474767031742836650336969581564208761367043152768147430290975677495051502300518045530772841451168597853633869034437545584841460922816762526858330898483513436018124815498637629449075747703344301065216717405433336895086949274268656062840879129370022987259801578176334389760329929431307637545262863193894651831363687148701379528255669698591022326659236395364459980814974882703061066172598829029074001691809944763942907116235294878569932849522884018119048710747408441491659001628206976675294459849346187565563674066808665199041903875193305260770903639979800636462745795047183966305248396721556458699810932147378396490370388257310230737954626957701732702913099498017574927328516928132301209255551586426925206559329545146717676979015368898037020771276841159289033858735748620843197079593730148565137101701124785357795454689731322375126058344118405572723396122407608372972300341577911866184127535443470481132797312987929115763025311557060752229214656607688851184099314979357627061572301785060367414809440357277051033435134456107646485294584060431525604418999140877447991009524254479100055657157230295925214689649135941818302708984489716890575671994477674787707155394435839528381290170447404603161768225249280421148217640501143583861883869638440215450998887616326796302802114080736166144978084369197259472489192809303490527419705501230007142930425840882145642016644587577845286843116467575731363492871199679753682943508963455280560565353007441445648359303012767603882538838251667510430207827789446711818256530850281750086345384744266645709346490621131316012195884968481307865658986172709723902553529133751118786958631416159573991793832873224829707938865638550374947901257413797926777262732260256729735114807324291086572503259193614772076448893100602989251750942982368439687739495453784201955176914536018571830544382825643239530485235049980583209371011085304855844411188317102625168855076031062530135791722913003414079544135701832491134962499841243835464261786200225749168843151180469832738277222884331223955215653591363896591462062423063220960231815778977757252317978709414662504436831243157863602949510754877396659830960605145637197049341709563978033353617947085027756780127858850619318451534931110056245445682369063085067996085333295466507573043845561650081394526333118455127659295799703131440181625886683615160908156825260711682662555372246156577480942243643039258604347971493840844943396228292764816062818889793175045774134554163178801168252798542809087)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables7_valid :
    tables7.all (fun (m,T,table) => validRankTable 7 m T table) = true := by
  decide +kernel

private def tables11 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 2, 4196351),
    (4, 2, 17175676927),
    (5, 1, 36028797014771711),
    (7, 3, 151115691458207418419199),
    (8, 2, 309485009821327493714413567),
    (9, 6, 929210534494514807637542911),
    (13, 12, 32669778666217197183690553085412740433919),
    (16, 4, 95780971304112614445141764582409037034632591108474879),
    (17, 16, 766715793630200931096087208785117439346265727740938239),
    (19, 3, 822752278660603021077479152077716500306584347799309681715841023),
    (23, 22, 77813744249291412324098106085671903155945611385108789688345172337158522879),
    (25, 5, 60708402874996997826639832919902403589083766154415706333943910925411288913541072895),
    (27, 18, 1120009295200673677504287116662381109634477880550554542863140861189083487044799958091775),
    (29, 28, 7306593790850495157708697559788652904891674898247771467481219759232979910902525459021359482879),
    (31, 30, 32811965900611809036567847816534517297841795399277249699474049859264818936765388580414725248268634111),
    (32, 8, 9173994463959766092886175519741027243984164894356239616021580036735386842767846767550890012006434834745343),
    (37, 6, 645562469521727147413979792480545527780052576159804254757930074782693290041960319893998251125328767333820240402833213439),
    (47, 46, 4820376498833603761145113426727267129702875947075955070824288412360546034218208946445555033771866070278305758564368457410550646982699966899166165258471423),
    (49, 21, 1799565091071790339042485575146025185221748548958307686147586036581404962607712211238045818683393150210608072230530361196507811443274916918614324439874771781421055),
    (64, 16, 84162174424769224752558182092254122682021993453618273583517359321076874877290079038875409142438943281973493940716011369226342945073822360700211755524152188042590642427472854435389838410336637144043402158558676991),
    (81, 54, 217859251415499638749286108549055913708888189965822425822173677270192413950223118779093587077503961347123848521278908203663247337817622233784454086919219373295934869652706063151309093082039107841267876359152139898505668793250608080633601146797622301707330993529030655),
    (125, 25, 824601343260459290615944119301201992869120890080411689166087887887215652594115748245769053145887263662564961987935179986427688888598953196813530776521057335871262651160061469243643704382960678178172906301637464380777881558127541943254185908580376248534199811562966320477586091138033187591015052017971454831208263248591836468236501678030614857189977598000316239781775231664356924203001853810976541706056398859667455),
    (169, 156, 1568897708684260070521555963752799072215932740831944551695171307172272116331064103859401375044090172440380828757430745997294729255895140006089847801599730651333765358827014764791788902192598438240716983908615156703173259137801467292918100220186706211610042351060548416984827174174155259475212732498278642760744763610913094887084455898497681040222224767433415943800730269762578629631316465080282733245641938785834499619350912080194105877528208475644737658827118825364271829179538661976407520378386642944986861777510468727463565276242125745991929307349414578175),
    (289, 272, 62604545661249014663841514685596720055408580795722211977869730474772067178063693361068090831042956132751047061936535996183118722155587332774820614586542146186208597061029063588426891807953512804684434897445905171285125646768844460206946849569552483208639166399259016092277285315456934542182411607872712555138968033584528114366389114464224997058909811788635457246782702772246472299635072313055335331084514808351008557005775912778641935766848174165562985651380855102418123323990718152965449223826516238596126526702593023431814925399930098051278327141077491879302565117990305345098032800197083008693930681900658940929527848970478926506946408490010662942276862410800280917486895414516086363660207736788090689984140192518210173869876387370344569939006202395708312511834250996861536952410766958228665433214894399586456719746840408326320472378702672992697850352583504399228107287893935663856531057943202848851137138098545369816079865817374656359872510795345561599),
    (361, 57, 24553464603255374359039241389167203159728929240084441449845689344225776663238359356458331036711180496600626017866737960576454339327835546244808359601966999107369336049812184788097989288140771118378397451574939615035281153234790817355739989990781636772817525144861308387917655305312086473599390238279836415655059847291699206355331879181697712467007451449002227340702676251807366180142147353616622226223676279125323328622565367775761923353801266385240392536808826464669940846033492916680694856434031799200819790539048959194240193312967698045063342679575662009425527125266478920241748272365420850654205992443321746069390314873762605271315165647855624464020351674139395571134060637058729348437199615342599811987579083221414030322695009144270220009042664867612283441478403857149711190076384912394146617416341665625853194410792147791156028935780419632131976978806483235566855054881150846041298244241828703563405630549779668225015921868195174437934169620151754567464725825995316343826304941111027266331501107477948876554847505535508891982715013239460688630860360905944270573572549597793024708354222632101314759020502423892803978765929060120271492766438027479304695490427652664633674493585216286505306111),
    (529, 506, 61034347437489566782376246173728321916734170312930575907946850098277615979620944250876761063095728072278031023069757130827305837640241045384116995326837699659517436995066982376353378043390591423453818603369131882326959406555349825177060791718330937232161266800795102798916538143313575270872838729285146799473632428100167319304738035799499942386505985421841112523331872053923646406254133346341904606059197799196489514398032087979905049307342827838225304663353811635230771351083537695965127264579267905137260369719651337405104046212938479973479431207259208270115745556041563345065824804729647649084654893306543546790295142394784548032137569527971587066127076436140527523340393031621858430761218257152305197136208116065381050659253903321070620659453046925727272544945863157530067299019505036902308667328968646086022869596817960064461504359394866007413757727867867167155116508236494631106407666276262958775433634699477419567373261129261065426541078136109039065583506603993696850449206544413530330729042808090064527001867134820595599638829329330206651254908342644967824021643450774707072688345103755556186203489458530837178747159833894363916392849960393799787839544271280342471077651992875617178655270811393866366228286197509902426060704888552625146547009411029743089197080519623345592009077799206806059349097904458036614610530253397792749464240114567704889154681188888910425692187586178985203991220198955199038179704031504756598793480550307287464471510670187871792047742550170933819934911075550418888822225185741416152511517333519203279596864121822757026544504961173245449099050429910380513505154226388721946296950582209255713767971958467373723559395894813991404585268996630557987355354620305065280280366410634278516296492444966425829088204253121923254271),
    (841, 812, 1336926131275849930873055511690338769655918521605521041008277455333685851499490579362867258131760894256090117093394174582359031560483943835046874672061265020436921651304197722293257275339337165097249136655926224311242996068376787992019249227358821758242622948943400700858981344747041795973080525255307765941624942344514933838267798489190468858807051519102212972118364078363154957686782223893194122243035015090957276209059904519485732338728743687130188756012129991039183767558366361167144698176025413750451132306196155317581970041108304014125200221825797223559677278874681931610286715867133738499974400255037663576489849540167612794363996846068562208407809622608305664012214075260785769009487840134382512128076926913223661692656908402567071979533725934615238307649306611095268040927786491360576099531584528210713614948532983362416239930299004105577829905797763412879127863466525893911618066725681412187222460468717416614443280254179340510447723339321391326984044526142167354836806923476087141137182207063054423517793834988354700909270097107302659065565592323114183034874090303614953602926216250666854708955404136586664152759427186689634164796527758763143731126475454552533067544274908547429226183902088532276183514712260220204811759235689442293474602116086949491301891332049580833658148879418830320175569954252625007457028833151275260127399231295814498633194064008360138865841560686470384550389659402212008433148016916595065324546705506380455421291051495004438438059461572375685359461354922735387704732610732841648770615461810855683925338509381848239571445527658720612257411128092888873322614192002139972262877941453453887750675064697825986131883728411988551088317052379582869435426436076344002442202070032887787439153161584632509248273025091767033651439145160620649636964075650786837308792524630822461292817506419024885577919918027535761173755471475646405747380112973993208952155408727484225524103476838803982488908247239569474897297184879410085395019448369365872777091229192017417344559963265444110044293767991404927360383694686746935668084719281667982555996659926996176437997203940549236598319295732794707057270004164569208403738478200558359323928450982434694393749365176978510278942798214160230377065468423068424750891023747122234823996903637733038168286183666175300741456375803171268871428102224313126732847439117007837062566041925905333738787825415804435039877028118799555375413124683006685963891182036217692565426715938838742546669417938671429387451797485003588941853150876241079023965117964264904128322443959043578326055028317231016327449858533294575508333569054931594546977787379617006338167202927429839539284958785962992601015964702256343170211168335153456456316659673166106577706385098887145834861672862195298080006430959267313164173411088404994968527278857961647296812681215),
    (961, 930, 35030084905209258229650521395879182245216086595061590760027654990856416861535284859504884887361127997180968848446294012525090372611511478226922287773064052848199798826972664256928976177633485265412269639277987045708319575455271033053035883680254118425640511238343648043380314122287366899571487567835024125265422002639468048825682926691326126071279739009737834395517184651992439828206602542523865478801955887682132346925812481380028248852866261304444086768009777705585963411066277732299411622021897973288055100171662052598664857584127856488443254613087368933942684416539690062475004857067527044765429854699500327103801412847258502331912226083200418554025373592957970518050926991631778938567773299189523328132858137081001578995638712661245714137388710074399649343103176257828240857747723543842596756933961559336141242298075800808355247461876522185613022571540703561148596588860915142040828037433558763589806143852622120765847952674770341622376557903258588404683246788626451350897714562899060050058846782308048250834177386842950170157268034747566878422569434982281562639494358716764371349710926711814457895354107731438191654601837898994430855879433030656845840639801030072038152866414072267054286695926223943669489718854513442990553693786906800844907357151012735601244960495800812701701307783548863968679325877871950671521325569513798937648845112908893629730536230767079235762529623344043972944213548031978430678027836737024611209291117147424694498453733404906413952692063966644514421474841345741716590561382981452198908532274940523325753749652370369894286360625342704184228692253502032148576108259960470193826117487796761407862922287331157371894747828677445805047537800271181910741090546657682316821188408145594790839168847272592608204881917225999517569313475549143072829456536416024846396014621272708829262914143848728523646246119537206951937280352172090128728575331326794277986095497057967025154626852415632554692729762381178413078735812254548297082280208952655469529861208113366268217850270999322321922664788275028016921570778963994448235787893889637994540504214971629041241835164601929823132612848165120066767770312478415990505791987201084132125061022706641774400760708084712136279740280426971125875349679450180846763197657206713570126602548755302767452536695902729472906694442134884342288300657427234246801502345285820721444416493107495450564559855911736028263823542796781220549104061967225743466524241713356874014182772213941410176068199445173463276807952393428191356101228293770224033259590344700510505232041780599753404300284049161341179363325813162303702243892277080453637340343880583788002008339040510206235225933887701713631278297642160937278044228756900554741707282110541287100923326395865549665100586244015934768855312801446718623894856353136956025433739330418789312168470865278892432104168735783331867026150758344569354646797799107466166027435576158716395956655805303304480257413337766322615348795960139367768462109618213313728366575938400806075544410767894515020457012515745987289673051962055114623233313695774413186845151785875841317701304576729950304049214318267453827070659295155759473827948128214333019393062744546530606735814824994132681497145337737334988126291967),
    (1369, 222, 88836772972168182720305460676690768957363429792340779588503147603718369393741384404261215812368677755219668277784520287144935398311651614395716856048070552178536392172392638520342603029559366650068437245774668668671104990843269860698319660244337321904310806926150689282621171639498529406389451872467097303486817689234186329231550986914900768490973619443854292128555761249050762925000071048412657286750493806830647378740496888159096375306184058031900519380987263305720931789067807763740027096759630260174291917210627789679880498163239543030291070921548334146512358530829439931476641584884329899411419319368851074481177261527688094006904663492375591586081180398192420667675395630286703237635918217312167974363762192745817498884852226083974476361583860139573245714116840130772491148260585064167570200973532144823855815547716378219570484677997730835934484637382672565594915672804232696058449994510932581153032696647701862940576911804786516619041602415532476556809448535138372123487906889428520094896678270260718614399336964631105210864129917362317887571168338437699077113652273167767914825624258611474052640745533226138015460376207757956097938848855185944593113347646312257204163189772275659388182515370204402347736478558915599290868511965407737998690587808429997834502859581972086604960401573653809636253027008964764111280375150721921890816745877446133963568229209700951354227423188649212226360852423549130398754185470956222194706296841270997063165465510818892109241731670227745583249666392951802615660015467332543996553839513621790777134301810598311412364935771596013893798288932647930716320789695687447775904657939527107156247065568518431663126699573902531372566308016425228719023685809339092272317110240319463773337129371203973989947080395123369276539753714341543612615393627674933453935878836314060890464786249896014092599243414147810762955787884126580320171770910735643528535445042238027375531159332403478165805548375025076612747904667087289938316365137681072601599884693646822796297881580017263853481236000280645375661997746526552078115030674544451884738364658590834450289874199506598586452710626580858091921559131054040198708422725470389622943927406176820145904058823786792267861437050745303725005137792720914898312568505784474665666826409952371813357783404460505603403312380312256721719769424983278438887989749486501593166288446844770506901881673926815617009601059151373986853307623831430852466030231899509778969765589166371594137822242832646752796474990494493320168153204601994945107829252973327921378433551458336942444753595231697100512898522871351663940453448384240518316088876654780370516854996850919385584294067211140150238651492142366367652972331716547330580758609410172342988334246300673549770672478473250083700250267463970329464068051956970180187801870157995650989259562500225830008442782153389712167955535220638962495444382538456254840159239681595981172661754391311101894974741308732025126043417659349551688431529249740975042085543285061870999617967067558145632610979159846875552537835774959672247086081487664901191028033306247913712262261517651957439755542056897063249203765619762585455589300507435724204033585497921220320480729916007164816227349758043330387785912284071864635006127611371908633158875888278766761519122423943167820523669869209353105578754920961521077306246773663165978046449633569832761823690332282347904672603329922967996950194176367452016491541886342215613469375116581601763067593372142890450816239807781325128694577324725093059656264475485441155291180517748710035937027845338802529365006839429364818165587642122273052772346589810693773114841584092200967545668059660244721397755749245665061657733889218611581054130170577750900498893384199486446421155540105568648207866042046475179436739955620456058702898288871228991661951987068318152961371255331870148239247122561690178538704944923140968892612255610744146617589337997897345485924176076054964688641121781150190405591726752496146879190683424621013710490581140346402201651733032509815947168791249351561637476966435915561857671855080141465797800988728023180392227325921117764071436019162422594896569757884438307284028908018003793601859772515300640796045013474897031823236811972402416882715913213535324675313591927441952730811719743374259153734718603838170143039575203817045174685065765740623145365915413355642612887301782867252275872632437283836524267646510915999092702655285932259394545486345493915885231764788038782238749976273767583720581731672036583983162787576505811118082650988818613963821633302702108352896692312673438921896440982623979852269567)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables11_valid :
    tables11.all (fun (m,T,table) => validRankTable 11 m T table) = true := by
  decide +kernel

private def tables13 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 1, 8585742335),
    (4, 1, 17592181852159),
    (5, 4, 35192974608383),
    (7, 2, 147573952589672220671),
    (8, 2, 309484936106426367920310271),
    (9, 3, 633516268451439717552916269055),
    (11, 10, 6494174954482723007002711938828287),
    (16, 4, 95780948490455715549273042667121092851005888724469759),
    (17, 4, 287342891098691822845362593799643178973281336512481279),
    (19, 18, 3616003685297059092573377827253428850599709210524469824587775),
    (23, 11, 14474011154663703684145162008233442158307711875029949177339687241984333842431),
    (25, 20, 296558035781142393556210638729179521275651444301625269127930499961243973594384383),
    (27, 9, 254505712608319813935103013393654562453415412248576147105671680937660029714051102498883583),
    (29, 14, 4171849555445111473025421840706384599856485621973647535570991497312437022337437860734657628159),
    (31, 30, 32818386372685279419500926966429218410836862396116267649262636935028863152760382692138099063654451199),
    (32, 8, 9173992283117522371070183605608906428184202597210275131304483769616423959882826509326088037498091516987391),
    (37, 36, 2905425287349960690344151282631931453150500711041730591444600653514848192657256187112463358753028582719586045681570154495),
    (47, 46, 4821808108428077681121917919822991958814080232329109002973303744670424197599764102451144735077664702725451621925497980755163246383542416961477559780902911),
    (49, 14, 7029552803973694522096078842282409323068528755470813427091606120060894519707993029633417811297366808974478433642126294282152465738548268235437319758409180907519),
    (64, 16, 84162154496116668360650093037684703326634894376321206676202684094897191342305106514743320521115507426058922813083430414099410098314536289052772279955265363279131411627027541372561344494616564674979676197887150079),
    (81, 27, 16501213812992831995912820144156610731039844395813333852694292723843951827417831510532216627237490717919684806180102619934448489599022611139222053426648171234120482850154735523181620935176754123116740316385308366803640733418356033988130668151842821246792237395835095039),
    (121, 110, 1258867904449212621620330923238817104470613209396965665738384330055291240237560176675020604121755683996067085119009650915829297612869924411940189133674411035693181508946950865889476135095597335405897502768233917459070231678690982903191743510251647353695874215067277062619166138141716546513080714590380516982119026018192641665266057023450259347936391174555892403366833572808270958869534991798042101759),
    (125, 100, 20133644187807269665375645491469307738203598092370292747254752789107331877565947695598039545849591562641490205950792570639258004870868908108711916586158610305857062824448201836765545915510270046631751095164394069325577995691469762841689797338249570267576721064015983989838689658227180380649230647625716714736894882906927225755346319758806565364780657191249439824467024661152944362024378092542729079179296748079103),
    (289, 68, 16109954169942711517535457381150721247110776818872903185170912780892320541216750502977107503235029698868419157067053734596480660081286671821061804591811171703236016997912107354280553998981846718080563912826021429342725612876188598515919216844349503548189184115825525523610098959790285493564999538905188830154307367518969133031748686745297215094352216671098444028425256240206175403979365170117341995896600335964774118508285721932225234287481758986302393866611905093473630342859189083478137105655232436837425186983182296989355875719517996284708095792283821149204927414613817883072107005762319744771617273639975110043017721014536773182492243301220598108458120505233023378660145604717768397701488604040474541614076604731296203626191341763126402413096412845636923305810945968412528278685463818093589860327273566315504405564768305666161229257454239558846810928640323090303130373739717397707756058269355368056879863033775260742807496266280453841835761573059102719),
    (361, 342, 2050657333641735252938059301325798411889516401337557550824301090117552374257160157723540197596201074737197810369543961412301234081306941025205663651021532575639312144068164439918648271341283062929731928551590079159864035188448619909416639891251542973091566937228752274650127929742982702214337375311773642098877112125594184491299651701427807579368524663377837150156757781978927225575685146101091155879199315802110733681106717671694876678623868540666541057595677037134388319115351012413995576165971704941072611135946990748967425852439057509651327314869387845927372175967885215315270568710447574324119754023430556980395742040437723461297890357421869088412640126555078275331108753356235496694274054888722593382793917702163129645277586309019346612669884912664712595777388690212657369791566850574911382192360721653736713708976251507037360602616610306733285018720184880209440805123539826703411521439093977519722915156109325725264941000852607015276269073546150247103688143550443368610843384308499169271235371026695690708667399710722543541735032210486113754184917997763731547866344991780024372781403671491716757164213723075262578826732594407174959071252115569938079654786511215655730445715473158146885631),
    (529, 253, 493792817644680340608101868732715540018921004756661991432241620600679750282755379878155610166583877984400070482179433752085824300265199358151960529950284627943378601359080016909216111654478265439707831292562969409052493213291844240973585256195586664793991258775923894556264044775193644983396261084067452338902935365754415190040604286963845571323575110521706809276053728841325770784612845748000066381509871808233017423887179442447735600140921385046272729046765126253100064363142588043398540943281737437890964126008948026707122043011543451812262065025533322832955992191772702556277733665882210573727422563579842111988340715140071865656114211800763173619742093819162141716764782334325932843276230909493421080158243985720614610361725575326923635498601476977692680483245615769431031257618726068256045454188275159600935305349779913176377782385901930873584539945070556840000837244254144394943333294068640698058860029125334346906303072347243185840097072771784322418427272244284314143238236906223748862898414100565142444221421869654579303653329519105512912860604391829708635801602258851131208466225041365925558644223687299723507039153187564451996215859820027152461290242838796858195026141322061037830312785818627601855247604490428862521661037642402027605137673283012198253976083253314948308163991886305796808149365322597420664822984590940607323648730990013985227373486890441701257095183598295347361001156739642480026988827372378122135061020761485014133616931457321554399840127167690926537039547583283705570644387567272321771388694360081012628502232757926258541557729518210776227753113953817404916084012489441961371546905832263888404253397948725770373251447986753946757528424913827352308972800409843474215415404608940506227810271412792800847930471446897057859583),
    (841, 406, 671104424570965662852058576630750976943302723995401015093781711095025451303057208636673792452963848706378187928935225943783110546627810168129358281587978518691801208952394246183849151412941935910914826899871017532449027883327892597041682325432914101530732696519885499573810557343142410411455546794672873106234781994442964213016505736059022436804911281633487821396760547290330616771863160436400595591262117374360873914740866422283675943662504040427347786322866432068595549440010352548301716985534411078828656286750094929984129723192178192763810844137784743828938532421501455574645289166428516635488095882439045789028563771770770100236815356868723548979971850024673278903233104223293444573677761343394792517130419071440721744808182074873772433011491150358584422376632150138351119442416836126571166829381808329360502447094164205410521621653846835041643431681713708142334327497893267734668769131963295123758492617717464434287352354498086156473597622359219517028615891498009806288706167704083360855760316154378250850084268700572362661270548230560311575465892952384810815645873637253039301403635872933894828822915554026675705443337987279080729652226860522918487551725985449995823020550375877157649952331710047959270097881700567165595669699150768254113757491328568185252167453874356340806823922874983960223339579193752223334790603516631142337025983081064832143985800907437968243276040414006279642766244762502460029728570482090759405884034001090652533253641286787805820893473583688676446901150151027126590883670660994993265497557531164014862445804864529896586120294753171265941589931209573837010843340539094924101304911086468639365756132872586527932372723007475922097069212963454715309510549509542233475372598412187782083561273309971545812453196987291774969825888359476430787785933670087490891382330650602103945468474721290692388332415461164080209024519467529027197387862348655664232417383310268836441189826467919630983021921411732278549175681642650949295580740581662065439683733105869760019085163625215846635361077227695849467534630496042584061176696032057146488190744992522986339822799562151215442548117219112768282955854725947745397561701738632834655656562189069690864538701409931299536599162663180821632074099112371715958884279813041351672926178361400056480646305754665175515377491029173281372829357494075684220586664243748180327237940557628107850422365806222483913958602958087924557337330685340379413061421359184113860421057635886808943353125816961098542933724707033842277663411805689009004362317729180757967547076405691718575441824731843810345949169588890166092186121698139845388523585599796468917442932505341625732424124492832177710826384194472800224606356915021768193227856289306837537061313678863506601125282684507193369071489683918517522798597314463881545784345823014151834019301375),
    (961, 930, 35023682989497701693948002806856905098126654854694829392968020402340323907570134285535485440735397021551390597178485481645593804504924134687550641574299283166772903291106779430902785777128810831495944061386725754499193017752335518128515784806653674483591241667680596343839399189762305682220380285749963790411313133802011935560653563242953593411895683571945505056798791138874456925034981876552868650799428132903655463954539606047977962715172640909408867891674706017160781470397641152257814410587463677414214513139325956703901339246324108267678484723147642670250526436690414219389179301079771472482347067624375032070998609965077252181788769143815976523464192272674239276295359843021435552753389478458313610844699558224749918628629774851161229893139571362722102305721680138117627361103795673136165891849229444528043155982855677620550980536587328212483727444073360758902172853245910389157116240053905429821821963632091771120250089929867024540378930242671276612053821994850811516078173851843484797907487416599251514725568061735069602384081898526347028325956992818678140656347025378122901396368176852839847121321379511993622060567511701260622377856685208331108377521239920951212884491039062848412100330030521886331745397259714631692521674034950337678642109414271068643806379177541168223273406762748192677011369732017841891440004364313218776606732372916830651344277585970205029588028190775049692508072238733548483114226179654183641445943159072918930661289748194302437760366768452353661445930926033944806580650294948360433011997513426255878686230231665074711622136943602404722205224763337812487000229121040264625147103285675208522295739268060372218146044143621499499763592445775050193457054495547523948908961308814018037806611869725939399071393830234686004330018091360920220981677102820871076092537394923613927327096313053034838620915910633229236823780732832918665086682698754525917454874153863822971725359056759956475419893338629197222076650298425212367587313699449867756208703016657163020607138671872467721984976452248481921668537311222116089760934723384989659727914391696617068118293964861621890090516359932044521657073096513887969439877321263839989265202203605155747710930883632871946453989006437147788570530252761336887113779854689584856840713251570294802243317710831080672175023188179704198661184756688927241305440767794071471245395650119791801585549117047005549536157742272256191983031633577326667788828536866692427893240488487368111783255043925132074775615156337082189587879909644902555865175189043749981719689536485571722020068550224987097811712497330959836773631103313785433322004208427187767935322797199388997280315176966684989435862082307085831394522141806149438057240633897420730236093855256224381106068683213945861297268646932285564592969067845007737031251778222802757768401852635409100198356060220337960613560536917203428785495513529927301361801567518463808333456591972943804578331106985257333206985636337364159461028406537742069246556444508492631821973207623147971401949555705057617000384489006429872897404275524445551999016669053720878880647232571968799917608553085632443596020717230183290677270626650373604048930144739478308262888337717975308025503377183731764039333709823),
    (1369, 1332, 528319389765443695774047935635496388358181789337325918766704651597998894764068629214634351521035122142930367387436928965973958174991818277317319652911619223261386433500822252263138946523319931930031475646110921968467108348690532485719423903167300460365378946737282178642365669893653052362943025311320934998739725247424634514482194893492114313117927617844116654447491901532280008315393882302834590121665202952498833366070370655594852637895726046743986649339964659991397258873303204505935769892235181493258364669134002439430676533897264997597079024841588434166531660088089530289007568973037574554213076590183090248567673055068036919939097082420108788515915420569366089404008423183149246472665722349386048073968761725837345281654150519091493473051249125216384020371245341781615480290007181657405768108205142691867123377504586034895507911466302659482697708523206196376529040853540264944573277443220473392615504822391206204354672483073272954091594553217123409094977545993137800774920944779086476280385716188596162646698111900590060038094880554272374193653372513940326092666940348888364923271631185952302163809776812697340088791345244620305123422184242890865116723117622254256991748636576444707329664614316306053602738936475346716855318997434283112862163227904856054384613217716521647186071195904146397872192635340479951980857069671071060577912190383253649793385661809757716981107602046028491776545479762175595747822510734849457339859713665862056785032130218042125501939899765942193643136404729475541448159184430181439248617014570913918599110423763540396620071954724287051988138540940680442602024275738565940762856772309199070045674142472118508501107289658101860399195565862899714205543851328018212173983921197752344226945620584987846976479945596101403123848854929266079006474901346822064256187566021429874218052786424818904727625129657491695253984402842484343048104015883949382524691068947518520305729032783463285911533573163665572206044424810275864914106596941415097975373899627529784222078754755984639532223890412956108470540226929319292196198688265434238476566243493190442255086170199373144344018933288338476446832891990074360765516455729698795793422336949839304001480888727077421883608613218793337459599966673827453117889580436582797920364434748444946150660003535416241247561385125996731577521212553467594259594777007328746705094515374354130794985402586940678499508377361654855082433961497173804228963733859725271064892491061446707818097321210867216278101099161081685063973419311587134395695594156853128308625020834366588684223186588467709958015495223437291988438785889582077289735868422898713450309603127698757481096468915544840446167029627277489052783250156272011677263145424384605484767006307386518773488218192560107604207728485254334600009960847094197491006189912940913347244308574182298136954045443953730207686102056129786346182634449776234497441397190508578354269116748529789558062230742686736994539344864976794432329065121814573089348659332485514943934765261844990416030925738653328433603023894172170991024496423098365135227948283310211671809091164707638358717256517714954604018762946336896145611240182841389251112669282868265143791269330077534581079771669719794472548364161633796812579038211346205106473132443155691295889103167921159487274701033935785911371635102490842803509244390097419761253754356883621351625798560423113972700286429692543335152969574783565269267003263987029630089461374935776896146053867500445969760857083371940459667765309715226436122785096144004812032530766912968118420478089027622913659959744776084077504240326953188714262509167858665802226431451870591812763756139039990764232006766420959218841186372621130396264598489485306297894443429376478161871079945756595168441752631722564697846103135469810428067314112575359960570697181142446195572815702462617188644799410758574408023960044346332502683946548713021618317265300240378541641615335264152649317279738145699171253868346121801576306203172759855124958896654888761084543511911993523309210760435982944649061041012094009652904577292445227241461530417108010754582607388212792385954642860839585502760375495229849647255241448588158290060326597177978700477367612267043145743355990503374365063263859832528276999934874894873215408400855564820410050057238374801107112749080519364722049712658627977695839461006912608510067929000884063401783533493176315643900381356108763284677187556864919134968674388236385713190840557393025088791367358632532799250655287596769859695564162159813798709652098755052808163652609110889035704193692910625528166471641723127577815778592767)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables13_valid :
    tables13.all (fun (m,T,table) => validRankTable 13 m T table) = true := by
  decide +kernel

private def tables17 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 2, 4196351),
    (4, 1, 17592181852159),
    (5, 4, 35210146088959),
    (7, 6, 221541143246951942143),
    (8, 1, 309485009821345068720588799),
    (9, 2, 618970019642690137445369855),
    (11, 10, 6492908541217480929526912489883647),
    (13, 6, 21775419520488691499015240417195707074559),
    (16, 1, 95780971304118053647396689196894323976171195132282879),
    (19, 9, 822350740787872360862957804975653744233185448240221266716395519),
    (23, 22, 77758537028373565715575518758573744655785257626931916947850248678782535679),
    (25, 20, 296529130149359129790022810437433985958138733673664184101899311863655189203388415),
    (27, 6, 497323236409786642153699719335617714716066793470429388336526492937738351790504059865087),
    (29, 4, 1564443629824885314254166288698402026345335520049526574143241836392484252470729911382050867199),
    (31, 30, 32837611300496277252365487226995847473676880631049556404091825107920091796409822324740452864235669503),
    (32, 2, 9173994463960286046443283581208347763186259956271782302744069456209940718107599060800529861210083535357951),
    (37, 36, 2906056796471979817337126385245321501402312421271759027433742261646342663890659703646871181518438320937829658359798695935),
    (47, 23, 429049853758138885245178680281734235368278834403958007962110189667687208799443847420640689462219372706747578036866125708203391290043097243802498550972024831),
    (49, 42, 18459873311226865319794941236964397900985723065883641004614530434581603311116888902280435120758057545012689883834523801494829729454915626554940208094598077089791),
    (64, 4, 84162174424773976115855838126082058648805436841492469833553977086513818184869234386006800216517768141986393091351501469179399869756539428985337371384541270951844394332479046618314099294128708345298122038147287039),
    (81, 18, 80611348134714545646916054701072226578113256024978908744534860905414544745706927385528478822203753832258042562827061362341725441325243389016458949917162830606763506671364363646473310847809360486407068488617779210242604003559512597973833702449872614421076422122539007),
    (121, 110, 1259516319624104301261431262679792316263536705482311048664885631926648384725171838316267392073662866804349323803954504290805036256612559428128195079945132477775261707384955370497296722416401219556971313054686212564762032264705346055898129329564139551963093221525456850242581081253236643602972715513433436456216989658366124945902179417242579028856587482999028294348164362666553512955901872292969318399),
    (125, 100, 20148973823835833239545242425446809468654730779579913372895049287112374479058750947931465594291607175558376469609267126591776810893472064640244470140773444537203344957394564840296196646611990504072875647451350853644598788608457359221883799643768677734706680638356038720834057749869801905377666577346105642897384340709423893211685053753085472233894431446284792487028616998840020027601039805937033921790213628102655),
    (169, 78, 804427123188962165835750616329733939026573116348729612788753962649088980460375210633200643553933912733958855057281922337164228607932999646473258127126637576122933312935989980402302014057946285824404361923125674751751624486114203450341865749004136653685913464513389180243593241369655869113747223700005595918800508062301674567812627681325795056536383946696705430801470850318591285299210523517650313929313051048098410769216548249526871030069653540466064733431224752578693700573628680077590125973920613196416631858777617189646006659038988754758861386443688773631),
    (361, 171, 24541639893377394844960269832645490549354664349358129513339895384791269955180762292916160313158342634610263119541850302429564700095148050056548431186050489734347145083061901275587952109848447775659300733823984051291195328648924331129965666296158762377665921741733481888047813055704385912458506014907820679564468207596047626073495976937545091112130827910585838635512487121148989437423436385450293372072708932132333841829947801350922737616189985046275626127359251484674549630000359752382554955661535196243055197986271797395384583131116822512541659444139508751766300624461209744899238015670173761056047280379358478819986329696520018054449510948152198760754545152102771609255104032801298415263417374409231174460912942537149378125670829688650820639248634007845316533606729072668415851671900471355183661840107464709432244368865476257650915966773896426252284471075551733307011184085290549600086293827418592843981065842399594746414341421321487465754592511451575071784094965541603038537852578000576104159752312378481566228312063856441260808087177888650789378306800179086035630671820930588834103902701325561671074959283309044501071125598731859846931262926534472546054459119235432555582785342314190450198527),
    (529, 506, 61027277577785694795979012039590458945133436085510993206995623551958332472646670605880224446132957627289202793487273476162525284738278093810658683978703702756450610392111713477682668733227118121998902674177194122608820769658372446929656119267999298205875323720363560128566323317149897167891217409719654649655977387731233603440822203215232066096785259568181964422985833635858345525306705168513463592262468389175764092033802333463093183928570880707675001677198024369378601185691869473739048243844835269575158852255138168080725467099034889712948033332328935984777562744580602887440035839813311317596827770955183029682459837036197466636379091403076010499682909919326290733338755796410272980477316799223884896863976663902046721219867521139071760920622868948809523088317812303152709114748122136192505067824571504233535579928353079249338618173395709674322843687404701833716938334904250215132005144934632853170662738623698647382716984278012162779226297816910022383045531949438940483887471483578958131669135017339821564924858583754794728500070375545280071221705180843010384544132411283015119907604783315679734465925708485209365860218901546550345725215212798453351337178591103146237026289575237768069236164592004996572579507137847008550087172774660518358576291001269850993405403148271208273209150843017317933126248665643385057980128976489989795127158676752908249312004378761822863398330766186526699514688089789814113847888826652051380409898127169794098868402491526614205318012042016398665971630280431111162268819905026442341003018475891792286819635257160692580274620665599038945958226981549098813831350684356611070916124636175322880063341637970562106232428339093215794837526160218994677971727359115049410769158406516881992149958797716024649035402914171868678143),
    (841, 116, 194093926935895551782763661124091048647956604826844264013382169430305033221556165364401678571293122176920556962412332585260720370574839252307708185893027836366375209976071823086275656484928137133561203110251408021573969614035874211628149514367290903415512432160207323129212283905380660510071006444416946035252688352832087222304560679602611708231048817497646414485069902161832605988019251337313149860470846285211209570981934714447204065463550784184210359384583911847200735125008779833780117133146346024497057852174017770195333728834657772236340991311005045120544988720111614281534542698771047301113680080206750644602836245701561876214137176092115845011041550277274243650038952784929106502135816838526017414833416486177548656250955791989827691045122944635521531455472598748177984440954727468702420013272994606442648095401607014407744111514960842347486717647300448914637888090041620404163503139030692912094809934850481012171147024632678112619857596166887533864996502886247834023895961082567307456269317318427654973291781773312345994079992052180925263513965836839395746089217599270846060456775267530827603444746572904179793199466317106282483672285215846673598791115362665513968402814680139905051226276102755428134966473812793486536351244966348817752804215566379816110114546624945549165862294608513876375486387989160614780330677160660991308988529393094850436623845625754816158052841641297330443261059030881950294861162077739482894179985143278688789214311244727571344792133224581065849571644185335870884978042483012257253039910971254588847169760248377260316014405643078147269229620624540321390950496271159714849761494730897360907183107373609211028259458507693162368924073274580625852032622025232852500349524778756078067271919287235129633682513472938603461357536502482679989651450404183803780673211317190703182678060278644131253042630966675551446199191295739859459708283801088682639425695101935513094427027831754344588643321596680978846659779115026618685212456544788467749444574669804188542944115934334602412450232209984297198797631778370775071488946402183744034560832775996813548520572030895562339409343351543389122329042066792160394851912952424353705730827107370607761507999405422219338730999513702065472635522410911209903664510887821092680292983546766822926671323283612335395086001917723887661887040704645399693114864466027988428159121711218394579646360350802222236465905937019749605037909752228206894455036360503740676560933112156595807733999074425478747253376289221631952813981204085994953630794031124047831107257121332999516756073867123320506974552153398126379195917906527069344790746718787776691494502789758499569686230371170393350712996097180112136519080787352114103263971243002205806982651439829191517941563588355233831222909721497947556964679280392085823336785053009350548728580095),
    (961, 930, 35022137315710430571762680942486470743155054761977652341623287404968079930662800109602686361426500909966925649231439765718505534131792550460693323107815080056484400156680906304175778615916785695387541476360004686072373397100299407188711536798401982882880801864280470749339050406123714528788973865377364980041880807044454600817676321057043109589517775077975754875661031444308662058257937448508836717867917883565783937405661398399488088184981116614606490656494636854947164417980168948833867160099455747528143617934037857988449966931127662774253670989793371045010794508329753603630632678820167963337577959911756313509791701946039683738099101739244660297428705986970183686464900262307804169109882820932180739679014645046984551005754016650725768982757209262073536032759365032617650330530849866772054065181329356133989027534069761959129234005008793224581274776918307437976378658138722684662038256530914789253391602747236764980066405499389622433297585400707631600285438228284735746837062427155541320981593530851776056702491549976179675600129657403763659981065539156365707456769427686600624651309026415438445438144811957965115622485459997284368044994477960411250403325302975010196536748531131463946867439970208589510905492629162107110306972280682176255149962378205453013063742179870008997161055949873506623349628410074324716341624992108327329323802884673822867604357537757281333079919696521166531582067515609072742442914881326026586834908686227657469677365685422915250283520141261517353741239109151246914308073695231852282696176640606576608338566819403866683727319260691189385932113827573989994195662924378039002590553507419680041172096794606479568073097221559677547413131840593224554243653932865072152060566445019591869371944894034472775235138242072713710383285460322447093889207995515228161103161897130938551952656992418509058176392585584327867971151007044190020326793305916352299024767241001387415487315168658061793819727005980172658616850733198438165027686710225272054959783798825913581869739288510159730942133550648294342472020476096781348063722248301657779898684859089700736082878270281197308742248764719455516218280671762207728348555107808437918993336669473192927074699478514647178220753385133915060845186305618203942907816542383939338711916368461103410881254024238769149144281592580007615142705936559148015975267926889855115060540741789698691653153697023726442980095089533532565867557113880722907078830132365118432080563058870079106094108390370417824705230794381059956158908554797264847635425864617354616384535609250478968939761316856852063121876871069593693551162484152401904893727789475456548906736917017739807833253046452396565215496587324148536249003979340609299963282974762616553068015474053729109540392498986790957597143126012221186973238272554862768346664525796830914675808030026792964255428558780024324461654605520273741336087124857990611784248118835876298308760025460697347862210564504749382523745768818815747003134467660351442903823642358522432526125366564647257080114421159408361338698414755753004365970843846914984310801419244056881614795286326862674239981410686519837529693474999080534583525497674560522067805718568071108213501800048106584669703554249843470054765627391),
    (1369, 1332, 528754703902082678493464508979199736199482330004471019190798354822101015841567541410954690401604055515419852765644228418759996850138572654471503379733697492853319495861022575061014480777951056329428405422081905066017229280875855158013072817792676089134637991870363408692323523993100519415168291005220284539675546087817851709907429134674384863566442930275442524865077810411933341713977521448842262588230343057491321330848843805419469508440393963515660766005023646989528803264571156017905113255054514929665638016316466298078417286729289611070188987253763909417081413500680516384181563975593846172508678938169427098394465147462608551281214132191889889953392630629734536760092197840303611590250209271694854071006360811803022539617775694981365026814033930358910170691747932504776478917792527294644437340472320389096629964412330265184237365557432718392811778704297718841211968245412263888035432700827526507576735944975264044355593729365806737816498409348856812338383837964844333608569933818389872919361152528093969268179973181485292837064923791831300849589456619075739958566585109614439209906838029505658287439469001262586223764887982730818228863242757329614089460774928211773643965800746956313584953250870084905042696822600260138655348340050761450063450614641465698660779302756249788292673618228265672340811489917529189371579785758674383272942756028577826753969230477619140682725572364814212241594332709685100115310607051445155525105205069043611234186130025390847961576846185369418546160039691809108323596299605597548188363943007746392792803050113483671136430147661006333883742691744488851625380116491745431468548510509637340944042996125878335770473378994822148878189635178088007710295078374105509468341386893730008882799055838052865055363279844556940017184510465662672514639283845375421873693342535189777174141969410868498874752792534039872219608473215853114297597106270672728649690919873959767033746144622339220891038736610016938572259137990146389069833539541687246116646508093120717347774629475258728082512265304349758340629972036455483952564017627616607537813200190121214982207384665182753604052455101496909114998684849259582047197756874121659041378602017737197181875690787729341765729170460278305077247247255131216535330351087415199127136350908630724449199196696816904353745729852724179043635547569260057197114710719448116865946232505739058718488113706568067863489962949675613842015741105590546008243791899350122819540334317280783316383099043114766108391129141937366111826318371621188964582512731983654214701706795493447389291962231428199017730071856947524243707468828903428232257751148437205583239881480162920431134329691689914234950493637264616017833731540241292064550205686497761482388374532428341965629916130273406430730804334785737118754449174758482334852879019982726858432735859559661376087214043855906553279353534302584172443392810688806970269847365130911510698214239569355345281074567601677763306802856810144535825997251790729575458715124829170096565723193755001399226939760057632810243096997698124183897698004919976852936047377548728148449890352962489627852948583473432593467239568370055925565926469922751797695046171978823149955632495359666716941106442810715574470770713265907701529193976037912764575321108607405352249418850750615968630352100348953716608077822132985805252089657553309109689076285264263328487835501613692268756850897487286036308628046297919758364288677827238583053605887566537042952166025498718239972838380874083207763654148680188438992104148696381961328688175026189241114990690563845319340921459913926865176428810043584698067219074807870489683882531933590232233132497399274611014644973992606224706289828853464383237781814909703510557395611147951064064437056029404309962235714738220986139100968957519310656192991279898416845789919206806036659880682418876815712512170413933871413318488574994650676132216833887912578712663861506124744286120565793084777000332076561893345204693368990410944965322652270344543240459642774658984552530591003811356247664678611943319242511141143318480531400900018350128071965957232940676099277679374482758660480120691116282684478116145161531654345137817035552626519171230986178110529518999551555463731922046936349218617038035968393555770254373588494963552860401773760921438646548929733672291805976924922629095450305073843996880426839661506251524914223378919608435991274158859445715151661755193371339313957523450461556691434457251795712921185491315105783169876226123531327988186189575073960471800914243768113478407021169819700951623475168332719838539124574737197598336824347258259455)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables17_valid :
    tables17.all (fun (m,T,table) => validRankTable 17 m T table) = true := by
  decide +kernel

private def tables19 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 1, 8585742335),
    (4, 2, 17175676927),
    (5, 2, 35184367896575),
    (7, 6, 221396992908872124415),
    (8, 2, 309485009821327493714413567),
    (9, 1, 633825300114114700748347410431),
    (11, 10, 6491639034614035782705824640534527),
    (13, 12, 32696352839002020622471786746482798888959),
    (16, 4, 95780971304112619762053747722072528649860815049983999),
    (17, 8, 383404470772929272848087312138665456151982662972606463),
    (23, 22, 77799960969975011428938506045476937609233041264378073823282314106640533503),
    (25, 10, 177856642018382099572881789217513314151760694481884179812692994577440633539004415),
    (27, 3, 254629497041810760783554027700010130537652424674768272505389189904576494232000634327926783),
    (29, 28, 7303541221067889959189063604514854896303806134364666023029520271870507570648828974131396478975),
    (31, 15, 4479488418969496386704968883305576334411889449241353199634196290363338776152985132311721390981886511103),
    (32, 8, 9173994463959766602145412436974077027229450283934575497545966599105153778802058438424601838721629218146303),
    (37, 36, 2906371858757954473735452553159116567548536407417055511322856691530359594949846295429479183178856644994160144257883572223),
    (47, 46, 4818942592754622986048143900338681993127423311573278490194844058023896600700805601804275088958154686812217195207917453563865681766510094332247872060262399),
    (49, 6, 3514776401986872174070733209129673327241950873673372360458379210818114020621512602795222803718763823585537456703361957328109042992735417418564858890106670417919),
    (64, 16, 84162174424769210736742832511078234353851968164459913739531633202312837458663393166852909927857436743862318378143092396009723612044265506248056902840019797352344221976586901970352109752333536445155859994031163391),
    (81, 9, 16509204097989538948510509296613252965375723377531129846654661971039402223464624402785134675821018515596394331430739202374238653558973208528205974054899282118772527540289973164358458578223414689349195951763990878894672775879260113875214066367621977596226946789269309439),
    (121, 110, 1258823082650959326095966118006012218774243804254991971649326365945178867874798340371574231486673066794416765480033201622521040515301762706122082124854211661063728134875396693976377954209727474290859952171745309873162275158700295948513498170670779666515545884859939919918613364587025052893032348450183966077207411577558736024572883559285623827309739227506637554496017762822361921776017268368067266559),
    (125, 50, 10468571646535060625950360397309801529187903771940427099435812898135987133905977956621471652671416036251390189636716481123008540524291763157599199076914424493817080692791081583053643171249596070804355177822640584585172453298211746518055740752513561454666144596219855906107843970462934582363204620724041294804127350551284969106631720067270958252386368763863243930188431849939646215153477097852284010430366050420735),
    (169, 12, 140776455761549770140048737877182913953222800685519814459217131627032510267801495091110403423470623693108649445825385945319055202697339509005525832923792430460988917094782775096348282588835852150100758653451126711927795379718479151372161863681132884716510110020132377705529101147764965351172783702082932054881508189853300619300407505140251645692754313973785852654206244096715350372943831327536185688504869362965956933864770154603113529850519684255636070730453288331598924293441597692611844591600426666598096288910927346063473294471650930222717525383817725951),
    (289, 136, 31322263958853382451158580218939698076699712787943852289427954806728747307428829373589890067971390192521932784419429448502762814240313099963894795544943431056559294338658873559874869002677745983731227777741972096810786831868788510941674797442199489049470655055263552528943859572413791360984707172382907342593094157244122299691463772417911667061915845594063920529041955769842760394656731479694724177577475040387470839901790924530230714096056632166605074559793732260088728588586412946110962148544312754892440918106405372486375810393630249796709539214827145308655840930944530815864258047374254240492992893288416955483772854370538122799947342874931864920007386402586019534667423752826551181402031027099355808615720556811067644514425211240194045401141101434464052753245476966975573298397213025840415242508550966240949905730685719442034817175217507627259684757968084551245657718737081136131543226116372028797536426662729706809689745144450643884928542500632659967),
    (529, 506, 61044233606092588361707225805285997964981325031814146386407770755671578218970466885880914079733282087881171633972902713401738098830962240268603528001405813911481791905263538283621182356500212629248000200664909003955517686587784727911803556280560421930103572336724963536598244933230785859577805300646743965273826707968883758574621927624814421370181690573835284500923975982997240085693158117295547965080535617855319180808301492538737422071455978803225106146277462534231120794022377964092233603787335663491516134242808721707363770221661324074836930847101271882892740588397520061789531859804893433535589362929356031597122345071317913117404567084775356706461642028511399844473488076717717557850331139650386100510082503570065826550504459165921334246717532170911337692882970470917272798185471455632215897056980020561812161607529118048961196308837343708695897066289359169788497817305125259948965300395070556950493925477466488124245711370121216775259562625456058247595249782804995492975852776829582459947698329998716662696350345743591413627774626064584423277033783449100481964401172330181000783161230100051603579097685368190931904020557977719045772391397558130614205143225030444874871623999004626131188878680300007539264179424822558819392134225241226823209053034832115056501064699618829391916210678295506110269755633331673633116677298123836007609814732757343200524287785544437596024289620963419618679475094878585981777978630751726815625830107011498274467710954923323101956145812638132245951438783525920247124806791905094212523239897181140814022076656732618315143055272763133249824957965965513428210202481666714199811876653871922251699123985005318104208461540082114849914348255921919186787209698447839198447241251820301632651346197770827426607011443706647545855),
    (841, 812, 1336546994645118664583752665170828886412678711289964121877469483177478683542240301090430603864283167233863610596592291826408982408262690359594562232844957646166682862441285492323150845288228819465527496115293499931142365903587173603238742609752105644679281384290584522184927896640204241570195154985094570526702155947680705760710768287286122740768618078147361506787594535804836934501938315071609242993344890849255507006021361589453850891595446056897871698819443613165061793930945959615535097635010745871449256916183037025864636704720582750497281068134697902085395799269405657227423943682609954393187269648666149837339957190639065273226369519230408213656566342855660464390924405219685892637633116668504082008011828027611967815543162945608668235732810292068301852464330945886718934864277425583110755269505421565094361065830581304725577428561566704976253366462508162183605294467639506900233750922501378945389288643136948695904908617840277111951090104491700929302034354887797740615399084132220030647170188436001701342127824598418492183244186164802205159658644661974742378916854705764873870448961368321738675973319455616944897499662643506991976421216693359569536669602833852208040876101900149394627427522711702092193595877126190717033999071890939738792453171068290564243451846785888131493917278540743173561965497030181103795632202817084823325077771822479528755933818486404259320125245989592153189816433714883661997308999930760877310762712585285096646787689456408155202292990129668806583876331440740307490793760933994034731840040128750085798071197536617583093708486334374770696269488932896168984589221327787671129226690472685175176377733286011276393399037184683820235891126638465586269790388698634132340552965110784361241655384457866900509205501077670453332345812856928455831418135360565762832932503858895819478688858206020712973336554786970947116421165564758360251326337313383330889338450452841342088422069020366484705670285006073372039696227727370664324139656231849972937281438330804094053880865388277815934860882470044092947307570807503480710354180386005631289462126474506905872597649838121997719623997046919679931121387017252780809079578391469132045062501090527596477800375728309306111990222906318853308920709340532705657048867347885720200378859266444978402862250368779530428922077183876506025926895589712332598541057248997870863417724011282292593474161932533780720176465280079089219071470606693353040981427892047715344921866003367766597993496392116596883116215120687208103841029851858830274870769224712305316599021285741506030250232815557384624033657143070577024564306823287646002860720719495146724183629715686748972528205772246938762587413232352895802091424537804020401332884326479230247020349272406269368779392288037393956137708691872087415987849536578495038876461407266008275611551743),
    (961, 465, 154199893961199842833925715756979352479003816808475178870513253965593204882549634153914081772567439250994036806174648570013166431324884655839335174993310191175753570285104355012539947044321956194904414486540819378126336588766526779192894195447762843072479073701612269785286804962293816888558897260909853338604242058544904372932183318966917205718105929190596676561290743658760614861243158448018975377520745530332087201928598635064183141627120333898024221053744589167684347491807093080668893142554902907893528259806167473237015269941490692227697507143921379668474267422876793789149813621035100839132198192458008615494467017815662131208263977758710791687560503220701456178775851175978434737650763306016781568389437416590489773029138437190307505114553953849904101615595172274691852272907338674299242586715255658039067073823934128687680880518377435759916407287556761471629352140417907805572433762481237504434965664068254701740983960888776009403795275060086407794132233317744204560049904759233966483456756645438916042301875348436338544536241863934979890818533547170429305913909037659515421451054876512131605645443389235445019853855911210644862853284112929744708201743106124781226137006698897094267813005826490864913392811470088620072065447986198435938209235294430603303300489066250448755693514475842341869716967357298571559144007414757176671514196773734334425312862189169241492285234286314777100349262510852561409127908611607642958746001212378723344209328429789389533166554309516751858733199766869084661997048289371069517238314868246362563473658578044633647950862647943472367120681299404403315930178451821962087618888212269145265510849278124314327209377311812106747699398047762056339611655808360546484184211791194652306398223771736823820403183877824414747589506871877474951066767428301131938808937633472253899322900051731167712134100410966147592873121676034712834380414692669162684684951002107220551708057881198409512591244167994138569422491720964064585834263437850756223598149984133132616498534662176316272850245152307406369224327118948556028544959357640548030044638337452232511946541645250564610534279378550635788651399168494401501965994788237436374567209582492478088884547856422975446250817526906340149563426463038711878903029032679599272151169745569884143961491883104851504017744584505625201512967535481362177514565102608157600298113815484501321707144253151996885274883703255204592909993021516681205354215402437172802789741515766425264670411584778226470781776858782283318432802975166996941020960041112326538355539587273182908478529018095623954130314121302887806997840047764498140726263614460441516830104543422990899617378200909588043179843962157554579869660971319754490400592716169768028971747730595706833229218121298749954935545594464810548237086796299775734645808487551663501768492512121441442375903427930737774723492025025651244023449160786910462730522975660119670560903371469181585553620156775913269358811711526694865953478879055064117742536962624524170720220859024449948012051714604498721853500178279755911633494254388554191781245171801462416633953908895248484654369012015092654526833239149478196813036072866998650265559663908142805268215874395387282085479133059918673955451308031),
    (1369, 1332, 528770052089544067332316133763278444230463808436749432675011585982680298875248802242609524622054463009374002330941524428225875681836955551491959635281507891414893820269794727561551236989297708611172784113627090397783099360691168527813190758754548931735190423408786307112279696481442850606207539705331480001220624753059077529353538141587035204026823519224870896797046565955501903225280035116735386061087829812093262385377874192448864536885555123452597971475088926669574489468667099336972488697439421767073466239842672056461761980438620313927592104229242243935392048592408771720307204020869165576683010911523562472495796985292442538124037576659912183893830703226917041321841066195387479203550182882617643610022266417722468796473760202294875054878864344853242062367103891981981690298650677665006186593307484073457473311628276673519762758260704994954223525987659856245402470103255693530647572876518286068096743761309701101232476673230953115110525997076117268048600750192927782577936390353378242036190486433399154862301090005433319774170412492460038441107754911448597950735162313368761602499696762462950594038658986068296172812360087537228692324801719754019191345143814236760234978677575571906744744746771231730703185651786592892519328834102460451834134984493042663377506312543353754592678574645037821611472341589471697310165403003328533722164029534935865257748309088415146897011438060987448086518847789603371488560592328739228403456987917455994193317428430736686799337028923700210443042990636999972009011036627802259295505522595475879241830604923363704865905973878863113423675060139217410869803699907151101217001687988440330712225424401898686636230240043783431735086488214317567506990383572142408381681366946528754978776931927303438967482493890797212456091053203390572559797972262114024863737567573347645319921529750545682445122667463135605906453468687779282786459317083523072674085444736464457368094443690002240971975089789052936265631224402525060445145710559129370455677938901791744803064815619357515954124828036770452014123926728788009240334339744492259400711568996100730394591875657316931112524943664884054741891182673833294050505863004448193249350579684325014110831633776570360763453640674366442154933514410335794402290993738787341721641463304252605103303465537780830747665401702530422774203499021269843890537180243261973453875534681289725694495307166721749380847007808683345048156199667746766814203959944677649387983603028173867346380903371082235372328656037621945800626282798365910085995404789092691244716888466611102787317698189229706468320879150630692270846150023705163436566518524006594943033837019068871830456247753243192257816295744252380914531853504163389909079189755796450806626631964638684731951947802782201564220525468747073344386368794254730764424180457506824878366821720662163180160527134017262221071814379544350613223422928656304513227797844050218824365519092913713952613026932201640369327449846933770969899779992866431303284793139770281258672875166402277491430627868766436111976960277692291276982958920267677919880135266491393046653790973576789255847547157464096735427129745533614248240627282755048774266726004640597526099376401605941251132382986491801670295463805547290357541625800542873735984772436187278425453049469596800801876329578982020468818749201322777172284787862079676484787283447163775612092438527308197956832251343829994590370307014576782917325349855151674867620258131828067558846798719086559675786622224939007836647986521453288328887227355613524601102782785724268470929517734511342751118118311563333348349035223038870714414000360076043256183835727625742751183172154005130546119750907292400702872679286114664376023520086239084926844925906941115998798594820775580341590921984274785028187590355623074212090214517305753692291821025358312991223207853748129545384482371321043530561531548329674283558739487624496372225975774860386430538112172262660450027576147512842646276559472393103147651644004526042270551251569747169625724126809909174860870153252292519379583125026260922957138566918533717540528086096689649509670906498939083849938918586508352418297901250292010129069652168489472002499564065093622576055048439980945347129321087004584987359569419444659177346461698450471198458624151072646015632192580605967826273316751129781520506518262555838697837427468218706211337098970208107740039860354579121296244187685280981404098395413279471323735128493448970282692553007330722209190376079834776861397540350203828657285748099899304486325589521934267668118822519497371368707504295361569134502859958027341605417382840319)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables19_valid :
    tables19.all (fun (m,T,table) => validRankTable 19 m T table) = true := by
  decide +kernel

private def tables23 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 2, 4196351),
    (4, 2, 17175676927),
    (5, 4, 35192974608383),
    (7, 3, 151115691475799600269311),
    (8, 2, 302231454903657289484287),
    (9, 6, 928908302895531146656876543),
    (11, 1, 2658455991569831745807614120556496895),
    (13, 6, 21775414326924182363959382555588598695935),
    (16, 2, 95780971304118053647396688887711545609729783701178367),
    (17, 16, 766715610942452729868289079475704143751916418553087999),
    (19, 9, 822351525234027341589817185129903706205540394473957111292233727),
    (25, 20, 296442271975261619672553141434359932635831718153670630490291793673790130743150591),
    (27, 18, 1119887878337070063931504511030726829650538094449263288299801955768834535660386380679167),
    (29, 7, 1067993517836427951995071550097818690586520850492283556703325343468744330489746255116097445431295),
    (31, 10, 10944797053123828290952146918703802295955592969884949186186656465230320305953536513933659819344922623),
    (32, 4, 9173994463960286046443283551594520940742642976693699046201367856510012008289499738404209038256185993594879),
    (37, 12, 1129734321663013351895784179566203653737367166181931588394744885575088225179261059335041675122712007710731598224775186431),
    (47, 46, 4823035529473177127043627111102589451541085745447700599683820522074623831858959826162166493565525294854977819898211053084624174617701560599684656327034879),
    (49, 21, 1799565090024305444192175841909459910011960205642625566782155620099767418009749635972009552275085231892849639310577643289928585514721197185786919639008191128274943),
    (64, 8, 84162174424773976115855837854936113315845832960463089085072194670415904231428657942798123298522556363036152935075182094357070127448612679801839522330512002282822185757088365627992106943491261823737001716404455423),
    (81, 54, 217780529408986899810677672098106022111620077243767506786587614887850630340808480038255622698646414753208821274976631370864406668428381786037646771561282998418696431679780586563496369788612730176362388415161057872728431817519339266076735930590979856467329835115481087),
    (121, 11, 46873159553587976341932035982385491217690622241485383645812181356135696907191733717097403444040719425590669624411116600883998200906816017561752278720641459428215685654984007871583585360268840847388601114656633954555685118557107501196594172508831864616437107361422822865957419847443190904457278050252064188022314960888600268173460527767042945300888122642604390053755314047212684585513128025500923463679),
    (125, 100, 20136001856359832225260725164013519389340940491018190793283692762716091801594029286328708704653141240763207134579841432337396572999138506804273726244107480813249073388414447768743386306384955054560446816311230915105283913069257380720265228927885523076651956561117074550364898193405744701093393822501394786160787793956497759626663195804228116579205666307085165999893495387540593674671793529730808490470588509325311),
    (169, 6, 80443689006599868651456421644104522258984457534582751119611002569934542920811270487620740913946742749406500502302625675102330470766167668296501611809074235070093766926073864536920097929810602148428681325079313782727708508656125746055360311669615435067888176021702756159364089919950093173367570334176025636866859500645941914658540298734428884877451764598378526556245353503004066757210721534516888407041375606453177882508096828794439723742063798022606366987242324763908666599782031402846176004333807076876065167311669285042346128589102971129208156660781025279),
    (289, 272, 62600954077216246693152466383923494517711935615795036319993012505054480037548719753698246249128347492715436243417371901549940024459426600610210358740727046668924397429788514807097579859705095707947206978805284683332404293156350261585796912316475521956533901244674217718058019979073372310125205299997243186096612377673740660207330510058155084281368753517462207791352548758088012065711084497499963616686911571994178916018976894914491228525279594407202217737875548684221607519979546260367792566612241374321941613456739814648605663416436987519822790037508354734504724076645787434580011042993255851692447870593761035502520920396517900823181654691109087414372981869235432800870844429980120166993821083874459871968195168147623717526825239210362795865535088125131120214019709871887688452603338563587934692494420629806152401754018427067771930579343806289000564601930405642357667299482135430926342010494068069558558918073897231930791107275900846801851454742346074111),
    (361, 171, 24541715783883688519680401982681672801618322133195776905495261276291474851869734743946792132421169317758383931553302031223735478421720100890861786685881886961856137041841810878030797615295036634091146068218437695445817143772033173416380623368893147762316453545299040232871655203639267435139247518581586479781986601971148344395795565347970962176776401590196307655235787649271479110220996959458441483637726565379165551409184593059671498345938495563238253187473359967391951393728018269673861699011303302036134069446997781756573499706590839195816714451662244584024676888651847172702596583208675490765514035467173261095671754833130320322812450075051677684641612438373466092490452932993083108044972137483986775053581045871148867293783779402911671263067852081791860940376649009181519848843161718032332614620755629233538476007607580245563927159794908567936010530472817271297080570003814853690575307747070368898280856852534604318931833462344221492030021734211033523567279766815779593283260286612075956637854844733521812762930877727169019368574261160651833346996861803562625359104080102423072496566106641154544553730350436398200887312866940288061010446870138879974571033213348932057865007023387208121845759),
    (841, 203, 6737362073252087334404791501103902854239347961009823977372574245078943206457827811712397123937387539148125636940032820048244566074171816656271891321087594815474124909099470237777335421556996061546282141374198186280973820810739213853262716500078864103944136837263213984881959950544844370243195679946489788573164379856559615900264847823288187364695629500318319696636162590069290251095554607843489539593464502590873073076068739158546883242553659356504791317774245881025557402928522472229395647465510871165924176972632502666781583326670322190258880846427269719754536940130656924377393930524608996431084540798834882629851825069532019004395905671112819690406725429451203617869152385115533208093040821146190139831511512012025768030304310707796822579293588374108691233073678469587015091566201511673821818572896895660249269272627064456394147469130006157088404266457022606094303552037885368125637219805123967708870194143443998250780538374846444325549326395252034845609593852305663397789814135985564028340777002031595429875018562695524869798047850768285041014288201045306120777038396689287949140400568112559616716829454765718677080919086396369413289711108910559338065686835770975668311569668394308370670142279663153655586829094252862005712695145744975474868547401102078798441501128537108213878761592042367510243417909724727253014625480645185269087287593282511307748668276105609381390235316754301208741739617132435852600933511981111318215970187212732445752735005362830120425897809709309004922024327883883086356285994035109643246245189943952272115164382945778237090421698092985772880056238169372088797551146135846501963221520792096929246785187332167862629282230658025769368015336222375251300418801134926281070866459569257946722285737253984640429282678837800605308180186728804855393157422211273710912126407951220747015087583273666856891770836373115024590196554219866447857219988718731153996288950507569920970078952066371763108593629023888849254359091767097524646511874558609318568243859596894377533272050658045599388748411800016254032415719774612487679340813590441311386941975924513146963539222109360170470837634229501372601932835291956748714967172967215843484592121295557358878542211149320994239359363712140906445422450428589314875774596453531697813942360274569173987867651300983870287821572965894073393614719112763615231429995928216380225219593314201360501490258764614030730628599985684473821882599436741347546601128812035111249092184561806682840049379599044716289893129756406904787990263177977182012557753888784357222400918092761455496910844567239869504362633366417093953864487288613165408650366032996451692647071557343497411012404293228836444050529379035784691251875314437341548674739535896586487690559562571458984398464100057352409131972106262886228135013522232803231855791506783784610960508927),
    (961, 310, 11679154363691479261315631078471708490310211042454219077286688093803640680289020228426116954228436148232061977653876461750206122565095543499362049572083164501498909026883661071504903335741146829985355144063818969466781147087891806555231492611595543529395855741697479169062058913267595971150760000124351714082510256688436490627759229954002559418307420806431972840599194220277796431843816378510970975623047719762141003900719560396120973889907270494370623355571598315202379829328953723496574434657153261172991225590906811628364395741514455843988793101761531685604983912575288889781100151092611363756232485164395198402868995377370947888804923634316707326259829208966810127820417716193562176493299403768515841776178788461652842686119347820097090073587655043844555606753877738362079838317561278162276216345056257911063811962983793771108354487843542709693210042221483933826071899643738396997833179287950909361927435954328333082100768628864882143525608466506694405325004180857027147205688111539328021316099612246179882284764663122462995268791255117784003974064223910332733179593362976351023385456580112866316241313511131029483348744019383358081149877894381336100130967076875921304434662265026662042120367233412535772290642842104091975636217480079602509681202180584871485896578587300493647330320157736188741702840552837856442546245435406458053062946442735033948840077232618576415396506490977197829035116251151509927467762420103597437154418018992073445248199254044076150204510008605792021881986112437419413583321237739260757827262707137253070703007274198093893902939511377588568944838792516735631590513291419501051622123885597175455171594990068575730703195190610631005775940266808332880410375109261456986104765553691393411716765986688965687201036334828213350622350487396254915358834779963654157347682598250064764098584343360263961466220198230987570764223208375961856079654611620253320241331491636614239828662276781491185950740945576704563488164315729535059148150091058933421154504235806619107349283602838915199286196791399869437317722728280915894930095980882091527330260084455072521733883971679583128683784512929573014984484721032342032816492830237778447553261023974491416782917911020320881625636692336903030171337115482291983574165639987013866208480355969562862639554376305822682007469566114094418826173017150949138751358958401208017143980698448936895506332637065779478262524537142953586593321188522852354777005204631464468230771965463492732340804171185753572406176219895600280979472156165425382083461022580271337109231953553934161057103758690154985258966359678716536511903443443329246187217108826443263860877832595903916549544828476427605438912505043660529874710024095468915979218242251685067891276893648046579453557852406051696590770738557234184100903038888846415138867619570112671076415779445634419686900890480958684832577370439040004739750240552352814977814074725682593882629613938260051417291395941248944448944118235148302601423565616879951883215272261013436494936410099098711400732251173516575199323302347493420714954137353311655767140670122403749165025313558285776359551558228775393187130013749589949524388642998793770846164265114057556597286184337101886419732247718163435055747172351),
    (1369, 444, 176880360471370542606189023638398975848678646589073895121535278244695620214602771697492523398354410432566928964680675856861409365687270223710787817882556344799325139869894101312570392445317561644323606838276166541878563586330728138614896511994699301260347184778689598484539266050621144535143063205290711137763564932996740779952726889779691391515152864628312482404339368592774389314134822859298665867575787728309960626491453846173076613227467070603181047239686451965600302612556888831324417040380629812656146908855630898722611903581832164214561036323479984650282682717269319311313350016895589916494953141196494613861626366659995895094230156723416915241900471932285215643205713008679410727218619363100866614659246530884827925534970547056699355970723549144429902082199501624571100826054031876477913844909523369369724776075142852668580852343056787036191126026087312737967999799158275148147874558758225559413200190497135746781264911156706701180490224587551590474759071828089341271387177895289360013896367914812127373896542405930876712284070737978131464630190184787761252584186826656117279582381578449878852343713075594880693301079530595946122024626530343202914356544606921449163357081170867691523896365808361041877408015071655948359803458881271989609645001215122657806538372201025395238480571652146365851757765554719002841047569245784502682378040179570654535372849533513741190961945209315021150632308358923676330506505296611740120363223959616535287748647047892881316911523687280528190650951079991608439977072908240326283206642031653929782656783352485327652257702392777471308967662009176229528762619082171958211645093498461556671202778367244042477903757710548820222660141832958423899364619684639521425594907785754039863770648846954744119842296968182483380550804357332940760948125384764429985400170769076681044226638578319896027049519687787874663400930128310228046083027925942485302592866354201907943652480376961669353412659063996344186261362438215048654044313339620187493321531696451533945189945142264495643296777876923784550352406035138311604424308029237763526793594837901280992535238272287271115659989126041352453472532256005349626435809369455174423001536276356461319972403035863664257880240170164428170726115940637881249959362625474719492314431821760893967118611662328178144263886015600611664341764465190750448157170404203473260294683584423604872844618377395774194369794758028581801831757852728612144360594135863631579924824618087875809627696255805177166496389016324606357655522334647247593328898680738331767232777269125639364297148631745589290689903279377917809698231497642735990307520640105097118614147966793341226481043766256092874223159129789690522403113266510969278377682007130910978705477328284075768843445723753606035368776332035617937637021430750522756687862127176708571810124533540279693187914167193901457256164866382303606447477820732900540243213437397736235522271792820999617664035820730635975734112096702120518710741983307261663310556083404920200821067821610338892616886168928279877619350873621388378730966310156688968732462920345802448791222181742871390822106705773462415716362279655546829218236945787651908485133852066774885251585579833150484973455173452844793661111017710477063556634078108516134154925688109022508981022692810580609175929487232049693760970043368027286883912988842640032318649356179798524790218321695979753954695077641886872882288113053193283887544102738155116951238554161128498402725854218971723409820708634603492728028876530298519505988341851239055439607918942275107318933697836299967480976047750288963402782147995240221065828853224833200963194831997244550874345171369317337048977400098578372288493642356411032600116608746012021522133375995125488285817742894873168845130345456335390092320734617162250398847613572555231949750729115661527272575989490710105730634590475256548301118260943690175084414994327431619469118869183847821527782775478669980492613985801606187403272566828047469595139827748100311358619899663454706436582061525847187680020969930561255133577059951925415416468247656320410925241966883302241184802836425309170190842173341348183684118149552014709436501233566590164002987987168774217919133437455747431549919885740041674567154997098557519318864768548017413123365404914639609904617758132349721926259547331811992787391746565805192300011665760442435969485300515490579250792297780799321376930108062948913596379335836364030460414986835957077089681057368771635642769635023356994297117322453925434044038558299179248329663715829646459783266041575326706419372769747279231467201955685835129655497066495)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables23_valid :
    tables23.all (fun (m,T,table) => validRankTable 23 m T table) = true := by
  decide +kernel

private def tables29 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 2, 4196351),
    (4, 1, 17592181852159),
    (5, 2, 35184367896575),
    (7, 1, 151115727451828642646015),
    (8, 2, 309484936106426367920310271),
    (9, 6, 929210534494514807637542911),
    (11, 10, 6495444461086168153823799788177407),
    (13, 3, 11150372597969138832034494573276226715125759),
    (16, 4, 95780948490455715549273042667121092851005888724469759),
    (17, 16, 766902820078595699435961432604210606529081127794116607),
    (19, 18, 3617181216277800755140356517395380186601153421854235699447807),
    (23, 11, 14474011154663705291083110486252424748922309694485289588514071428101249697791),
    (25, 10, 177856642025283852501690581715086319465353811048663270524329638772601101448382463),
    (27, 18, 1119645044870267824550921565346257873127325317517377638145262333577008935051402445588479),
    (31, 10, 10938389091506806566621369280040491546558296208418421024535189914014693295897883381816502846417274879),
    (32, 8, 9173992278845548299228363440818863029648591061585993661460689998877882046201851285177016448958750726817791),
    (37, 12, 1129734321663013378772710405762637042576691806761933023668504593350110552679676692536314393359559231289857494790466177023),
    (47, 46, 4819761638946374165762774213718290649710407548771039043929032574410394880205932599968180602929996189096593759242312213117199096312688824348317423773943807),
    (49, 7, 1799565517817278503322570561314579177288005658354734829272368938483279018704570142398952190327830153677178551577726374292823469120976546841419791623271264527845375),
    (64, 16, 84162154456925601875395809050517546917073147363519065544952012801379512170197784493430849662763175176283278509283673963248587561260420428611202117820076776380947743873408950339597536175333165091825778200718346239),
    (81, 54, 217835634798350518688549318249728191040247847927405686111483861871202776947664540681659868378931796386577887673258698447189273451120799872393009325029903386291815039274857731331413775121375553937591079016368785205689644890507756040362556703359791601699605995753310207),
    (121, 110, 1259561141422357526908321616430425630469894378581576195095129969050880540527113187277620827310203512253834343462462681153810945741952553124606965641580182643848811494749379177461051610864890673286949547984385545403150243757395687751308314767215589951539175490246711284186302513192675056966150868566728078204614639107013986453773517952690917192702024538332958347038527117171053032553870723191167518719),
    (125, 50, 10468571648035001485805669433545803372868787868480990906284442346811163483039612187995805397952520672514158597717377127224978388366830447869305319291972205252286870134900093813598684795390639228086892101517419996309247036368557325820842996115748914661497816539762278423895455575479912029913361704323013757134538503466921459140409072908921403863750023473533900404729678165844774251652886390086911861262435982772223),
    (169, 39, 41187168766591338900343793650569622156002733307967718429636966557805785688308933358418336579570217148994439927159977765830309156557782976142897700616983725568005431518889205893172550382369661831379500303888774830066789544922314426486113220776292473888700262047204964323663992218605731125256256647057954457913336486107048139846961477071876103349398408629670959914932488090475116569099161520378055217544477169385118424169995176081070664976619455994457614021468614964415391647556003564809214964200861472379468724779280644157835437558270010904114008239151027062783),
    (289, 272, 62619824803524733918720803825549056775218526423376079397912554067559546922425582222455227795131712720895196662836761549542926168187518215687570938711442520444572001290425694316902718651649743288132377052203273485278872139088187507217040741604970489981598280944378865643171040038387030051615805176607923784035286499981075338125730229363447303093677386886161104044666567654138145634739756245927499332102123855103419562786497278028207985733374742362391168479046675665150091731988923888081327279454457037905566608922579221456863112601015215460464236036040853030176643103832166836110975855417079217934395187438501727792470618984061103689079965526752322755033507290612189417349552469274893014218454905956152982344747251612095755912335407792936103408891562913746186279172231741212330971320670054322843113659061379992710345371186621896439135049517634293647336802973078100885835712813109456733163547063455660112482655286763898349454172071949124668417914407240075263),
    (361, 342, 2052062826010856154423914709682795526967176954214644496666579450385921748550787783244460912079447217358688729248121304156415849331224497846284117479312075429204909344710535568565631537430074239901268693246076043609238795775584955986646219396562447082086920720844421400297570461263569381254200778294927322036991724718110374527095216443725611228014284014231002068047113559319883039374773867710047828712176260730012338473082386036849612166457969031860512868233413104511372414369790821069200724497312697058223786429600325191996583226458626073621744149377837739880748003640905280220433293973158477586079081664028477819998397000697868121918055528591142063986541768186671476225077846093114380229583214231341508962101383186033982196705497132023533363174114149548374470483883437336413342692998233366688493003165792043042037906450819904787203532568415185344697318737012405347798140524610212514321108506503621991153156471275964205884815025898278713784025297120769167519321391096690802820561295109921233549560564911382619022200729615739645807034760360971261472350551501532269091965414562548620605701284642795840801622927515429797808712942405357747005985900500627060868706412806465237878202340158564789651455),
    (529, 253, 493792817644682204556915002535069144643058274251283264884742450901922627837217893702697165653649120141026416794785176840595108569369425423836707069660187000662024207593989992614497612708572150975444206192476689652973141635442415269546306281015363467424530679955884844384602827634583121522251084032241682009049647338383740248345920963794740558377455275438441752498748440187499678048346378520711524264670206174892965778333809143906199099068684056567312765209497530151615848045171519056900906756456096642221569008048303078006505778475219041037154997606444323164165854644043658609219325086247691161314692389059061906128271600853119371895069524078590102214738787972663642554205652682701065569700102757711286377320271300657222906512587540031683268061454177812330919409054855175908973987117207845385653629642657965574096218607056894312657387194542317646067782225978444136752937930688210376195461754417439674938378085202312690073900332518939630042091885607616843114636607063783123743988688896152587955773436213744914333199184265414313346356338104139816863215932317476218955875304499124871681343230817766696803998469481842885648068239002930921747202621584426250351862084725593808167418019174127526307646296465453176252460872187770388884958963394701308821074776804695653223387758224987584360098043945520887453178871530904349146205787718446968857274865458067975764539718619264463040620238461063780410713875732760468211711342296925822024484704836235816101089028116570657231523211267180550390900369514292549152429027008203564641344597493651914196954201018447903669814487032912224143271349150660381239760018488144472034894237509202354698064858609798600975396871022497092288254855713004025075396321599180688975833807940867819105158824094957812256411255470866781177855),
    (961, 310, 11672316238217236638636576950151195609936543400210280151878772009856668007051298526863105143946601055680405650421539384568993537029092026925532132155184136428045836031531561212324294594919416930113804394818544368178359194191824608389663865143511572033046693056488543749384763005447273180321365153812572605146182271751023260364284280535961932157052705084124364301167926803785567430067162705124551913331106868275980247401456288182247197370185305830435004384765245067481517907084982945951549815375390878699520811194584297845377311517174372570739370164337238034379152579514353268803166499134503448641642917381286480844448666179684629994397728428595900092376446131083716597726951563687473601712184512491129659130973859645702332508372355999958859081758991124318004420248010750281952057595964382179446486280114638998063734106467550788483088010687912990465638075534831184770557734798992928578639762399247070926746774369126889407128749293071422036547321328604356243258416526787577966865988108561683727151395021214558440871845271050279592462022364182420736918014360435321316885921995790420607799762444976485831828233186713410367929660325818535080819219498985151956309082546857677893814992768675155915351988138732677772142272187553776819678915396075189516853248719993629002843377434873453070261716851598566943087920851045064482637103321545697763177124885301534235900685205902401332281735328778987803968480724018588634558845924282880659529945343433865906641948259205429761874462775783636400766466857615486502888476396357468081650230029267215480638563956545279782058603342270759525660805316055905199635056139092353245454127423532142669543114583566802825799304756220691202181308816676858793743367464193418406991154741721449693077793529455751720927336364979616834915320910494799148106563871287715782123249486826611433950845591604816822057655374244262116097146701119034700054578601227081638972922735927698705749177652566836758499944678441718355944440398669338445469978066988872068710972485791863913825080435137283694990955381867628752962209004573861487555646864302855289514978840341837233967433183289871258317784979697641745509595091214861544647914781162688950014048784461091450640740553344065064793766806975250107464051791552495849062291976530353532477567979555158484515347773465459800500243704473174455207621010414522720126243717940549676871103257126365931862285026270151276117062153411049679300748029482537246833774638413419151406085965289865625578960211351916624422920274451260622736480389127708401341079049764125585703534679890004703186094871476723811204677348903390249573037701235499043197403195531572967970967511882585124429324469663149054073810465122592415971352852373185066839789436328585819721472633769859172795497770617202667725973980112849801249657067681386730643150110067068524334351288810585729271312309208971418318560776820811705143859174914497602435884849616047837754372656074445733987553734451882753426191047087266248821947213582302712632178196084460271854033898608864283688575498730571848113488126261653729796628775356107876110944842925098633724249628186139099265906775681961966330096964221896244285417007698103423987695479557562605280695249228660064774531727710719866404681549823),
    (1369, 444, 176880360471370540624810164672617128460023907008490778088405213453497237289264066725973372602097378294136167027879066562510796783386570401541144612714735165818188225147083589250039196148413770377770138518700417289845492281228381867825829323910200294985050782391971421450192674744458274729497331101615149877330540997781334297100041712544623968341919857406338915685778362944731404749618977883591843707933098367310869557785415059994465043364513511955109444776786175979127343931439560897282895488931814518969828068671669881804449246277786513297707539157229836107300567025015707422708215929877221932590410867742828570500602602172192160863105054855253651568242841391924261111991846184740912727296167030742426373724372675585275193064721150100007839680011076312690908087026275845585611762569593088935381688495274560838659289660757269288070883072470462457809970601194349730013805784272782882809852627059550994083759960103099833410769635561677920064566586174850309952739951181776941003013819059769008849878610200556990187871015125197249467602825382859626433308782236889810463849654447120494386084197813602110648894043896708112686165464885231993112990042751033968083429896748392900996890139284377511443088891258622958051109719695372095099546357119711061900617030231247805777256210873024725581711640336621154374778407087356355765784425733877259898441374804753980820720946292990714956348251284805568842045531231907999418412317755283765528903706887869578947288203649729053061462615459650995426858283207776449085306806447454726344680399993431800056195330192502687709296889566556830836151521654474312062742038132953299634394215953983058576976752941564913030238853038130589335757310900815212910872449323659163331911641068725312948811938359936903398896872192390462900365191059496905178316267827092944126318234073045478586850690512995160038480255245027562914168626247894249878963897245798866180999720613695725485361242136772126737959681717662613431933035395155234374018537933232040287207495440592514960458307919699489295135297585798446695118471614202045319135115688945705855280019273394918716500083115791757489993165367296007537671786807414331744509835935127321591743462622429220005409795449138512643991458114764798402887268968304783807234925310724494900821951797697464640388162161041038147797496054067891135724126284900673534263655636013481723618656908855385173707055455698452568918772950049257786929949747836335738189704969798180106633189990772461303058182876053318965986981415789324235115220422955590108388521155287392963126081338045933413570912471387145640160865292902569957217183883397546591873349729675970344170867757563219587095773493175831000674650208804670322690550448255006272518011030584776191687597371546257032328030424771296473301396486454184579597626677592825058055617858238821598811374718145226858714955364409034708347589739632628045999055841534248220160903210122781641582525281115181876424401693078120238912626027936166619092117038052812689432403763426913362335367250512469151014793053325578028396770746565010141823426367380913220375513802789604983760507577699968124942130981084931893933400276896820716583460271362982891805521634938189577065729777245805500981783513156278701513237500575747688544105567901442761238726045554886262727627105869872107928490142694669266506823025104025567367889338925752056235445464256569939843893769520332412559690678864119277646164861089557260531769115813111511566953759989306757143611475048660028421706758748109919688820963278485805849284475579176328375952238606016319081895529257830207548451963942554987065308546161972742744890805102233805580597998797113063791603600364924001081773335974000513631534980143938564783481925705535487007150943412546379717676147749733131747449077326098738776051988778244610993559709752708040994200519434201912652852035931691175767503176887635452076713601112152653073241625735525396254657347463799745508733453135734424393470877160432692769106679538445656459403770237796189024222309209030188280594141288321679319166124674330807875867752673334531065225961111913308091512456879861418056017751391270385741855361898607376529296365407152965212498944431925866201963022082297793501969934776801059218149957654170571085773310829917132473537535975237408171552808245882336838376176350025593621433562652821638976596961882611134468395295608044866771886663137420426952616865093504616084156307597195524131831141232150384676837663289094847506154217746038556683095662131483656405652220357850615299987193143478137049977495257882630280533623774096718436444973949306958367305567867945156151487760383)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables29_valid :
    tables29.all (fun (m,T,table) => validRankTable 29 m T table) = true := by
  decide +kernel

private def tables31 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 1, 8585742335),
    (4, 2, 17175676927),
    (5, 1, 36028797014771711),
    (7, 6, 221541143246951942143),
    (8, 2, 302231454903657289484287),
    (9, 3, 633516268451439717552916269055),
    (11, 5, 2657159185005798193487057105146873855),
    (13, 4, 16333553611572458886093436917550617200639),
    (16, 2, 93536104789177786765035829293842113257979678558207),
    (17, 16, 766528401627903798712361600010111289550254898654742527),
    (19, 6, 1606938044258990264397041986313928479545508903303620558063615),
    (23, 11, 14474011154663702880675660973881839570699496531767920060567013171477759395839),
    (25, 5, 60708402875003899572986623483594057373641925128879216745289018586223941773512673279),
    (27, 9, 254505530483111188975167392034712752460745009559054132753004193210201413996113155636332543),
    (29, 28, 7304558744895370119060069373337333480878059838862591244739957329831010079283153527852096292863),
    (32, 2, 8958978968711216842229769122273777112486581988938598139599956403855167484720643781523509973086424270847),
    (37, 4, 484171852141286195524999853175735125383007750081493334882373945165474618372756580156721634521437194022949830679274194943),
    (47, 46, 4821399733574181355257944748271065789713920352237270144589416179525615477982865288677032683152126315353201178484500306408846247413538037200156260099426303),
    (49, 6, 3514776401986872174070733209129673327241950873673372360440456878379242020913204319546221014251063245081382138540868640688532048988886997836504155968702882252799),
    (64, 2, 84162174424773976115855838126082058648805436845170781751972494449099714468753293153818664580441415219631718336663366491833481314949128775736058962557055409413386767982653969734729750907560664925638224611450554367),
    (81, 27, 16501237429598732212732252777567664536105316187028942508821377943680402124546258827422900975502402010763751718247708445004072296543953345522247359733615880004178924523570222624752688215952610745173128512848419888823181817977479459187991841711211517768930728865991493631),
    (121, 55, 46850462250995378736669116584763078807595756183693126756069091832975987724010133061619174986815577442890869952970321068370015577183094348784474283940521124381617679749499758509767680859013259954999092533297412171195411357745018701898858976810370959607349139190981768904975827448331309106015529935007672817622103538016579197704659125496608819601853079527331783266566443413942916768169962864415466326015),
    (125, 25, 824601343261490500126123054785928463758067192478970314028655040833414494267345506362707689921050412445636995274652376808307077817981829577355077775709409263415181175636050307913109673037704660432313656010111430610538508719280603226864755478405114949950527844819706192909447809539582201047538689710153882506154507639965641077196685515048437224808210608746543874836252539541901230115314699830134501108975247076362239),
    (169, 52, 542994900792230757382446139959513766088158059563679533412693034582654465860465817702202238848453231986270786410735228057172238024809220391070474635311904477330796966343249921826155586365689595132401144668970350063936039094519478827930304577673494441729842040805741945340159223582080294602505763002494062000999560742763315042807937230383928967670608726242665912257625182817758333578973856475386993055479051210122898614955581749066124402026869905628483903333616458750564048326516381112155596029203035933979752991636890499072968504699741328584471500850102011903),
    (289, 272, 62600056181202717215619251978108096770592170340598329077958253100014500718198176729181810660551955936586110029511870333319019171601066504313817388652621013599675739970721836514758819374785882588980491066925100853211447110706399029028138274774495317380452767900585277400230462590156829800055809192408370371838289906515459037863173914252178438361723103822037228027283747579340928274622033597098374217797987937039837009727787864459148609068533940070680230685829798568436490542299071983316406901897588105440578619261529704905099800463237733019639430828939580841323768666688544448475087551316522807763418839647087188400258274209245746073965274036751260930456156435068210243078800680743710187101332143331512679280143628990380211922493187825866186972431500341972254679624755066478798199096378079452657346023697551393689185496306440745743160444093703776452526907901016884336829818769869045549172880247892988485868733547610895180368816366860890092972935099568883711),
    (361, 114, 695361790521880718835489557140928030690030184111523330001747967938211338794293602985777763742575803936325917774543068853777294205674688802357283618123538318671169601150513768009664797038632044092236265560900502041364299655505833031237355152637014599680284510071916266056796681290566813394410342249577470040111318969815014541466550207632827613171401659946339656849816523645119261701187416928588768213281206815779718373474834834322402749492189006239811244168316125305277208252357927878016771596682060652371806682136980449420932583780765252271926679149698781839300362823818864989663317472046619263715197917204640260385952677760419933492955709853052191156758542381063840580141802472512363960092746482107197413249042779143405066156184465294695940232887057167923814275888703024975808158430856383773962646177390460450889874440124347665543673834588957180778765313499729441022268124711681066452071227873227849879901259331491263340377737586688158063131143209825165745913097166948987309922613625201297460771220384043639686073332440091192600443801969498410855575636134335331503885291703043953187428138063246523957719411839643036414786539798775248648544316303974698550180881075248940795612249046198962358271),
    (529, 253, 493792817644682273084888648395929641184870093733728540304983654966380099613344147550672288425802317588091731963617064141056341741404201552137500495034049874581423207732570097623185277476116427697671318465605780037202145607489131903389806241161655864688247512030218498484046943785978277637462084151266519884525025353259052224380152049315456228116058195099372308060604304496645906796252578198382836271696488405986119666286965241324095981120627170736968596577254286685914451943119265355359026928765886540876281271567784522000335042894756356759356171918940026719827549296153217262872569753536324949128857266860526089387964811951838348767023488741852193412896469384191581198561831288882273700120257475314079703473448902592942745421486877172191722571817584782925900687720212498017461669785953461830789529402932288405827422276832383808545658942977911738091300946622961780540036169724777831659792319554284677742706013713802539645846430157804586969992277610172612050339023745485110322974399113420652089454029386309293114939325677812262708095848923333017393293934037565946011172924879982161586268874336500433084723775178186067022382246461913691166865330745370142667976410651307201481672148159336517653497391727691677311505485919518788937716194408694193643010197199996725030933939997156007208093017598307887126968036535023548177018299358107896655898840746162314398010577665852830508907190545528814847154417655876340032989537707896889241339203958765593192642600516573147705377257202294744957526541686294319480470978225641261075162744353334504786174473501676730776349015832259033284251127979475029342825373914946642227652388313581061004036601691774933647677903507302475683763658810010527904439519799795125100056873116190390369203113084490383591701296470154547300351),
    (841, 812, 1336238598224464201736798607603790832921564820522914777208192983588183092692473985227667068044475024979598493320340515578781879191042511952612804896397602123472359074793179791481855925364244633427927299498303196491834959281696174346795337787971304778580265204479182045840488526553153837221701406501782115822908293988996574978770326323767858582564051427457686708429843517553093865510275255275358121271733674738108372302113739909585111294235837878425386923177824300287796098328944586003062889763505672063835785684574253547311085795437475885644919686658069856362127012658184881391816251109017052874715112554855655773458036138867736941186328090528386133666958396666171687176705263280783415674137392710559803953781989104313563647504554765230081195161825022641537241564189418089875253828406245745397583659856966128060988486595470011293030897766439332948661783558989391769851158808328499424816216140816604103161091149504795988191504578968447530031228088376358055853093255962283968457352026387034303647310766901826502670007432183790492348543249365789496730548646790244194585502724333270390135984212743746476822754453231837717929511574655642891886831361884205610131347726641255812509691192082681315238721257566959061906623126288488931306574834509298725766399529849198462616281948978453993406410969102558657376874028705297410216204887186322504771228167789828604097383792937639051838644355595580804720228956327237349773805222077530687031868841913468691181108158843441249907731796763977062500097252913478568146714550631336501903949592836726311485898655755428065969113314839914100957653709513385658029100724393203512401748728845891226631387897714589762195536655461853839283595142990305565389869621110968244531710769694585245119056060748612654112399393713594052759012280761458350496709091872683356215092397767907275378650240458409974692983178453122623071187066547941778335569441770300942849867903712916623205247571211086746129300707735688647935892515392935075580365881167850882851293076981240931664380822885603305517190873198638158150341880222207419747673065653605047751321231271266671181230238732567463329184830823726449162811340463341846879102735881474974726043712114960839644589381222059307746441165044450495442193353703637665459810996160980351370931491731853641663982265628185197651929574869666752080824154792058242285439103673946037517605169613158909879584027326107743301700702117500285800947693758834570987711500133654569843312630866155102722534610043043508621004953786849352724977424017476113289083608964275454909060522261242692371435280438484150585992888035535056557883313540668902893585585349035648815456010292241207744214350536609367080624138857477018539197516397740161160478463015303783940438126679398953790285017436527502746360753732409688241173286692184158408103650516411654632653195263),
    (1369, 148, 59488910472434008527270867429657799117787519138018004042369286105163712368912946007411738618281193506714286968744676810096718673707157778018714983914474971895781710016232751554691806566811569736292459392159798500918493829466341499872832024280193692398344684120032939862429459998720203316084159794738738972598051295342904067215299754158798719374599070443444827140880429709355402941592907873502151463243675601978641651884828927985679379425727824575924679262175777501385528429227831289942472447475457222935329335088575667219396881384011762130599575802585896007005150589915679038760186509543356495931806606419212749856317023771245968001883422350663288988656804076977276032573261887803334363665288078676059764928913383005677380406793912243157603075035247370223991378452319854499246444476387642471887520708411485576180957498553201912234719189392123055473099721564894569359055951413185004110956428206375666173423002868318172151371168272094119728839508343572147855126371961404459905372531697981664977753709012069034538953449574970707808647623702664417544836070533016195377748244302127367437814953964631758788576921499437817362351253423491754481953536281896622165491675280816273830678690341156563621488175315237844832664252959206324492561113189196532326317979862460347833231096286971605708018782862458435900145771900752297391131554566226950949621997304608665514174528067259861264891176669217659585443584500217445958891952233861026452894645010525122747790979949467350097561888852914359112473074291280955465400661203001385118289025191590321170190300277258036783842938883883900289941175911118429698964644162560376593872750373301414823540878327162822942098492932842090021854898292265282306239683173705607719420937769498392148722778777393096152536933754349426896418997164264909707867529082227132701275830996555010841982611947307365614353951916196197601690774024706004963726849561427970107125957252691674611123032027804316324672805820598360447420437884060865559623727081693316286193256343347030545874391520856747600728106471713173893211474286364362925025983068049237662738864638596413132849700723997273528833679712348283324081165999079453355273136567906132082607415334345526913842459028720350812164732772786760804570300682280012092329377854500527289227148941220267129491683310952091278527375117099175798036269643989688650284520775812099106831879039356426287843724570828956204282148380184513238589434975725985955585797829064950712088515239189595641041911372716820365001899424422749059928880152193921031638684503118523746806605441925709183537574028681701312364244457709644319863319055202720575536403205949636302869943938883438416347705354513821865796996468866050720737853745821116707630229752725894151035005130542333214362353107751516833237072349772436248262981453084952847736416442224854456029876681194896667869284110015845742097794065388963648009480877145686685085100143669887947158960611635659619044579735963772875167342352693075945903079631169935741451772902247871837469363378627632271440301186897611214695010401604766618001225121680925966401025766463333466286397954894836100480659483968675524297868509741801025145494753669475383948866911364491482113851838034348128030897020730844683524310860068648900706212509803901742446773206178567736657732279071517123612266252110547009774701284666568112108004368263242133291100228295386065279288729143957263994207423050986801252104314256507683743816120309795719080277968981533716553954748932320189460352459910367693605739531161804869189866381383259948468958786239113156728585174185930476945825860874736811771902483136183117099507944576684996129391508271444834436579707881234517456284805966386630840079581619957528462294592741655312050662452744184623007673989091894913961664348613299114613893849611360115747908915837337247387590698403668261258725489351960900376756116532051917653308308627421493999380731120443164479725695162660465069570352317816698775056433093593956117894048318884362832927867003432286634346737638772562260966059127394082009457787522098488619040867508760155767984469730322824410857975170788012893752863372540785436595717382707666441368973927363503876130120377595209698960067993255265201989029231269238069303338284349899540900716980630273841064022805164593589262890838947033393976727146872390959867473443351309400466365935773393465244221638698722191899437046046948432505094897489736273702935983658597379750336549527748996525823962364356911323850746582891822942335065949304003637587204714706603146010878886038842890393205020369897083530802482003157966533551388927616041966377108202757369628671)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables31_valid :
    tables31.all (fun (m,T,table) => validRankTable 31 m T table) = true := by
  decide +kernel

private def tables37 : List (ℕ × ℕ × ℕ) :=
  [
    (2, 1, 2047),
    (3, 1, 8585742335),
    (4, 1, 17592181852159),
    (5, 4, 35210146088959),
    (7, 3, 151115691475799600269311),
    (8, 2, 309484936106426367920310271),
    (9, 1, 633825300114114700748347410431),
    (11, 5, 2657160452656398421644383424216041471),
    (13, 12, 32669778666217197183690553085412740433919),
    (16, 4, 95780948512756460747803665808656811051596656192522239),
    (17, 16, 766528584315651999940159729319524585144604207842592767),
    (19, 2, 803469022129495137770981046170581301261101496891396413458431),
    (23, 22, 77772357359516088125730802814954849044751071204108436080947377228973344767),
    (25, 20, 296702846566571629939882592497280195015251549610806616216961882214118958768850943),
    (27, 3, 254629497041810760783554028522762409198255445752252863782766368181310720141657941919926271),
    (29, 28, 7302013196395592362335417675371938010808307179423522513592831295730906831124327350124448581631),
    (31, 6, 8749002898878040158035724791259791309337611920666370929559405680853895216194860459666306707096602623),
    (32, 8, 9173992280981535335149030689602356512782531896659781456519256627993761882665964004972227740177298813356031),
    (47, 23, 429049853758138932879281315718622123055982396358542648388298177139949856944678432414741944019618696166688420146927944921798367792930564273845848117568604159),
    (49, 21, 1799565089395814297705352169347335608827972747968612122740833088364293780141354155959618272246644325438147923982667545975734269793832345356823485521955627164764159),
    (64, 16, 84162154476521135118022951044101125121854020869905739586434811038061010007108835543791042464831844784816126236654792595238521134389522822371344977076525298725158587793861059929679128890909320719933126232602839039),
    (81, 9, 16509204097989538948510509189925022039298054992253501194777888519024173161946670483941079806495813538457615251234848571600467243988456421204539648338380854914198062709924115182828450749476540069776204345060927666502030320034138690527337696770937642340755578073930270719),
    (121, 55, 46850708110501551602755900961985757963823208952497576720245541710604383615734378377285082105185465692863016114706053782989293421763746236174848358631522860770203236248223983100214123009165060229438824015220592817118814517846844481125898946822090580379690209434543012002319175010614369472138361385578614604319891030597026426553474376207977151770282950748997766739879257221654468625099655325515094427647),
    (125, 100, 20135607311663892182855967460856624409049426177773491719154989191580455012886844789184761938832380585955168291703961295951085045590314472671072965333999268301501210638635629559173707342440045821624276422170635945183158991228224734035962653059844169465765507862378497774382072717932178111762910212637498009304234756714023379678345157116935056008064392175229797411571719840390086852166155130367894674848899447916543),
    (169, 156, 1569722398144374849919632064713891961302199879787601088218994472264860990997191136206083159105086348958076515726833230519307609106104493101541496968085650219931420434741181822262044872322502078527858093561402308263194796611005451971941495259411809925629992104531471140871079402632009049229500883295749097177685845573707665968550008645043715892303908427974408134481668556427105362848838269622112208928804702664116480571711169881355974411759111893416917422734090644211871869903879961096402521526254542143781128640573066487393210810205377710189711980180237453311),
    (289, 272, 62614437427464906994662895401522800232824606820181039420182457794068330283425450382054324038706064441689176608207894932167824271187187111539917889414290056860299960861967112440260485644436234749023078712213309128306501528368889369915278419628156738527110099121399465239993707565698486698718630298825465425641359266404806930056607906120763535852836133810937780842718655915023356888838769254452166191137171302755850356106034030487196907492634962537772358260699886852080064567981371346026925753929150640507911186404383809071423155859154761880219548171699836281257684097793121644930359842630033185466450526788617902094304887944274471062161011583196747483243386536372602859983806525538368814836696684321494439154919535021425410313486495237742120036585007480266687477988712622167696956875516887772577218078089566553469613040669429910008749997007980116097622347758355049261409531210817796675514533528985800255484646806609087689129908991366894456669261497840437247),
    (361, 38, 239779927766165765224994137358697364685944041610723210107310420029708932931891483710493637557315635703573311871158171034005213083906438682363548345445878132907371489712482814908787763245654454506525957163610080090511819223329087252812728902617607995627000932471216040576593983592405260703539600592479590417165105461533243901442637478536990258828446299684052629214128952160207765482876703698676482458683330817553140149882810687355509271856965776286008415774072184961144534127218589817328443056198388622658185574159332485691698182999360348042783383124726857050713783818214226498720716498854391249727651192317345160142211294892339874250857073479526344837925217966647819206097547806171144756277652290275700816114951685051729782431655823195612540464202610078914265588920975101410518146518268237019578167412683273373895007028825097985080786632160739530977069433122135877282167480012147022721462856941109640865946376858950637803751133140754954213098470104340824979461187261813830897587010280271259178058432702659106902754027861649802834427490722366541067959203620896566670588963496252292774031067263680593824500283007254535099419777677129231166376741365817716447802875093648253841240814435338593241087),
    (529, 506, 61040684132529990830137324141451582747524131152162826667497484573950478960664992007355088651599055062279463339028835363555537010886768996738168778439160980699586078215518692500705767465386864669407624109983049231678314742598147025846826066334804346528663229027769414108593581243415208188131809353256139850481170851143967819179730508122486283551451113871952479093181735895333687483423040988542531599695292368419323004785905145189653818878053017488589310588778096260859258151505983351574096880272134443661285293983348664341916720582587418651376759066090483795282529726172186649324145276247706249528235825800632163632755263506277732098424903862461629216407498836337623918310499719826140033128170258496405541793718201498886223304629383187654980870523217280988429195190913688488921476283627482785118536755006090337931819563234677809042418734942093578170025281096249350776344681654079722851442166403119758982169669059275696938179332001928068673925702244105506941564774553355624222651753976000540891670641000999098951002145146157861041315823230730211121121807849612108523967686074996335704886346099706696449497822074347131750161655715975194497358628057026673626033677439419659429508738956538757343160621787432282349251655127712660531056732714782835583126659360878033615713351597173084544310217042143313216033460328173302207180477455041761215086599739033897092360419292859026317370189866777263725087478868309536104903998005018687128557183899322221993772800117640991696622911128777296918680874442773250885650885075160433225829434307371640115266599407222542495692024605791148972994393708522614810066734199380452943625442730683444249418664346285608491861788773366613232799802637589305301473213865303962493612638385317218163434002181048367033471596007495737280511),
    (841, 812, 1336357426174265268410199418859873547585213273493459335508320467957181484647642593762346874297897277160417100856557123640314416324164001239721420252931748174364530362054822156544425758027419686354356402526743923115318087658912440412416070336241058355487557194184580365905470545213568382077623511400462149326792466298446253049928500880484112165814828423547399447365586180341952328641723398791645520179533157273625485738462966522293552757703966975199068621373249343818547182082798178982376666425188277137425660088704273542045980306802431652521479439020733765447783825322696473347383650334458893751764914016251140118345240600637098212377970864679154305810790690781022354387107162873458698436663202983186160456531072152341320057999092753740306201882505677927957313474085383408034145193154179445231782458974341273022249342673899535740123877445507643443854672648600964001634172314679533402043078661841598020088195052179189213521770364860049857212575660083256360875092743645341778147405336961196044670761804495001243746499611066389202879068636129435849256287377635985787590247933929206535559072861361284851509669202055235022074295533256727306901893843707790607319366702293573023533144862543873025954679904432749313337204024414888161067211052209618949659478577534951504246126920634288150889241124011556493410149020270749578354680971463927968489080258128182661405210165195200190779106862079013453979596834789826041924708827755076874967407054841312522880556754816457495033393051346956712531076404440456571132828200998534500482259684655409016485560484526668804353628608564556144784588487823222807568200632376708173980394687658583486710530661252480110814152894073228495704233093041895443039824881952860193685722581701632553866133383555930845065974211762880937017533399939831474538015613869859349670235057035276530017238102153103167654886356016077845965273621530285060472338055381087919709237380971154409472303463660277083293213865834394525002275292267358969076066276269968283590728300755875476949427674820592600691124888687068518267248227990174261561795109467005554140443750357738206757039436309313711383131189440658903621947931490669408279934303325736614980212766482736057265483591490368042419236188235070959730220590438958193436318270317142233444655675956897743926291088622436998821840571492874989454162315417849015524330302980783412242276648529863203548093830975929475741940818116898166434837182163737419668046290698474604314712612194276730798432720272558511582785708157656939775230844948350878212287785694567360526184002310897252390652334596265259936695618486236199461768675231451361812577883934924598510694994306962964997087875101120841345891978963698886802566184205339136833844804751681459301101363300070986254728859725294078682638163766970356173313540092609147169844752461553500831872976895),
    (961, 186, 7077535643951496826189941034343411198587107192004566124405003853364691828241727923419423713740127211770271904869226621117019052777150992391952564940033305269014980402689881306545193985391842459491825685411317506090413688308372740577175175235391517832361420269658300760573175364637115802548354708084574859068204594689255820936690022560268883327163900400135066686900734567150809559926973820149321441685245472702115685105367258098574339488498973968257255731955398367888525128427564664807855390389364679393752412541114223598330319404448454234124697528104553864352161508425834221486215593140323524922318141099407251289204414971239593040743793550704018673263419318715033437924598876654621635327421528306753979675832377710389933177187172124613103491642240836624557151463672338119740705185768917154389656911673661023366910155724439347022061226302935369617720898897218373222779424421433838610045632686762176933975942867907294600697729156528307500943411829062034597800702831717890649002016714319324413670499516606229278883168016067663595460175380928465270481108093960839165762197063665056191120054381852483541265430903175922842772299435698889199676496999169936576974456715910565960321815740946751472424983498553456417136953772814380394317347492667774738519888063581541036163540046703475954324638656498901764259328997240975661426722031524391217166101170781380223354314420752634922109335191477175753938536650602542869431479725581871854955821640070556691819409696823353548664881249175715091390968633567424942602289416994172034061990124667201487449113009001914512315235948424926153159645879804470927409368952295186341889126663324371208961451649033826100330208887010057419701496037256468719719929124951917832042474226412446233267037230789716140270767499678092932839470048457851820550023457755648630227319715751816341606436238945944944390684241514590737468591270133719377600309313954564006049890672876870125610142950174958840568078157766317911003739933981967089071060776778572240653744396163877450945257464617265788527442387023508893538170808330287804164357806458461005076624047111160947806886085648723691750452917249599089633988162044373002222038249939542735217635974956981231626001980564109971496940893850494217446832628393632442382155734629760832622964239336387232457719036447928594019757469409293365434353388022416893236436001891635346886158896331344186506710377251226623224905772341257361689140670925380749933619981468906149614001932663330175852296954008436266012197859024581787071493310724123837739961396786956663326002062153716614069175228181858509222084593697687552226187596074279340646275476027408042542853595741088041520896321311349175902985534413620337171972359549507113686282866397214804786971329183632563006236553663148032249975357558658631171192869041571948951002394343217687234214451983975565807963348747992437328872995155521842837938192971827376248776111992174155926889811672317182322414809750277781016096347066831945453722172693904043258083993578078847572551714219209964806694115715366661180902776600154027432347921299643586897016254624135649951517174501301863356192111151730244887697105042346662458133326102698865885607769804289883547569837185920514386175366919484412466793809919)
  ]

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem tables37_valid :
    tables37.all (fun (m,T,table) => validRankTable 37 m T table) = true := by
  decide +kernel

private def tablesFor : ℕ → List (ℕ × ℕ × ℕ)
  | 2 => tables2
  | 3 => tables3
  | 5 => tables5
  | 7 => tables7
  | 11 => tables11
  | 13 => tables13
  | 17 => tables17
  | 19 => tables19
  | 23 => tables23
  | 29 => tables29
  | 31 => tables31
  | 37 => tables37
  | _ => []

set_option maxRecDepth 1000000 in
private theorem tablesFor_valid {p : ℕ} (hp : p ≤ 39) :
    (tablesFor p).all (fun (m,T,table) => validRankTable p m T table) = true := by
  interval_cases p
  · rfl
  · rfl
  · exact tables2_valid
  · exact tables3_valid
  · rfl
  · exact tables5_valid
  · rfl
  · exact tables7_valid
  · rfl
  · rfl
  · rfl
  · exact tables11_valid
  · rfl
  · exact tables13_valid
  · rfl
  · rfl
  · rfl
  · exact tables17_valid
  · rfl
  · exact tables19_valid
  · rfl
  · rfl
  · rfl
  · exact tables23_valid
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact tables29_valid
  · rfl
  · exact tables31_valid
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact tables37_valid
  · rfl
  · rfl


private def cachedTable (p m : ℕ) : Option (ℕ × ℕ × ℕ) :=
    (tablesFor p).find? fun t => t.1 == m

private theorem cachedTable_sound {p m m' T table a : ℕ} (hp : p ≤ 39)
    (h : cachedTable p m = some (m',T,table)) :
    m'=m ∧ 0 < T ∧ readRank table (p^a%m) = a%T := by
  have hmem := List.mem_of_find?_eq_some h
  have hkey : m'=m := by
    have hb := List.find?_some h
    simpa only [beq_iff_eq] using hb
  have hv := (List.all_eq_true.mp (tablesFor_valid hp)) _ hmem
  subst m'
  refine ⟨rfl,?_,validRankTable_read hv⟩
  unfold validRankTable at hv
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq] at hv
  exact hv.1.1.2

/-- Divisors described by the exponents supported on primes not yet selected. -/
private def divisorChoices : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p,e) :: rest => (List.range (e+1)).flatMap fun k =>
      (divisorChoices rest).map fun d => p^k*d

private structure PreparedTest where
  factor : ℕ
  modulus : ℕ
  deltaInverse : ℕ
  period : ℕ
  table : ℕ

private def prepareTest (N p q : ℕ) (d : ℤ) : Option PreparedTest :=
  let g := q^d.natAbs.factorization q
  let m := q^(Nat.log q (N-1)+1)/g
  match cachedTable p m with
  | none => none
  | some (_,T,table) =>
    let target := ((d/(g:ℤ)) % (m:ℤ)).toNat
    some ⟨g,m,(target.gcdA m % (m:ℤ)).toNat,T,table⟩

private def calculateRank (c : ℕ) (test : PreparedTest) : ℕ × ℕ :=
  let u := (c/test.factor)%test.modulus
  let r := (test.deltaInverse*u)%test.modulus
  let t := test.period
  let inverseRank := readRank test.table r
  (t, if inverseRank < t then (t-inverseRank)%t else t)

private def compatibleWith (constraint : ℕ × ℕ) (previous : List (ℕ × ℕ)) : Bool :=
  previous.all fun prior =>
    let common := constraint.1.gcd prior.1
    constraint.2 % common == prior.2 % common

private def checkedRanks (c : ℕ) (known : List (ℕ × ℕ)) : List PreparedTest → Option (List (ℕ × ℕ))
  | [] => some known
  | test :: rest =>
    let rank := calculateRank c test
    if rank.2 < rank.1 && compatibleWith rank known then checkedRanks c (rank::known) rest else none

private def setAnchor (mask n : ℕ) : ℕ := mask ||| (1 <<< n)

private def candidateMask (N : ℕ) (state : List (ℕ × ℤ)) (pivot : ℕ × ℤ)
    (unknown : List ℕ) (allowed : ℕ) : ℕ :=
  let p := pivot.1
  let others := state.filter (fun a => a.1 != p)
  let known := (others.map fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod
  let tests := others.filterMap fun (q,y) => prepareTest N p q (pivot.2-y)
  let T := match cachedTable p 47 with
    | some (_,t,_) => t
    | none => period p 47
  let orbit := (List.range T).map (fun e => (e, p^e % 47))
  unknown.foldl (fun found u =>
    if found = allowed then found else
      let c := known*u
      match checkedRanks c [] tests with
      | none => found
      | some ranks =>
        orbit.foldl (fun acc (e,pe) =>
          let residue := (((pe*(c%47) : ℕ) : ℤ)-pivot.2) % 47 |>.toNat
          if allowed.testBit residue && !acc.testBit residue &&
              ranks.all (fun (t,r) => e % T.gcd t == r % T.gcd t) then
            setAnchor acc residue else acc) found) 0

private def lowest (pivot : ℤ) (state : List (ℕ × ℤ)) : ℤ :=
  state.foldl (fun low w => min low w.2) pivot

private def highest (pivot : ℤ) (state : List (ℕ × ℤ)) : ℤ :=
  state.foldl (fun high w => max high w.2) pivot

private def remainingGap (N : ℕ) (state : List (ℕ × ℤ)) (pivot : ℤ) : ℕ :=
  N-1 - min (pivot-lowest pivot state).toNat (highest pivot state-pivot).toNat

private def remainingChoices (N : ℕ) (state : List (ℕ × ℤ)) (pivot : ℤ) (unselected : List ℕ) : List ℕ :=
  let cap := remainingGap N state pivot
  divisorChoices (unselected.map fun q => (q,Nat.log q cap))

private def stateMask (N : ℕ) (state : List (ℕ × ℤ)) (unselected : List ℕ) (allowed : ℕ) : ℕ :=
  state.foldl (fun mask pivot =>
    if mask = 0 then 0 else candidateMask N state pivot (remainingChoices N state pivot.2 unselected) mask) allowed

private def nextMaskStates (N p : ℕ) (unselected : List ℕ)
    (states : List (List (ℕ × ℤ) × ℕ)) : List (List (ℕ × ℤ) × ℕ) :=
  let offsets := (List.range (2*N-1)).map fun (j : ℕ) => (j : ℤ)-((N-1 : ℕ) : ℤ)
  states.flatMap fun (state,allowed) =>
    offsets.filterMap fun x =>
      if state.all (fun (_,y) => x != y && (x-y).natAbs < N) then
        let extended := (p,x) :: state
        let possible := stateMask N extended unselected allowed
        if possible = 0 then none else some (extended,possible)
      else none

private def siftMask (N : ℕ) : List ℕ → List (List (ℕ × ℤ) × ℕ) → List (List (ℕ × ℤ) × ℕ)
  | [], states => states
  | p :: rem, states =>
    let next := nextMaskStates N p rem states
    if next.isEmpty then [] else siftMask N rem next

private theorem factorization_over {x : ℕ} (hx : x ≠ 0) {P : Finset ℕ}
    (hs : x.primeFactors ⊆ P) : x = ∏ q ∈ P, q^x.factorization q := by
  have h : x.factorization.support ⊆ P := hs
  calc
    x = x.factorization.prod (· ^ ·) := (Nat.prod_factorization_pow_eq_self hx).symm
    _ = ∏ q ∈ P, q^x.factorization q := by
      apply Finset.prod_subset h
      intro q _ hn
      simp [Finsupp.notMem_support_iff.mp hn]

private theorem inverse_target {p u m a T : ℕ} {d : ℤ}
    (hm : 1 < m) (hT0 : 0 < T) (hT : p^T % m = 1) (hu : u.Coprime m)
    (hp : p.Coprime m) (h : Int.ModEq (m:ℤ) ((p:ℤ)^a*u) d) :
    let target := (d % (m:ℤ)).toNat
    let inverse := (target.gcdA m % (m:ℤ)).toNat
    (inverse*u)%m = p^((T-a%T)%T)%m := by
  let target := (d % (m:ℤ)).toNat
  let inverse := (target.gcdA m % (m:ℤ)).toNat
  let k := (T-a%T)%T
  have hmZ : (m:ℤ) ≠ 0 := by exact_mod_cast (show m≠0 by omega)
  have htZ : (target:ℤ) = d % (m:ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ)
  have ht : p^a*u ≡ target [MOD m] := Int.natCast_modEq_iff.mp (by
    rw [Nat.cast_mul,Nat.cast_pow,htZ]
    exact h.trans (Int.mod_modEq _ _).symm)
  have hc : target.Coprime m := by
    change target.gcd m = 1
    exact ht.gcd_eq.symm.trans ((hp.pow_left a).mul_left hu).gcd_eq_one
  have hiZ : (inverse:ℤ) = target.gcdA m % (m:ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmZ)
  have hunit : target * inverse ≡ 1 [MOD m] := Int.natCast_modEq_iff.mp (by
    rw [Nat.cast_mul, Nat.cast_one,hiZ]
    have hb := Int.gcd_a_modEq target m
    rw [hc.gcd_eq_one, Nat.cast_one] at hb
    exact ((Int.mod_modEq _ _).mul_left _).trans hb)
  have hx : p^a*(inverse*u) ≡ 1 [MOD m] := by
    simpa only [mul_assoc, mul_comm inverse u] using (ht.mul_right inverse).trans hunit
  have hper : p^T ≡ 1 [MOD m] := by
    change p^T%m = 1%m
    rwa [Nat.mod_eq_of_lt hm]
  have hy : p^a*p^k ≡ 1 [MOD m] := by
    rw [← pow_add]
    have he : (a+k)%T = 0 := by
      change (a+(T-a%T)%T)%T = 0
      rw [Nat.add_mod, Nat.mod_mod]
      rcases eq_or_ne (a%T) 0 with hz | hz
      · simp [hz]
      · rw [Nat.mod_eq_of_lt (by have := Nat.mod_lt a hT0; omega : T-a%T < T)]
        have ht := Nat.mod_lt a hT0
        rw [show a%T+(T-a%T)=T by omega,Nat.mod_self]
    simpa [he] using reduce_pow_period hper (a+k)
  exact Nat.ModEq.cancel_left_of_coprime (hp.pow_left a).symm (hx.trans hy.symm)

private theorem prepareTest_correct {N p q c a : ℕ} {d : ℤ} {t : PreparedTest}
    (hpb : p ≤ 39) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hc : 0 < c) (hd : 0 < d.natAbs ∧ d.natAbs < N)
    (hv : c.factorization q = d.natAbs.factorization q)
    (hcong : Int.ModEq ((q ^ (Nat.log q (N-1)+1) : ℕ) : ℤ) ((p : ℤ)^a*c) d)
    (ht : prepareTest N p q d = some t) :
    (calculateRank c t).2 < (calculateRank c t).1 ∧ a ≡ (calculateRank c t).2 [MOD (calculateRank c t).1] := by
  let k := Nat.log q (N-1)+1
  let v := d.natAbs.factorization q
  let g := q^v
  let M := q^k
  let m := M/g
  let u := (c/g)%m
  have hk : v < k := by
    have hb := (Nat.ordProj_le q hd.1.ne').trans (show d.natAbs ≤ N-1 by omega)
    exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le hq.one_lt hb)
  have hg : 0 < g := Nat.pow_pos hq.pos
  have hgM : g ∣ M := pow_dvd_pow _ hk.le
  have hgcEq : g = q^c.factorization q := by
    dsimp [g,v]
    rw [hv]
  have hgC : g ∣ c := hgcEq.symm ▸ Nat.ordProj_dvd c q
  have hgD : (g : ℤ) ∣ d := by
    apply Int.dvd_natAbs.mp
    exact_mod_cast (Nat.ordProj_dvd d.natAbs q)
  have hmPow : m = q^(k-v) := Nat.pow_div hk.le hq.pos
  have hm : 1 < m := by
    rw [hmPow]
    exact one_lt_pow₀ hq.one_lt (by omega)
  have hu : (c/g).Coprime m := by
    rw [hmPow,hgcEq]
    change (ordCompl[q] c).Coprime (q^(k-v))
    exact (Nat.coprime_ordCompl hq hc.ne').symm.pow_right _
  have hu' : u.Coprime m := by
    change Nat.gcd ((c/g)%m) m = 1
    rw [← Nat.gcd_rec, Nat.gcd_comm]
    exact hu
  have hpq' : p.Coprime m := by
    rw [hmPow]
    exact ((Nat.coprime_primes hp hq).mpr hpq).pow_right _
  have hdiv : Int.ModEq (m : ℤ) ((c/g : ℕ) : ℤ) (u : ℤ) :=
    Int.natCast_modEq_iff.mpr (Nat.mod_modEq _ _).symm
  have hc' : (g*(c/g) : ℕ) = c := Nat.mul_div_cancel' hgC
  have he : Int.ModEq ((g : ℤ)*(m : ℤ)) ((g : ℤ)*((p:ℤ)^a*(u:ℤ))) ((g:ℤ)*(d/g)) := by
    have hm' : (g*m : ℕ) = M := Nat.mul_div_cancel' hgM
    have hh := (hdiv.mul_left ((p:ℤ)^a)).mul_left' (c := (g:ℤ))
    have hcZ : (g:ℤ) * (↑(c/g : ℕ):ℤ) = c := by exact_mod_cast hc'
    rw [show (g:ℤ)*((p:ℤ)^a*(↑(c/g : ℕ):ℤ)) = (p:ℤ)^a*((g:ℤ)*(↑(c/g : ℕ):ℤ)) by ac_rfl,
      hcZ, ← Nat.cast_mul, hm'] at hh
    rw [← Nat.cast_mul, hm', Int.mul_ediv_cancel' hgD]
    exact hh.symm.trans hcong
  have hgZ : (g:ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have hnew := Int.ModEq.mul_left_cancel' hgZ he
  let target := ((d/(g:ℤ)) % (m:ℤ)).toNat
  let inverse := (target.gcdA m % (m:ℤ)).toNat
  change (match cachedTable p m with
    | none => none
    | some (_,T,table) => some ⟨g,m,inverse,T,table⟩) = some t at ht
  split at ht
  · contradiction
  · rename_i m' T table hT
    injection ht with htt
    subst t
    obtain ⟨rfl,hTpos,_⟩ := cachedTable_sound (a := 0) hpb hT
    have hv := (List.all_eq_true.mp (tablesFor_valid hpb)) _ (List.mem_of_find?_eq_some hT)
    have hpT : p^T%m = 1 := by
      simpa only [validRankTable,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] using
        (show p^T%m = 1 from (by
          simp only [validRankTable,Bool.and_eq_true_iff,decide_eq_true_eq,beq_iff_eq] at hv
          exact hv.1.2))
    let r := (T-a%T)%T
    have heq : (inverse*u)%m = p^r%m := inverse_target hm hTpos hpT hu' hpq' hnew
    obtain ⟨_,_,hrank⟩ := cachedTable_sound (a := r) hpb hT
    let val := readRank table ((inverse*u)%m)
    have hval : val = r := by
      dsimp only [val]
      rw [heq,hrank,Nat.mod_eq_of_lt (Nat.mod_lt _ hTpos)]
    let answer := if val < T then (T-val)%T else T
    have haEq : answer = (T-r)%T := by
      dsimp only [answer]
      rw [hval, if_pos (show r < T from Nat.mod_lt _ hTpos)]
    change answer < T ∧ a ≡ answer [MOD T]
    rw [haEq]
    have hrem : (T-r)%T = a%T := by
      have ha := Nat.mod_lt a hTpos
      rcases eq_or_ne (a%T) 0 with hz | hz
      · simp [r,hz]
      · rw [show r = T-a%T from Nat.mod_eq_of_lt (by omega)]
        rw [show T-(T-a%T) = a%T by omega,Nat.mod_eq_of_lt ha]
    rw [hrem]
    exact ⟨Nat.mod_lt _ hTpos, (Nat.mod_modEq _ _).symm⟩

private theorem setAnchor_preserves (mask i j : ℕ) (h : mask.testBit i) :
    (setAnchor mask j).testBit i := by
  simp [setAnchor,h]

private theorem setAnchor_contains (mask j : ℕ) : (setAnchor mask j).testBit j := by
  simp [setAnchor]

private theorem foldMask_preserves {α : Type*} (update : ℕ → α → ℕ)
    (h : ∀ mask step j, mask.testBit j → (update mask step).testBit j)
    (data : List α) (initial j : ℕ) (hj : initial.testBit j) :
    (data.foldl update initial).testBit j := by
  induction data generalizing initial with
  | nil => exact hj
  | cons x xs ih => exact ih _ (h _ _ _ hj)

private theorem foldMask_inserts {α : Type*} (update : ℕ → α → ℕ)
    (h : ∀ mask step j, mask.testBit j → (update mask step).testBit j)
    (data : List α) (initial j : ℕ) {step : α} (hs : step ∈ data)
    (hj : ∀ initial, (update initial step).testBit j) : (data.foldl update initial).testBit j := by
  induction data generalizing initial with
  | nil => simp at hs
  | cons x xs ih =>
    rcases List.mem_cons.mp hs with eq | hs
    · subst x
      change (xs.foldl update (update initial step)).testBit j = true
      exact foldMask_preserves update h _ _ _ (hj _)
    · exact ih _ hs

private theorem orbitPeriod47 {p : ℕ} (hpb : p ≤ 39) (hp : p.Coprime 47) :
    let T := match cachedTable p 47 with
      | some (_,T,_) => T
      | none => period p 47
    0 < T ∧ p^T % 47 = 1 := by
  split
  · rename_i m' T packed ht
    obtain ⟨rfl,hpos,_⟩ := cachedTable_sound (a := 0) hpb ht
    have hv := (List.all_eq_true.mp (tablesFor_valid hpb)) _ (List.mem_of_find?_eq_some ht)
    unfold validRankTable at hv
    simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at hv
    exact ⟨hpos,hv.1.2⟩
  · refine ⟨by simp [period],?_⟩
    rw [rank_period_eq_order (by decide : 1 < 47) hp]
    exact (unit_pow_test (by decide : 1 < 47) hp).mp (pow_orderOf_eq_one _)

private theorem orbitResidue_of_layout {p c T a : ℕ} {anchor shift : ℤ}
    (hT : p^T % 47 = 1) (h : Int.ModEq 47 (((p^a : ℕ) : ℤ)*((c : ℕ) : ℤ)) (anchor+shift)) :
    ((((p^(a%T)%47)*(c%47) : ℕ) : ℤ) - shift) % 47 = anchor % 47 := by
  have hperiod : p^T ≡ 1 [MOD 47] := hT
  have hpe : p^(a%T)%47 ≡ p^a [MOD 47] :=
    (Nat.mod_modEq _ _).trans (reduce_pow_period hperiod a).symm
  have hw := (hpe.mul (Nat.mod_modEq c 47))
  have hwZ := Int.natCast_modEq_iff.mpr hw
  rw [Nat.cast_mul, Nat.cast_mul] at hwZ
  have he := (hwZ.trans h).sub_right shift
  rwa [add_sub_cancel_right] at he

private theorem compatible_after_period {a T : ℕ} {ranks : List (ℕ × ℕ)}
    (hr : ∀ t ∈ ranks, a ≡ t.2 [MOD t.1]) :
    ranks.all (fun (t,r) => (a%T) % T.gcd t == r % T.gcd t) = true := by
  rw [List.all_eq_true]
  rintro ⟨t,r⟩ h
  have h1 := (Nat.mod_modEq a T).of_dvd (Nat.gcd_dvd_left T t)
  have h2 := (hr (t,r) h).of_dvd (Nat.gcd_dvd_right T t)
  have he : a%T % T.gcd t = r % T.gcd t := h1.trans h2
  simpa only [beq_iff_eq] using he

private def orbitStep (T allowed c : ℕ) (shift : ℤ) (ranks : List (ℕ × ℕ)) (acc : ℕ)
    (pair : ℕ × ℕ) : ℕ :=
  let (e,pe) := pair
  let residue := (((pe*(c%47) : ℕ) : ℤ)-shift) % 47 |>.toNat
  if allowed.testBit residue && !acc.testBit residue &&
      ranks.all (fun (t,r) => e % T.gcd t == r % T.gcd t) then
    setAnchor acc residue else acc

private theorem orbitStep_preserves (T allowed c : ℕ) (shift : ℤ) (ranks : List (ℕ × ℕ))
    (acc : ℕ) (pair : ℕ × ℕ) (i : ℕ) (hi : acc.testBit i) :
    (orbitStep T allowed c shift ranks acc pair).testBit i := by
  rcases pair with ⟨e,pe⟩
  simp only [orbitStep]
  split
  · exact setAnchor_preserves _ _ _ hi
  · exact hi

private theorem orbitStep_inserts {p c T a allowed : ℕ} {anchor shift : ℤ} {ranks : List (ℕ × ℕ)}
    (hT : p^T%47 = 1) (h : Int.ModEq 47 (((p^a : ℕ) : ℤ)*(c : ℤ)) (anchor+shift))
    (ha : allowed.testBit (anchor%47).toNat)
    (hranks : ∀ t ∈ ranks, a ≡ t.2 [MOD t.1]) (acc : ℕ) :
    (orbitStep T allowed c shift ranks acc (a%T,p^(a%T)%47)).testBit (anchor%47).toNat := by
  by_cases hb : acc.testBit (anchor%47).toNat
  · exact orbitStep_preserves _ _ _ _ _ _ _ _ hb
  · have hb' := Bool.eq_false_iff.mpr hb
    unfold orbitStep
    dsimp only
    rw [orbitResidue_of_layout hT h]
    simp [ha,hb',compatible_after_period hranks,setAnchor_contains]

private theorem checkedRanks_exists {c a : ℕ} {known : List (ℕ × ℕ)} {tests : List PreparedTest}
    (hknown : ∀ r ∈ known, a ≡ r.2 [MOD r.1])
    (htests : ∀ t ∈ tests, (calculateRank c t).2 < (calculateRank c t).1 ∧
      a ≡ (calculateRank c t).2 [MOD (calculateRank c t).1]) :
    ∃ ranks, checkedRanks c known tests = some ranks ∧ ∀ r ∈ ranks, a ≡ r.2 [MOD r.1] := by
  induction tests generalizing known with
  | nil => exact ⟨known,rfl,hknown⟩
  | cons t ts ih =>
    let r := calculateRank c t
    have h := htests t (List.mem_cons_self ..)
    have hcompat : compatibleWith r known = true := by
      unfold compatibleWith
      apply List.all_eq_true.mpr
      intro other hother
      rw [beq_iff_eq]
      have hr := h.2.of_dvd (Nat.gcd_dvd_left r.1 other.1)
      have ho := (hknown other hother).of_dvd (Nat.gcd_dvd_right r.1 other.1)
      exact hr.symm.trans ho
    obtain ⟨ranks,hranks,hs⟩ := ih (known := r::known) (by
      intro s hs
      rcases List.mem_cons.mp hs with eq | hs
      · exact eq ▸ h.2
      · exact hknown s hs) (fun u hu => htests u (List.mem_cons_of_mem _ hu))
    refine ⟨ranks,?_,hs⟩
    change (if r.2 < r.1 && compatibleWith r known then checkedRanks c (r::known) ts else none) = some ranks
    have hlt : r.2 < r.1 := h.1
    simp [hlt,hcompat,hranks]

private def cofactorStep (p T allowed known : ℕ) (shift : ℤ) (tests : List PreparedTest)
    (found u : ℕ) : ℕ :=
  if found = allowed then found else
    let c := known*u
    match checkedRanks c [] tests with
    | none => found
    | some ranks =>
      ((List.range T).map (fun e => (e, p^e % 47))).foldl (orbitStep T allowed c shift ranks) found

private theorem cofactorStep_preserves (p T allowed known : ℕ) (shift : ℤ) (tests : List PreparedTest)
    (found u i : ℕ) (hi : found.testBit i) :
    (cofactorStep p T allowed known shift tests found u).testBit i := by
  unfold cofactorStep
  split
  · exact hi
  · dsimp only
    split
    · exact hi
    · exact foldMask_preserves _ (orbitStep_preserves _ _ _ _ _) _ _ _ hi

private theorem cofactorStep_inserts {p T allowed known u a : ℕ} {shift anchor : ℤ}
    {tests : List PreparedTest} (hT0 : 0 < T) (hT : p^T % 47 = 1)
    (h : Int.ModEq 47 (((p^a : ℕ) : ℤ)*((known*u : ℕ) : ℤ)) (anchor+shift))
    (ha : allowed.testBit (anchor%47).toNat)
    (hranks : ∀ t ∈ tests, (calculateRank (known*u) t).2 < (calculateRank (known*u) t).1 ∧
      a ≡ (calculateRank (known*u) t).2 [MOD (calculateRank (known*u) t).1]) (found : ℕ) :
    (cofactorStep p T allowed known shift tests found u).testBit (anchor%47).toNat := by
  obtain ⟨ranks,hr,hranks'⟩ := checkedRanks_exists (known := []) (by simp) hranks
  unfold cofactorStep
  split
  · rename_i hfound
    simpa [hfound] using ha
  · dsimp only
    rw [hr]
    exact foldMask_inserts _ (orbitStep_preserves _ _ _ _ _) _ _ _
      (List.mem_map.mpr ⟨a%T,List.mem_range.mpr (Nat.mod_lt _ hT0),rfl⟩)
      (orbitStep_inserts hT h ha hranks')

/-- The selected owners determine the part of a pivot's cofactor visible to the current prefix. -/
private def visibleCofactor (state : List (ℕ × ℤ)) (pivot : ℕ × ℤ) : ℕ :=
  ((state.filter (fun a => a.1 != pivot.1)).map fun (q,y) => q^(pivot.2-y).natAbs.factorization q).prod

private def visibleTests (N : ℕ) (state : List (ℕ × ℤ)) (pivot : ℕ × ℤ) : List PreparedTest :=
  (state.filter (fun a => a.1 != pivot.1)).filterMap fun (q,y) => prepareTest N pivot.1 q (pivot.2-y)

private theorem candidateMask_tracks {N allowed c a : ℕ} {state : List (ℕ × ℤ)}
    {pivot : ℕ × ℤ} {unknown : List ℕ} {anchor : ℤ}
    (hpb : pivot.1 ≤ 39) (hp : pivot.1.Coprime 47)
    (hC : ∃ u ∈ unknown, c = visibleCofactor state pivot * u)
    (hA : Int.ModEq 47 (((pivot.1^a : ℕ) : ℤ)*(c:ℤ)) (anchor+pivot.2))
    (hb : allowed.testBit (anchor%47).toNat)
    (hr : ∀ t ∈ visibleTests N state pivot, (calculateRank c t).2 < (calculateRank c t).1 ∧
      a ≡ (calculateRank c t).2 [MOD (calculateRank c t).1]) :
    (candidateMask N state pivot unknown allowed).testBit (anchor%47).toNat := by
  let p := pivot.1
  let T := match cachedTable p 47 with
    | some (_,T,_) => T
    | none => period p 47
  let known := visibleCofactor state pivot
  let tests := visibleTests N state pivot
  change (unknown.foldl (cofactorStep p T allowed known pivot.2 tests) 0).testBit (anchor%47).toNat = true
  obtain ⟨u,hu,he⟩ := hC
  change c = known*u at he
  subst c
  obtain ⟨h0,hT⟩ : 0 < T ∧ p^T % 47 = 1 := orbitPeriod47 hpb hp
  exact foldMask_inserts _ (cofactorStep_preserves _ _ _ _ _ _) _ _ _ hu
    (cofactorStep_inserts h0 hT hA hb hr)

private theorem stateMask_tracks {N allowed bit : ℕ} {state : List (ℕ × ℤ)} {unselected : List ℕ}
    (h : ∀ pivot ∈ state, ∀ allowed : ℕ, allowed.testBit bit →
      (candidateMask N state pivot (remainingChoices N state pivot.2 unselected) allowed).testBit bit)
    (ha : allowed.testBit bit) : (stateMask N state unselected allowed).testBit bit := by
  unfold stateMask
  suffices hh : ∀ ps : List (ℕ × ℤ), ps ⊆ state → ∀ m : ℕ, m.testBit bit →
    (ps.foldl (fun mask pivot => if mask = 0 then 0 else
      candidateMask N state pivot (remainingChoices N state pivot.2 unselected) mask) m).testBit bit by
    exact hh state (fun _ hx => hx) allowed ha
  intro ps
  induction ps with
  | nil => intro _ _ hm; exact hm
  | cons q qs ih =>
    intro hsub m hm
    have hm0 : m ≠ 0 := fun he => by simp [he] at hm
    simp only [List.foldl_cons,if_neg hm0]
    exact ih (fun p hp => hsub (List.mem_cons_of_mem _ hp)) _ (h q (hsub (List.mem_cons_self ..)) m hm)

private theorem nextMaskStates_tracks {N p allowed bit : ℕ} {unselected : List ℕ}
    {states : List (List (ℕ × ℤ) × ℕ)} {state : List (ℕ × ℤ)} {x : ℤ}
    (hS : (state,allowed) ∈ states) (hN : 0 < N) (hx : -((N-1 : ℕ) : ℤ) ≤ x ∧ x ≤ ((N-1 : ℕ) : ℤ))
    (hSep : ∀ w ∈ state, x ≠ w.2 ∧ (x-w.2).natAbs < N)
    (hb : (stateMask N ((p,x)::state) unselected allowed).testBit bit) :
    ((p,x)::state, stateMask N ((p,x)::state) unselected allowed) ∈
      nextMaskStates N p unselected states := by
  unfold nextMaskStates
  apply List.mem_flatMap.mpr
  refine ⟨(state,allowed),hS,?_⟩
  apply List.mem_filterMap.mpr
  refine ⟨x,?_,?_⟩
  · let i := (x+((N-1 : ℕ) : ℤ)).toNat
    have hi : (i : ℤ) = x+((N-1 : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
    have hb : i < 2*N-1 := by omega
    exact (List.mem_map (f := fun j : ℕ => (j : ℤ)-((N-1 : ℕ) : ℤ))).mpr
      ⟨i,List.mem_range.mpr hb,by
        change (i:ℤ)-((N-1 : ℕ):ℤ) = x
        rw [hi,add_sub_cancel_right]⟩
  · have hs : state.all (fun (_,y) => x != y && (x-y).natAbs < N) = true := by
      rw [List.all_eq_true]
      rintro ⟨q,y⟩ h
      have h' := hSep (q,y) h
      simp [h'.1,h'.2]
    have hn0 : stateMask N ((p,x)::state) unselected allowed ≠ 0 := by
      intro he
      simp [he] at hb
    simp [hs,hn0]

private def encodeOffsets (x : ℕ → ℤ) (primes : List ℕ) : List (ℕ × ℤ) :=
  primes.map fun p => (p,x p)

private theorem prod_map_filter_ne {α : Type*} [DecidableEq α] {p : α} {l : List α}
    (f : α → ℕ) (h : f p = 1) : ((l.filter (· != p)).map f).prod = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    rcases eq_or_ne q p with rfl | hn
    · simp [h,ih]
    · simp [hn,ih]

private theorem divisorChoices_contains_product (ps : List ℕ) (exponent bound : ℕ → ℕ)
    (h : ∀ q ∈ ps, exponent q ≤ bound q) :
    (ps.map (fun q => q^exponent q)).prod ∈ divisorChoices (ps.map fun q => (q,bound q)) := by
  induction ps with
  | nil => simp [divisorChoices]
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, divisorChoices, List.mem_flatMap]
    refine ⟨exponent q, List.mem_range.mpr (by have := h q (by simp); omega), List.mem_map.mpr ?_⟩
    exact ⟨_,ih (fun r hr => h r (List.mem_cons_of_mem _ hr)),rfl⟩

private theorem foldMin_bound {state : List (ℕ × ℤ)} {a b : ℤ}
    (ha : b ≤ a) (hb : ∀ w ∈ state, b ≤ w.2) : b ≤ lowest a state := by
  induction state generalizing a with
  | nil => exact ha
  | cons w rest ih =>
    exact ih (le_min ha (hb w (List.mem_cons_self ..))) (fun v hv => hb v (List.mem_cons_of_mem _ hv))

private theorem foldMax_bound {state : List (ℕ × ℤ)} {a b : ℤ}
    (ha : a ≤ b) (hb : ∀ w ∈ state, w.2 ≤ b) : highest a state ≤ b := by
  induction state generalizing a with
  | nil => exact ha
  | cons w rest ih =>
    exact ih (max_le ha (hb w (List.mem_cons_self ..))) (fun v hv => hb v (List.mem_cons_of_mem _ hv))

private theorem gap_within_remaining {N : ℕ} {state : List (ℕ × ℤ)} {a b : ℤ}
    (ha : (a-b).natAbs < N) (hb : ∀ w ∈ state, (w.2-b).natAbs < N) :
    (a-b).natAbs ≤ remainingGap N state a := by
  let width : ℤ := (N-1 : ℕ)
  have hal : b-width ≤ a := by dsimp [width]; omega
  have hah : a ≤ b+width := by dsimp [width]; omega
  have hL : b-width ≤ lowest a state := foldMin_bound hal (fun w hw => by
    have := hb w hw
    dsimp [width]
    omega)
  have hH : highest a state ≤ b+width := foldMax_bound hah (fun w hw => by
    have := hb w hw
    dsimp [width]
    omega)
  by_cases hab : a ≤ b
  · have hcap : (a-b).natAbs+(a-lowest a state).toNat ≤ N-1 := by
      dsimp [width] at hL
      omega
    have hl := min_le_left (a-lowest a state).toNat (highest a state-a).toNat
    unfold remainingGap
    omega
  · have hcap : (a-b).natAbs+(highest a state-a).toNat ≤ N-1 := by
      dsimp [width] at hH
      omega
    have hr := min_le_right (a-lowest a state).toNat (highest a state-a).toNat
    unfold remainingGap
    omega

private theorem cofactor_for_prefix {N p c : ℕ} {x : ℕ → ℤ} {full seen rest : List ℕ}
    (hfull : full.Nodup) (hperm : (seen ++ rest).Perm full) (hps : p ∈ seen)
    (hc : 0 < c) (hsub : c.primeFactors ⊆ full.toFinset) (hcp : ¬ p ∣ c)
    (hprime : ∀ q ∈ full, q.Prime)
    (hgap : ∀ u ∈ full, ∀ q ∈ full, u ≠ q → 0 < (x u-x q).natAbs ∧ (x u-x q).natAbs < N)
    (hval : ∀ q ∈ full, p ≠ q → c.factorization q = (x p-x q).natAbs.factorization q) :
    ∃ u ∈ remainingChoices N (encodeOffsets x seen) (x p) rest,
      c = visibleCofactor (encodeOffsets x seen) (p,x p) * u := by
  let f := fun q : ℕ => q^c.factorization q
  have hnd := hperm.nodup_iff.mpr hfull
  have hpn : p ∉ rest := by
    have hdisjoint := (List.nodup_append.mp hnd).2.2
    exact fun h => hdisjoint p hps p h rfl
  let cap := remainingGap N (encodeOffsets x seen) (x p)
  have hpP := hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hps))
  have hex : ∀ q ∈ rest, c.factorization q ≤ Nat.log q cap := by
    intro q hq
    have hqP := hperm.mem_iff.mp (List.mem_append.mpr (Or.inr hq))
    have hpq : p ≠ q := fun he => hpn (he ▸ hq)
    obtain ⟨hpos,hb⟩ := hgap p hpP q hqP hpq
    have hcap : (x p-x q).natAbs ≤ cap := gap_within_remaining hb (by
      intro w hw
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hw
      have hrP := hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hr))
      have hrq : r ≠ q := by
        intro he
        have hd := (List.nodup_append.mp hnd).2.2
        exact hd r hr q hq he
      exact (hgap r hrP q hqP hrq).2)
    rw [hval q hqP hpq]
    exact Nat.le_log_of_pow_le (hprime q hqP).one_lt
      ((Nat.ordProj_le q hpos.ne').trans hcap)
  refine ⟨(rest.map f).prod,divisorChoices_contains_product rest c.factorization (fun q => Nat.log q cap) hex,?_⟩
  have hf : f p = 1 := by simp [f,Nat.factorization_eq_zero_of_not_dvd hcp]
  have hh : visibleCofactor (encodeOffsets x seen) (p,x p) = (seen.map f).prod := by
    rw [← prod_map_filter_ne f hf]
    simp only [visibleCofactor, encodeOffsets, List.filter_map, List.map_map, Function.comp_apply]
    congr 1
    apply List.map_congr_left
    intro q hq
    obtain ⟨hq,hn⟩ := List.mem_filter.mp hq
    have hpq : p ≠ q := (by simpa using hn : q ≠ p).symm
    have hqP := hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hq))
    simp [f,hval q hqP hpq]
  rw [hh, ← List.prod_append, ← List.map_append]
  rw [(hperm.map f).prod_eq]
  rw [← List.prod_toFinset f hfull]
  exact factorization_over hc.ne' hsub

private theorem siftMask_tracks (N : ℕ) (coordinates : ℕ → ℤ) (bit : ℕ) (full : List ℕ)
    (advance : ∀ seen p rest states mask, (seen ++ p :: rest).Perm full →
      (encodeOffsets coordinates seen,mask) ∈ states → mask.testBit bit →
      ∃ mask', (encodeOffsets coordinates (p::seen),mask') ∈ nextMaskStates N p rest states ∧ mask'.testBit bit)
    (rem seen : List ℕ) (states : List (List (ℕ × ℤ) × ℕ)) (mask : ℕ)
    (hperm : (seen++rem).Perm full) (hS : (encodeOffsets coordinates seen,mask) ∈ states)
    (hbit : mask.testBit bit) : siftMask N rem states ≠ [] := by
  induction rem generalizing seen states mask with
  | nil =>
    intro h
    change states = [] at h
    rw [h] at hS
    exact List.not_mem_nil hS
  | cons p rest ih =>
    obtain ⟨mask',hm',hb'⟩ := advance seen p rest states mask hperm hS hbit
    have hperm' : ((p::seen)++rest).Perm full := List.perm_middle.symm.trans hperm
    have hempty : (nextMaskStates N p rest states).isEmpty = false := by
      cases he : nextMaskStates N p rest states with
      | nil => simp [he] at hm'
      | cons q qs => rfl
    simpa [siftMask,hempty] using ih (p::seen) (nextMaskStates N p rest states) mask' hperm' hm' hb'

/-- The arithmetic data of owners relative to the position of 2. -/
private structure OwnerLayout (N : ℕ) (full : List ℕ) where
  x : ℕ → ℤ
  exponent : ℕ → ℕ
  cofactor : ℕ → ℕ
  anchor : ℤ
  zero : x 2 = 0
  bound : ∀ p ∈ full, -((N-1 : ℕ) : ℤ) ≤ x p ∧ x p ≤ ((N-1 : ℕ) : ℤ)
  gap : ∀ p ∈ full, ∀ q ∈ full, p ≠ q → 0 < (x p-x q).natAbs ∧ (x p-x q).natAbs < N
  positive : ∀ p ∈ full, 0 < cofactor p
  support : ∀ p ∈ full, (cofactor p).primeFactors ⊆ full.toFinset
  coprime : ∀ p ∈ full, ¬ p ∣ cofactor p
  common : ∀ p ∈ full, Int.ModEq 47 ((p : ℤ)^exponent p * cofactor p) (anchor+x p)
  valuation : ∀ p ∈ full, ∀ q ∈ full, p ≠ q →
    (cofactor p).factorization q = (x p-x q).natAbs.factorization q
  localMod : ∀ p ∈ full, ∀ q ∈ full, p ≠ q →
    Int.ModEq ((q ^ (Nat.log q (N-1)+1) : ℕ) : ℤ) ((p : ℤ)^exponent p * cofactor p) (x p-x q)

private theorem OwnerLayout.prefix_survives {N : ℕ} {full seen rest : List ℕ}
    (L : OwnerLayout N full) (hfull : full.Nodup) (hN : N ≤ 39)
    (hprime : ∀ p ∈ full, p.Prime ∧ p ≤ N) (hperm : (seen ++ rest).Perm full)
    {allowed : ℕ} (hbit : allowed.testBit (L.anchor%47).toNat) :
    (stateMask N (encodeOffsets L.x seen) rest allowed).testBit
      (L.anchor%47).toNat := by
  apply stateMask_tracks _ hbit
  intro pivot hpivot mask hmask
  obtain ⟨p,hps,rfl⟩ := List.mem_map.mp hpivot
  have hp := hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hps))
  obtain ⟨hpp,hpb⟩ := hprime p hp
  have hp47 : p.Coprime 47 := hpp.coprime_iff_not_dvd.mpr fun h => by
    have h47 : Nat.Prime 47 := by decide
    have := (Nat.dvd_prime h47).mp h
    have := hpp.one_lt
    omega
  apply candidateMask_tracks (hpb.trans hN) hp47
    (cofactor_for_prefix hfull hperm hps (L.positive p hp) (L.support p hp) (L.coprime p hp)
      (fun r hr => (hprime r hr).1) L.gap (L.valuation p hp))
    (by simpa only [Nat.cast_pow] using L.common p hp) hmask
  intro test htest
  obtain ⟨w,hw,ht⟩ := List.mem_filterMap.mp htest
  obtain ⟨hw,hd⟩ := List.mem_filter.mp hw
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  have hqf := hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hq))
  have hpq : p ≠ q := (by simpa using hd : q ≠ p).symm
  exact prepareTest_correct (hpb.trans hN) hpp (hprime q hqf).1 hpq (L.positive p hp)
    (L.gap p hp q hqf hpq) (L.valuation p hp q hqf hpq) (L.localMod p hp q hqf hpq) ht

private def normalized_layout {n N : ℕ} {full : List ℕ} {owner exp cof : ℕ → ℕ} {base : ℤ}
    (hn : n ≤ N) (hn2 : 2 ≤ n) (hfull : full.toFinset = Nat.primesLE n)
    (hinj : Set.InjOn owner (Nat.primesLE n))
    (hdata : ∀ p ∈ Nat.primesLE n, owner p < n ∧ 0 < cof p ∧ (cof p).primeFactors ⊆ Nat.primesLE n ∧
      (¬ p ∣ cof p) ∧ Int.ModEq 47 ((p : ℤ)^exp p * cof p) (base+owner p))
    (hpair : ∀ p ∈ Nat.primesLE n, ∀ q ∈ Nat.primesLE n, p ≠ q →
      (cof p).factorization q = ((owner p-owner q)+(owner q-owner p)).factorization q ∧
      Int.ModEq ((q ^ (Nat.log q (N-1)+1) : ℕ) : ℤ) ((p : ℤ)^exp p * cof p) ((owner p:ℤ)-owner q)) :
    OwnerLayout N full := by
  have translate (p : ℕ) (hp : p ∈ full) : p ∈ Nat.primesLE n := by
    rw [← hfull]
    simpa using hp
  let x := fun p => (owner p : ℤ)-owner 2
  have h2 := (hdata 2 (Nat.mem_primesLE.mpr ⟨hn2,Nat.prime_two⟩)).1
  have gap (p q : ℕ) : (x p-x q).natAbs = (owner p-owner q)+(owner q-owner p) := by
    dsimp [x]
    omega
  refine ⟨x,exp,cof,base+owner 2,by simp [x],?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p hp
    have hb := (hdata p (translate p hp)).1
    dsimp [x]
    omega
  · intro p hp q hq hne
    have hp' := translate p hp
    have hq' := translate q hq
    have hb := (hdata p hp').1
    have hc := (hdata q hq').1
    have he : owner p ≠ owner q := fun h => hne (hinj hp' hq' h)
    rw [gap]
    omega
  · exact fun p hp => (hdata p (translate p hp)).2.1
  · intro p hp
    rw [hfull]
    exact (hdata p (translate p hp)).2.2.1
  · exact fun p hp => (hdata p (translate p hp)).2.2.2.1
  · intro p hp
    have he : base + (owner 2 : ℤ) + x p = base + (owner p : ℤ) := by dsimp [x]; omega
    rw [he]
    exact (hdata p (translate p hp)).2.2.2.2
  · intro p hp q hq hne
    rw [gap]
    exact (hpair p (translate p hp) q (translate q hq) hne).1
  · intro p hp q hq hne
    have he : x p-x q = (owner p : ℤ)-owner q := by dsimp [x]; omega
    rw [he]
    exact (hpair p (translate p hp) q (translate q hq) hne).2

private def ownerRemainder (N : ℕ) : List ℕ :=
  (if N = 22 then [11,5,13,19,17,7] else [23,11,13,5,7,17,19,29,31,37]).filter (· ≤ N)

private def ownerSeed (N i : ℕ) : List (List (ℕ × ℤ) × ℕ) :=
  let x := (i : ℤ)-((N-1 : ℕ) : ℤ)
  if x = 0 then [] else [([(3,x),(2,0)],2^47-1)]

/-- Whether the arithmetic filters reject every layout extending the given seed. -/
private def checkOwnerSeed (N i : ℕ) : Bool :=
  (siftMask N (ownerRemainder N) (ownerSeed N i)).isEmpty

/-- Expose each fixed kernel check as a separate proof obligation. -/
theorem certifySeed (N i : ℕ) (h : checkOwnerSeed N i = true) : checkOwnerSeed N i = true := h

private theorem OwnerLayout.some_seed_survives {N : ℕ}
    (L : OwnerLayout N (2 :: 3 :: ownerRemainder N)) (hN : 0 < N ∧ N ≤ 39)
    (hfull : (2 :: 3 :: ownerRemainder N).Nodup)
    (hprime : ∀ p ∈ 2 :: 3 :: ownerRemainder N, p.Prime ∧ p ≤ N) :
    ∃ i < 2*N-1, checkOwnerSeed N i = false := by
  let rest := ownerRemainder N
  let bit := (L.anchor%47).toNat
  have hbit : bit < 47 := by
    change (L.anchor % 47).toNat < 47
    have hlo := Int.emod_nonneg L.anchor (by decide : (47 : ℤ) ≠ 0)
    have hhi := Int.emod_lt_of_pos L.anchor (by decide : (0 : ℤ) < 47)
    omega
  have hb : (2^47-1 : ℕ).testBit bit := by
    rw [Nat.testBit_two_pow_sub_one]
    simpa using hbit
  have hmem2 : 2 ∈ 2 :: 3 :: rest := List.mem_cons_self ..
  have hmem3 : 3 ∈ 2 :: 3 :: rest := List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have h3 := L.bound 3 hmem3
  have hgap := (L.gap 3 hmem3 2 hmem2 (by decide)).1
  have hnonzero : L.x 3 ≠ 0 := by
    intro h
    simp [h,L.zero] at hgap
  let i := (L.x 3 + ((N-1 : ℕ) : ℤ)).toNat
  have hi : (i : ℤ) = L.x 3 + ((N-1 : ℕ) : ℤ) := Int.toNat_of_nonneg (by omega)
  have hib : i < 2*N-1 := by omega
  have hseed : (encodeOffsets L.x [3,2],2^47-1) ∈ ownerSeed N i := by
    have hs : (i : ℤ)-((N-1 : ℕ) : ℤ) = L.x 3 := by rw [hi,add_sub_cancel_right]
    simp [ownerSeed,hs,encodeOffsets,L.zero,hnonzero]
  refine ⟨i,hib,?_⟩
  suffices hs : siftMask N rest (ownerSeed N i) ≠ [] by
    cases hc : siftMask N rest (ownerSeed N i) with
    | nil => exact (hs hc).elim
    | cons w ws => simp [checkOwnerSeed,← show rest = ownerRemainder N by rfl,hc]
  apply siftMask_tracks N L.x bit (2 :: 3 :: rest) _ rest [3,2] _ (2^47-1)
    ((List.Perm.swap 2 3 []).append_right rest) hseed hb
  intro seen p rem states mask hperm hS hmask
  have hperm' : ((p::seen)++rem).Perm (2::3::rest) := List.perm_middle.symm.trans hperm
  have hp := hperm'.mem_iff.mp (List.mem_append.mpr (Or.inl (List.mem_cons_self ..)))
  have hb' := L.prefix_survives hfull hN.2 hprime hperm' hmask
  refine ⟨_,nextMaskStates_tracks hS hN.1 (L.bound p hp) ?_ hb',hb'⟩
  intro w hw
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hw
  have hqf := hperm.mem_iff.mp (List.mem_append.mpr (Or.inl hq))
  have hne : p ≠ q := by
    intro he
    have hd := (hperm'.nodup_iff.mpr hfull).of_append_left
    exact (List.nodup_cons.mp hd).1 (he.symm ▸ hq)
  have hg := L.gap p hp q hqf hne
  refine ⟨?_,hg.2⟩
  omega

/-- Prime supports stay fixed on these five groups of window lengths. -/
private def primeCap (n : ℕ) : ℕ :=
  if n ≤ 22 then 22 else if n ≤ 28 then 28 else if n ≤ 30 then 30 else if n ≤ 36 then 36 else 39

private theorem cap_data {n : ℕ} (hlo : 21 ≤ n) (hhi : n ≤ 39) :
    n ≤ primeCap n ∧ 0 < primeCap n ∧ primeCap n ≤ 39 ∧
    (2::3::ownerRemainder (primeCap n)).toFinset = Nat.primesLE n ∧
    (2::3::ownerRemainder (primeCap n)).Nodup ∧
    ∀ p ∈ 2::3::ownerRemainder (primeCap n), p.Prime ∧ p ≤ primeCap n := by
  interval_cases n <;> decide +kernel

private theorem exclude_certified_layout {n : ℕ} (hlo : 21 ≤ n) (hhi : n ≤ 39)
    (complete : ∀ i < 2*(primeCap n)-1, checkOwnerSeed (primeCap n) i = true)
    (owner exp cof : ℕ → ℕ) (base : ℤ)
    (hinj : Set.InjOn owner (Nat.primesLE n))
    (hdata : ∀ p ∈ Nat.primesLE n, owner p < n ∧ 0 < cof p ∧ (cof p).primeFactors ⊆ Nat.primesLE n ∧
      (¬ p ∣ cof p) ∧ Int.ModEq 47 ((p : ℤ)^exp p * cof p) (base+owner p))
    (hpair : ∀ p ∈ Nat.primesLE n, ∀ q ∈ Nat.primesLE n, p ≠ q →
      (cof p).factorization q = ((owner p-owner q)+(owner q-owner p)).factorization q ∧
      Int.ModEq ((q ^ (Nat.log q (primeCap n-1)+1) : ℕ) : ℤ) ((p : ℤ)^exp p * cof p) ((owner p:ℤ)-owner q)) :
    False := by
  obtain ⟨hcap,hpos,hu,hsupp,hnodup,hprime⟩ := cap_data hlo hhi
  let layout := normalized_layout hcap (by omega) hsupp hinj hdata hpair
  obtain ⟨i,hi,hfalse⟩ := layout.some_seed_survives ⟨hpos,hu⟩ hnodup hprime
  rw [complete i hi] at hfalse
  contradiction

private theorem primeCap_cases (n : ℕ) : primeCap n = 22 ∨ primeCap n = 28 ∨
    primeCap n = 30 ∨ primeCap n = 36 ∨ primeCap n = 39 := by
  unfold primeCap
  split_ifs <;> simp

end A325480Modular

namespace OMA.R_oeis_a325480_R1_H3_R2

open A325480Modular

/-- The window lengths 21 and 22 use the width-22 prime support. -/
def H1 : Prop := ∀ i < 43, checkOwnerSeed 22 i = true

/-- The two intermediate prime supports, ending at lengths 28 and 30. -/
def H2 : Prop := (∀ i < 55, checkOwnerSeed 28 i = true) ∧ (∀ i < 59, checkOwnerSeed 30 i = true)

/-- Lengths 31 through 36 have the same prime support. -/
def H3 : Prop := ∀ i < 71, checkOwnerSeed 36 i = true

/-- The largest window group, including the prime 37. -/
def H4 : Prop := ∀ i < 77, checkOwnerSeed 39 i = true

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a325480_R1.H3 := by
  intro h₁ h₂ h₃ h₄
  apply A325480WindowReduction.window_of_conditions _ certified_divisor_scan
  intro n hn hl
  dsimp only
  intro hbad
  obtain ⟨owner,exp,cof,base,hinj,hdata,hpair⟩ := hbad
  apply exclude_certified_layout hn hl _ owner exp cof base hinj hdata hpair
  intro i hi
  rcases primeCap_cases n with he | he | he | he | he <;> rw [he] at hi ⊢
  · exact h₁ i hi
  · exact h₂.1 i hi
  · exact h₂.2 i hi
  · exact h₃ i hi
  · exact h₄ i hi

end OMA.R_oeis_a325480_R1_H3_R2
