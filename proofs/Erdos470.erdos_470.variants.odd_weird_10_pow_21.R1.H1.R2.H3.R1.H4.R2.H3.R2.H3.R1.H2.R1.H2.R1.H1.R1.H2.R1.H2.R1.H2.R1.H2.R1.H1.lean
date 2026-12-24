import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-
# The cutoff 25 after 3, 5, 17 and 19

The split by the exponent of 5 also appears in @adammcarter's reduction:
https://github.com/lefttosolve2/open-math-agents/pull/281698

When 5 occurs once, the next prime is at least 29. For a repeated 5,
the supplied clauses cover 29 and all primes from 45 on. The proof
below handles the remaining range 31 ≤ k ≤ 44 in one argument.

Write B = 24225 and k < m < p < q < r for the five extra primes.
As Bkmpq is a deficient proper divisor, AM–GM gives kmpq > 4800000.
Thus r ≤ 8600000000. Proper divisor sums cover [15,20400] at B.
The lift through the final prime r uses the additional sum r + 5r
to bridge the gap below the start of the scaled interval.

The excess σ(n) − 2n is 2 modulo 4.
Below 15 represent 6 by 1 + 5. For 2, 10 and 14 project the equation
at successive prefixes, testing S ∣ 2Jz + E for the residual product z
and bounding primes by geometric series at each step.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/
namespace WeirdNine25
open Finset ArithmeticFunction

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
      obtain ⟨hdx, htb'⟩ := h2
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

private def insertSorted (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insertSorted x as

private def sortDivisors : List ℕ → List ℕ
  | [] => []
  | a :: as => insertSorted a (sortDivisors as)

private def powList (p : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | e + 1 => powList p e ++ [p ^ (e + 1)]

private def properDivsFromSpecs (specs : List (ℕ × ℕ)) (m : ℕ) : List ℕ :=
  let ds := specs.foldl (fun ds pe => ds.flatMap fun d => (powList pe.1 pe.2).map (d * ·)) [1]
  sortDivisors (ds.filter (· < m))

private def checkDivSet (specs : List (ℕ × ℕ)) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromSpecs specs m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {specs : List (ℕ × ℕ)} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet specs m prefLen C targetSum = true) :
    Covered m.properDivisors C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromSpecs specs m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  intro x hlo hhi
  obtain ⟨t, ht, hs⟩ := hcov_all x hlo hhi
  refine ⟨t, fun d hd => ?_, hs⟩
  have h1 := hdvd d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def Residues (m p A : ℕ) : Prop :=
  ∀ r < p, ∃ d ≤ A, d % p = r ∧
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬p ∣ a) ∧ ∑ a ∈ t, a = d

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

private def checkResidues (m p A : ℕ) (ds : List ℕ) : Bool :=
  let mask := subsetMask ds
  strictlyInc ds &&
    ds.all (fun d => m % d == 0 && decide (d < m) && decide (¬ p ∣ d)) &&
    (List.range p).all fun r => (List.range (A + 1)).any fun v => v % p == r && mask.testBit v

private lemma checkResidues_sound {m p A : ℕ} {ds : List ℕ}
    (h : checkResidues m p A ds = true) : Residues m p A := by
  simp only [checkResidues, Bool.and_eq_true, List.all_eq_true, beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨hinc, hds⟩, hres⟩ := h
  intro r hr
  obtain ⟨v, hv, hvr⟩ := List.any_eq_true.mp (hres r (List.mem_range.mpr hr))
  simp only [Bool.and_eq_true] at hvr
  obtain ⟨hvr, hbit⟩ := hvr
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit (strictlyInc_nodup hinc) hbit
  refine ⟨v, by have := List.mem_range.mp hv; omega, beq_iff_eq.mp hvr, t, ?_, ?_, hsum⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h.1.1, h.1.2⟩
  · intro d hd
    have h := hds d (List.mem_toFinset.mp (ht hd))
    exact h.2

private lemma residues_of_cover {m p C T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
    (hT : C + p - 1 ≤ T) (hcov : Covered m.properDivisors C T) :
    Residues m p (C + p - 1) := by
  intro r hr
  let d := C + (r + p - C % p) % p
  have hmod := Nat.mod_lt (r + p - C % p) hp
  have hCmod := Nat.mod_lt C hp
  have hl : C ≤ d := Nat.le_add_right _ _
  have hd : d ≤ C + p - 1 := by dsimp [d]; omega
  have hrem : d % p = r := by
    change (C + (r + p - C % p) % p) % p = r
    calc
      _ = (C % p + ((r + p - C % p) % p) % p) % p := Nat.add_mod _ _ _
      _ = (C % p + (r + p - C % p)) % p := by
        have h := Nat.add_mod (C % p) (r + p - C % p) p
        simpa only [Nat.mod_mod] using h.symm
      _ = r := by rw [show C % p + (r + p - C % p) = r + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hr]
  obtain ⟨t, ht, hsum⟩ := hcov d hl (hd.trans hT)
  exact ⟨d, hd, hrem, t, ht, fun x hx hx' => hnd (hx'.trans (Nat.mem_properDivisors.mp (ht hx)).1), hsum⟩

private lemma cover_mul {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (gap : ∀ x : ℕ, T < x → x < p*C + A → ∃ u ⊆ (m*p).properDivisors, ∑ d ∈ u, d = x) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
  by_cases hstep : x < p*C+A
  · exact gap x (by omega) hstep
  obtain ⟨a, ha, hamod, u, hu, hfree, hsum⟩ := hres (x % p) (Nat.mod_lt x hp)
  have hax : a ≤ x := by omega
  have hpa : p ∣ x - a := Nat.ModEq.dvd' hamod
  obtain ⟨y, hy⟩ := hpa
  have hxy : x = a + p * y := by omega
  have hyl : C ≤ y := by
    apply Nat.le_of_mul_le_mul_left _ hp
    omega
  have hyh : y ≤ T := by
    apply Nat.le_of_mul_le_mul_left _ hp
    rw [mul_comm p T]
    omega
  obtain ⟨t, ht, hts⟩ := hcov y hyl hyh
  have hdis : Disjoint u (t.image (p * ·)) := by
    rw [Finset.disjoint_left]
    intro z hz hzi
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hzi
    exact hfree _ hz (dvd_mul_right p d)
  refine ⟨u ∪ t.image (p * ·), ?_, ?_⟩
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · exact hsub (hu hz)
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp (ht hd)
      rw [mul_comm p d]
      exact Nat.mem_properDivisors.mpr
        ⟨Nat.mul_dvd_mul_right hdiv p, Nat.mul_lt_mul_of_pos_right hlt hp⟩
  · rw [Finset.sum_union hdis, hsum,
      Finset.sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),
      ← Finset.mul_sum, hts, hxy]

private lemma cover_mul_pow {m p C A T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hcov : Covered m.properDivisors C T)
    (hstep : p * C + A ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    rw [pow_succ, ← mul_assoc, ← mul_assoc]
    have hpow : 0 < p ^ e := pow_pos hp _
    have hm' := Nat.mul_pos hm hpow
    have hstep' := hstep.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T hpow) 1)
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih (by intros;omega)

private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hpC : p * C + p = p * (C + 1) := by ring
  have hCp : C + p - 1 + 1 = C + p := Nat.sub_add_cancel (by omega)
  have hpC_pos : 1 ≤ p * C := Nat.mul_pos hp hC
  have hT : C + p - 1 ≤ T := by omega
  have hres := residues_of_cover hp hnd hT hcov
  exact cover_mul_pow hm hp hres hcov (by omega) e

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

private abbrev B : ℕ := 24225
private abbrev T : ℕ := 20400

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma covered_base : Covered B.properDivisors 15 T := by
  exact checkDivSet_sound (specs := [(3,1),(5,2),(17,1),(19,1)])
    (prefLen := 12) (targetSum := 20415) (by decide +kernel)

private lemma res5 : Residues B 5 200 :=
  checkResidues_sound (ds := [1,3,17,19,51,57]) (by decide +kernel)

private lemma res17 : Residues B 17 160 :=
  checkResidues_sound (ds := [1,3,5,15,19,25,57]) (by decide +kernel)

private lemma res19 : Residues B 19 160 :=
  checkResidues_sound (ds := [1,3,5,15,17,25,51]) (by decide +kernel)

private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*15 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 15 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 15 (T*(X*p^e)) := by
  have pos : 0 < B*X := Nat.mul_pos (by decide) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right B X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e

private def valu (a b c : ℕ) : ℕ := 5^a * 17^b * 19^c


private lemma cover_last {m p T : ℕ} (hm : 5 < m) (h5 : 5 ∣ m) (hp : 5 < p)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 15 T)
    (step : 11*p + 15 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 15 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 15+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 15 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    obtain ⟨u,hu,hs⟩ := hcov (x-6*p) (by omega) (by omega)
    have free : ∀ z ∈ u, ¬ p ∣ z := fun z hz h =>
      hnd (dvd_trans h (Nat.mem_properDivisors.mp (hu hz)).1)
    have h1 : p ∉ insert (5*p) u := by
      rw [Finset.mem_insert]; exact fun h => h.elim (by omega) (fun h => free p h (dvd_refl p))
    have h2 : 5*p ∉ u := fun h => free (5*p) h (dvd_mul_left p 5)
    refine ⟨insert p (insert (5*p) u), ?_, ?_⟩
    · refine Finset.insert_subset ?_ (Finset.insert_subset ?_
        (hu.trans (properDivisors_mono (dvd_mul_right m p) (Nat.mul_pos mp pp))))
      · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left p _, lt_mul_of_one_lt_left pp (by omega)⟩
      · exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right h5 p, Nat.mul_lt_mul_of_pos_right hm pp⟩
    · rw [Finset.sum_insert h1,Finset.sum_insert h2,hs];omega
  cases e with
  | zero => simpa using hcov
  | succ e =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow (Nat.mul_pos mp pp) pp
      (residues_mono (dvd_mul_right m p) (Nat.mul_pos mp pp) hres) first
    have := Nat.mul_le_mul_left T (show 2 ≤ p by omega)
    omega


private lemma product_lower {k m p q : ℕ}
    (defi : 44640*((k+1)*((m+1)*((p+1)*(q+1)))) < 2*(24225*(k*(m*(p*q))))) :
    4800000 < k*(m*(p*q)) := by
  let d := k*(m*(p*q))
  let a := m*p*q
  let b := k*p*q
  let c := k*m*q
  let e := k*m*p
  have sum : d + (a+b+(c+e)) ≤ (k+1)*((m+1)*((p+1)*(q+1))) := by
    unfold d a b c e
    nlinarith
  have mid := lt_of_le_of_lt (Nat.mul_le_mul_left 44640 sum) defi
  have top : 44640*(a+b+(c+e)) < 3810*d := by change _ < 2*(24225*d) at mid;omega
  have pair (x y : ℕ) : 4*(x*y) ≤ (x+y)^2 := by
    have h : 2*x*y ≤ x^2+y^2 := by exact two_mul_le_add_sq x y
    linarith
  have gm : 256*d^3 ≤ (a+b+(c+e))^4 := by
    have h := Nat.mul_le_mul_left 16 (Nat.mul_le_mul (pair a b) (pair c e))
    rw [show 16*(4*(a*b)*(4*(c*e))) = 256*d^3 by unfold a b c e d;ring] at h
    apply h.trans
    rw [show 16*((a+b)^2*(c+e)^2) = (4*((a+b)*(c+e)))^2 by ring,
      show (a+b+(c+e))^4 = ((a+b+(c+e))^2)^2 by ring]
    exact Nat.pow_le_pow_left (pair _ _) _
  have h := Nat.pow_lt_pow_left top (by decide : (4 : ℕ) ≠ 0)
  rw [mul_pow,mul_pow,show d^4 = d*d^3 by ring,← mul_assoc (3810^4)] at h
  have lt := lt_of_le_of_lt (Nat.mul_le_mul_left (44640^4) gm) h
  rw [← mul_assoc] at lt
  have := Nat.lt_of_mul_lt_mul_right lt
  change 4800000 < d; omega


private lemma power_bound {p a k m : ℕ} (hp : 0 < p) (mp : 0 < m)
    (small : m ≤ 1441875442) (dv : p^a ∣ m) (lim : 1441875442 < p^k) : a < k := by
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hp h).trans ((Nat.le_of_dvd mp dv).trans small))) lim

private lemma prefix_bounds {a b c k f m e p t q u r v : ℕ}
    (cut : 31 ≤ k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : B*valu a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21) :
    a < 14 ∧ b < 8 ∧ c < 8 ∧ f ≤ 7 ∧ e ≤ 7 ∧ t ≤ 7 ∧ u ≤ 7 ∧ v ≤ 7 := by
  have mp : 0 < valu a b c := by unfold valu; positivity
  have kf := cut.trans (Nat.le_self_pow hf.ne' k)
  have ml := cut.trans km.le
  have me := ml.trans (Nat.le_self_pow he.ne' _)
  have pt : 31 ≤ p^t := le_trans (by omega : 31 ≤ p) (Nat.le_self_pow ht.ne' _)
  have qu : 31 ≤ q^u := le_trans (by omega : 31 ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : 31 ≤ r^v := le_trans (by omega : 31 ≤ r) (Nat.le_self_pow hv.ne' _)
  have sz := (Nat.mul_le_mul_left (B*valu a b c)
    (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
  have small : valu a b c ≤ 1441875442 := by unfold B at sz;omega
  have fs : f ≤ 7 := by
    by_contra! h
    have lo : 31^8 ≤ k^f := (Nat.pow_le_pow_left cut 8).trans (Nat.pow_le_pow_right (by omega : 0 < k) h)
    have no := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (Nat.mul_le_mul lo (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
    exact absurd no (by decide)
  have es : e ≤ 7 := by
    by_contra! h
    have lo : 31^8 ≤ m^e := (Nat.pow_le_pow_left ml 8).trans (Nat.pow_le_pow_right (by omega : 0 < m) h)
    have no := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (Nat.mul_le_mul kf (Nat.mul_le_mul lo (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
    exact absurd no (by decide)
  have ts : t ≤ 7 := by
    by_contra! h
    have lo : 31^8 ≤ p^t := (Nat.pow_le_pow_left (by omega : 31 ≤ p) 8).trans (Nat.pow_le_pow_right (by omega : 0 < p) h)
    have no := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul lo (Nat.mul_le_mul qu rv))))).trans_lt size
    exact absurd no (by decide)
  have us : u ≤ 7 := by
    by_contra! h
    have lo : 31^8 ≤ q^u := (Nat.pow_le_pow_left (by omega : 31 ≤ q) 8).trans (Nat.pow_le_pow_right (by omega : 0 < q) h)
    have no := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul lo rv))))).trans_lt size
    exact absurd no (by decide)
  have vs : v ≤ 7 := by
    by_contra! h
    have lo : 31^8 ≤ r^v := (Nat.pow_le_pow_left (by omega : 31 ≤ r) 8).trans (Nat.pow_le_pow_right (by omega : 0 < r) h)
    have no := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu lo))))).trans_lt size
    exact absurd no (by decide)
  exact ⟨power_bound (by decide : 0 < 5) mp small
    (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) (by decide),
    power_bound (by decide : 0 < 17) mp small
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by decide),
    power_bound (by decide : 0 < 19) mp small (dvd_mul_left _ _) (by decide),fs,es,ts,us,vs⟩


private lemma sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hg := geom_sum_mul_of_one_le hp1 (e + 1)
  rw [← sigma_one_apply_prime_pow hp] at hg
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    have hpos : 0 < p ^ (e + 1) := Nat.pow_pos hp.pos
    omega
  have hh : p ^ e ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp]
    exact Finset.single_le_sum (f := fun k : ℕ => p ^ k) (fun _ _ => Nat.zero_le _) (by simp)
  have hmul := Nat.mul_le_mul_right (p - a) hh
  have hp' : p - 1 = (a - 1) + (p - a) := by omega
  have hpa : p = a + (p - a) := by omega
  rw [hp', Nat.mul_add, pow_succ] at hx
  have hsplit : p ^ e * p = p ^ e * a + p ^ e * (p - a) := by
    calc p ^ e * p = p ^ e * (a + (p - a)) := congrArg (p ^ e * ·) hpa
      _ = _ := Nat.mul_add ..
  omega

private lemma bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private lemma sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powerSum p e * p + 1

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.sum_mul, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp only [pow_zero, pow_succ]

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]
private lemma upper_five {m z S s : ℕ} (deficit : S < 2*(B*m))
    (ratio : s * (30*(30*(30*(30*30)))) ≤ z*(31*(31*(31*(31*31))))) :
    S*s - 2*(B*m*z) ≤ T*(m*z) := by
  have h := bound_mul (show S*1 ≤ m*(2*B) by rw [mul_one, mul_comm m, mul_assoc]; exact deficit.le) ratio
  rw [mul_assoc B m z]
  unfold B T at *
  norm_num at h
  omega

private lemma tiny {n : ℕ} (dvd : B ∣ n) (pos : 0 < n)
    (ha : n.Abundant) (h : sigma 1 n - 2*n = 6) :
    n.Pseudoperfect := by
  have sub := properDivisors_mono dvd pos
  apply pp_of_sum ha
  refine ⟨{1,5}, ?_, ?_⟩
  · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
      (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
  · rw [h];decide

private lemma excess_mem {n s : ℕ} (ab : 2*n < s) (sm : 4 ∣ s) (no : Odd n)
    (lo : ¬15 ≤ s - 2*n) (low : s - 2*n ≠ 6) : s - 2*n ∈ ([2,10,14] : List ℕ) := by
  obtain ⟨w,hw⟩ := no
  simp; omega


private def multiplier (J S E : ℕ) : ℕ :=
  let g := Nat.gcd (2*J) S
  let modulus := S/g
  if E % g != 0 then modulus else
    (Nat.gcdA (2*J/g) modulus % (modulus : ℤ)).toNat

private def quick (J S E : ℕ) : Bool :=
  let w := multiplier J S E
  let a := w*(2*J)%S
  let b := w*E%S
  decide (0 < b ∧ a*(10^21/J)+b < S)

private lemma quick_ok {J S E s z : ℕ} (ok : quick J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) : False := by
  let w := multiplier J S E
  unfold quick at ok
  dsimp only at ok
  obtain ⟨lo, hi⟩ := of_decide_eq_true ok
  have hz : z ≤ 10^21 / J := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact bound.le)
  have reduced : (w*(2*J) % S * z + w*E % S) % S = 0 := by
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  have hs := lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left (w*(2*J)%S) hz) (w*E%S)) hi
  rw [Nat.mod_eq_of_lt hs] at reduced
  exact Nat.ne_of_gt (Nat.add_pos_right _ lo) reduced


private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma tail_bounds {J S E q r u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r) (ql : 11 ≤ q)
    (eq : S * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*J*(q^u*r^v)+E)
    (defq : S*(q+1) < 2*J*q) :
    S/(2*J-S) < q ∧ q ≤ (21*S)/(10*(2*J-S))+1 := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have lo : S < D*q := by rw [← de, Nat.add_mul, Nat.mul_add] at defq;omega
  refine ⟨(Nat.div_lt_iff_lt_mul dp).mpr (by rw [mul_comm];exact lo), ?_⟩
  have hh := bound_mul (sigma_bound q u q qp qp.one_lt.le le_rfl)
    (sigma_bound r v q rp qp.one_lt.le qr.le)
  have t := Nat.mul_le_mul_left S hh
  rw [← mul_assoc, eq, Nat.add_mul] at t
  have pos : 0 < (q-1)*(q-1) := Nat.mul_pos (by have := qp.one_lt;omega) (by have := qp.one_lt;omega)
  have lt : 2*J*(q^u*r^v)*((q-1)*(q-1)) < S*(q^u*r^v*(q*q)) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos Epos pos)) t
  rw [mul_right_comm (2*J), mul_comm _ (q^u*r^v), mul_left_comm S] at lt
  have bound := Nat.lt_of_mul_lt_mul_left lt
  let z := q-1
  have zp : 1 ≤ z := by unfold z;have := qp.one_lt;omega
  have hzz : D*(z*z) < S*(2*z+1) := by
    have qeq : q = z+1 := (Nat.sub_add_cancel qp.one_lt.le).symm
    change 2*J*(z*z) < S*(q*q) at bound
    rw [← de, qeq] at bound
    linarith only [bound]
  have zbound : 10*D*z ≤ 21*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h zp
    have zl : 10 ≤ z := by unfold z;omega
    have h4 := Nat.mul_le_mul_left S (show 10*(2*z+1) ≤ 21*z by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (21*S)/(10*D) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) dp)).mpr (by rwa [mul_comm])
  exact le_trans (show q ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)

private def checkLast (J S E Q : ℕ) : Bool :=
  let lo := max (Q+1) ((S-E)/(2*J-S))
  let hi := 2*J/(2*J-S)
  (List.range' lo (hi+1-lo)).all fun r =>
    (List.range' 1 7).all fun v => S*powerSum r v != 2*J*r^v+E

private lemma checkLast_ok {J S E Q r v : ℕ} (Epos : 0 < E) (defi : S < 2*J)
    (rp : r.Prime) (qr : Q < r) (hv : 0 < v) (vs : v ≤ 7)
    (eq : S*sigma 1 (r^v) = 2*J*r^v+E) (ok : checkLast J S E Q) : False := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have pos := pow_pos rp.pos v
  have hi : r ≤ 2*J/D := by
    have h := Nat.mul_le_mul_left S (sigma_bound r v r rp rp.one_lt.le le_rfl)
    rw [← mul_assoc,eq,Nat.add_mul] at h
    have lt := lt_of_lt_of_le (Nat.lt_add_of_pos_right
      (Nat.mul_pos Epos (by have := rp.one_lt;omega : 0 < r-1))) h
    rw [mul_right_comm (2*J), mul_comm _ (r^v), mul_left_comm S] at lt
    have bound := Nat.lt_of_mul_lt_mul_left lt
    have he : 2*J*(r-1) + 2*J = 2*J*r := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel rp.one_lt.le]
    apply (Nat.le_div_iff_mul_le dp).mpr
    rw [← de] at he bound ⊢
    linarith only [he,bound]
  have lo : (S-E)/D ≤ r := by
    have hs := geom_sum_mul_of_one_le rp.one_lt.le (v+1)
    rw [← sigma_one_apply_prime_pow rp,pow_succ] at hs
    have geom : sigma 1 (r^v) * (r-1) + 1 = r^v*r := by
      have := Nat.mul_pos pos rp.pos
      omega
    have base : r^v+1 ≤ sigma 1 (r^v) := by
      rw [sigma_one_apply_prime_pow rp,Finset.sum_range_succ]
      have h : (1 : ℕ) ≤ ∑ k ∈ Finset.range v, r^k := by
        exact le_trans (by simp : 1 ≤ r^0) (Finset.single_le_sum (f := fun k => r^k)
          (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hv))
      omega
    have add : (r-1)+1 = r := Nat.sub_add_cancel rp.one_lt.le
    have hh : (r+1)*r^v ≤ r*sigma 1 (r^v) := by
      have hs : sigma 1 (r^v) * (r-1)+sigma 1 (r^v) = sigma 1 (r^v)*r := by
        rw [← Nat.mul_succ,Nat.succ_eq_add_one,add]
      linarith only [hs,geom,base]
    have h := Nat.mul_le_mul_left S hh
    rw [mul_left_comm S r,eq] at h
    have bound : S*r^v ≤ (r*D+E)*r^v := by
      rw [← de] at h
      linarith only [h,Nat.mul_le_mul_right E (Nat.le_self_pow hv.ne' r)]
    have h₆ := Nat.le_of_mul_le_mul_right bound pos
    exact le_trans (Nat.div_le_div_right (by omega : S-E ≤ r*D)) (by rw [Nat.mul_div_cancel _ dp])
  have mem : r ∈ List.range' (max (Q+1) ((S-E)/D)) (2*J/D+1-max (Q+1) ((S-E)/D)) := by
    rw [List.mem_range']
    refine ⟨r-max (Q+1) ((S-E)/D),by omega,?_⟩
    simp only [one_mul]
    omega
  have vm : v ∈ List.range' 1 7 := by
    rw [List.mem_range']; exact ⟨v-1,by omega,by omega⟩
  have chk := List.all_eq_true.mp (List.all_eq_true.mp ok r mem) v vm
  rw [powerSum_eq_sigma rp] at eq
  exact (bne_iff_ne.mp chk) eq

private def rejectTail (J S E R : ℕ) : Bool :=
  let lo := max R (S/(2*J-S)+1)
  let hi := (21*S)/(10*(2*J-S))+1
  quick J S E || (List.range' lo (hi+1-lo)).all fun q =>
    Nat.gcd q 30030 != 1 || (List.range' 1 7).all fun u =>
      let n := J*q^u
      let s := S*powerSum q u
      decide (10^21 ≤ n*q ∨ 2*n ≤ s) || checkLast n s E q
private lemma tail_contradiction {J S E R q r u v : ℕ} (cut : R ≤ q) (large : 32 < R)
    (jp : 0 < J) (sj : sigma 1 J = S)
    (Epos : 0 < E) (defi : S < 2*J) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r) (hu : 0 < u) (hv : 0 < v) (cq : q.Coprime J)
    (size : J*(q^u*r^v) < 10^21)
    (us : u ≤ 7) (vs : v ≤ 7)
    (deficient : ∀ w ∈ (J*(q^u*r^v)).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*J*(q^u*r^v)+E)
    (ok : rejectTail J S E R) : False := by
  have less : q < q^u*r^v := lt_of_le_of_lt (Nat.le_self_pow hu.ne' _)
    (lt_mul_of_one_lt_right (pow_pos qp.pos _) (Nat.one_lt_pow hv.ne' rp.one_lt))
  have defq := deficient_sigma_lt (deficient (J*q) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left J (dvd_mul_of_dvd_left (dvd_pow_self _ hu.ne') _),
      Nat.mul_lt_mul_of_pos_left less jp⟩))
  have qsum : sigma 1 q = q+1 := by
    have hs := powerSum_eq_sigma qp 1
    simpa only [pow_one, powerSum, one_mul] using hs
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm, qsum, sj, ← mul_assoc 2] at defq
  obtain ⟨lo,hi⟩ := tail_bounds Epos defi qp rp qr (by omega) eq defq
  have cf : q.Coprime 30030 := by
    have h : q.Coprime 2 ∧ q.Coprime 3 ∧ q.Coprime 5 ∧ q.Coprime 7 ∧
        q.Coprime 11 ∧ q.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes qp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  unfold rejectTail at ok
  dsimp only at ok
  simp only [Bool.or_eq_true] at ok
  rcases ok with short|full
  · exact quick_ok short jp size eq
  have mem : q ∈ List.range' (max R (S/(2*J-S)+1))
      ((21*S)/(10*(2*J-S))+1+1-max R (S/(2*J-S)+1)) := by
    rw [List.mem_range']
    refine ⟨q-max R (S/(2*J-S)+1), by omega, ?_⟩
    simp only [one_mul]
    omega
  have op := List.all_eq_true.mp full q mem
  simp only [cf.gcd_eq_one, bne_self_eq_false, Bool.false_or] at op
  have um : u ∈ List.range' 1 7 := by
    rw [List.mem_range']; exact ⟨u-1,by omega,by omega⟩
  have term := List.all_eq_true.mp op u um
  have sjq : sigma 1 (J*q^u) = S * powerSum q u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cq.symm.pow_right _),sj,powerSum_eq_sigma qp]
  have jqp : 0 < J*q^u := Nat.mul_pos jp (pow_pos qp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma qp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have d := deficient_sigma_lt (deficient (J*q^u) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jqp (Nat.one_lt_pow hv.ne' rp.one_lt)⟩))
  rw [sjq] at d
  have nsmall : J*q^u*q < 10^21 :=
    (Nat.mul_le_mul_left _ (qr.le.trans (Nat.le_self_pow hv.ne' _))).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or] at term
  exact checkLast_ok Epos d rp qr hv vs eq term

private lemma bound_three {J S E p q r t u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 32 < p) (pq : p < q) (qr : q < r)
    (eq : S * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) = 2*J*(p^t*(q^u*r^v))+E)
    (defp : S*(p+1) < 2*J*p) :
    S/(2*J-S) < p ∧ p ≤ (31*S)/(10*(2*J-S))+1 := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have lo : S < D*p := by rw [← de, Nat.add_mul, Nat.mul_add] at defp;omega
  refine ⟨(Nat.div_lt_iff_lt_mul dp).mpr (by rw [mul_comm];exact lo), ?_⟩
  have hh := bound_mul (sigma_bound p t p pp pp.one_lt.le le_rfl)
    (bound_mul (sigma_bound q u p qp pp.one_lt.le pq.le)
      (sigma_bound r v p rp pp.one_lt.le (pq.trans qr).le))
  have h := Nat.mul_le_mul_left S hh
  rw [← mul_assoc, eq, Nat.add_mul] at h
  let z := p-1
  have zp : 1 ≤ z := by unfold z;have := pp.one_lt;omega
  have lt : 2*J*(p^t*(q^u*r^v))*(z*(z*z)) < S*(p^t*(q^u*r^v)*(p*(p*p))) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos Epos (by positivity : 0 < z*(z*z)))) h
  rw [mul_right_comm (2*J), mul_comm _ (p^t*(q^u*r^v)), mul_left_comm S] at lt
  have bound := Nat.lt_of_mul_lt_mul_left lt
  have hzz : D*(z*(z*z)) < S*(3*(z*z)+3*z+1) := by
    have peq : p = z+1 := (Nat.sub_add_cancel pp.one_lt.le).symm
    rw [← de, peq] at bound
    linarith only [bound]
  have zbound : 10*D*z ≤ 31*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos zp zp)
    have zl : 32 ≤ z := by unfold z;omega
    have zz : 32*z ≤ z*z := Nat.mul_le_mul_right _ zl
    have h4 := Nat.mul_le_mul_left S (show 10*(3*(z*z)+3*z+1) ≤ 31*(z*z) by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (31*S)/(10*D) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) dp)).mpr (by rwa [mul_comm])
  exact le_trans (show p ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)
private def checkFirst (J S E R : ℕ) : Bool :=
  let lo := max R (S/(2*J-S)+1)
  let hi := (31*S)/(10*(2*J-S))+1
  (List.range' lo (hi+1-lo)).all fun p =>
    Nat.gcd p 30030 != 1 || (List.range' 1 7).all fun e =>
      let n := J*p^e
      let s := S*powerSum p e
      decide (10^21 ≤ n*p*p ∨ 2*n ≤ s) ||
        rejectTail n s E (p+2)

private lemma rejectFirst_ok {J S E R p q r t u v : ℕ}
    (jp : 0 < J) (sj : sigma 1 J = S)
    (Epos : 0 < E) (defi : S < 2*J) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 32 < R) (ple : R ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (cp : p.Coprime J) (cq : q.Coprime J)
    (size : J*(p^t*(q^u*r^v)) < 10^21)
    (deficient : ∀ w ∈ (J*(p^t*(q^u*r^v))).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) = 2*J*(p^t*(q^u*r^v))+E)
    (ok : checkFirst J S E R) (ts : t ≤ 7) (us : u ≤ 7) (vs : v ≤ 7) : False := by
  have qp' : p ≤ q^u := le_trans (by omega : p ≤ q) (Nat.le_self_pow hu.ne' _)
  have rp' : p ≤ r^v := le_trans (by omega : p ≤ r) (Nat.le_self_pow hv.ne' _)
  have qrp : 1 < q^u*r^v := lt_of_lt_of_le pp.one_lt
    (le_trans qp' (Nat.le_mul_of_pos_right _ (pow_pos rp.pos _)))
  have less : p < p^t*(q^u*r^v) := lt_of_le_of_lt (Nat.le_self_pow ht.ne' _)
    (lt_mul_of_one_lt_right (pow_pos pp.pos _) qrp)
  have defp := deficient_sigma_lt (deficient (J*p) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left J (dvd_mul_of_dvd_left (dvd_pow_self _ ht.ne') _),
      Nat.mul_lt_mul_of_pos_left less jp⟩))
  have psum : sigma 1 p = p+1 := by
    have hs := powerSum_eq_sigma pp 1
    simpa only [pow_one, powerSum, one_mul] using hs
  rw [isMultiplicative_sigma.map_mul_of_coprime cp.symm, psum, sj, ← mul_assoc 2] at defp
  obtain ⟨lo,hi⟩ := bound_three Epos defi pp qp rp (by omega) (by omega) qr eq defp
  have cf : p.Coprime 30030 := by
    have h : p.Coprime 2 ∧ p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 7 ∧
        p.Coprime 11 ∧ p.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes pp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  unfold checkFirst at ok
  dsimp only at ok
  have mem : p ∈ List.range' (max R (S/(2*J-S)+1))
      ((31*S)/(10*(2*J-S))+1+1-max R (S/(2*J-S)+1)) := by
    rw [List.mem_range']
    refine ⟨p-max R (S/(2*J-S)+1), by omega, ?_⟩
    simp only [one_mul]
    omega
  have op := List.all_eq_true.mp ok p mem
  simp only [cf.gcd_eq_one, bne_self_eq_false, Bool.false_or] at op
  have tm : t ∈ List.range' 1 7 := by
    rw [List.mem_range'];exact ⟨t-1, by omega, by omega⟩
  have term := List.all_eq_true.mp op t tm
  have sjp : sigma 1 (J*p^t) = S * powerSum p t := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right _),sj,powerSum_eq_sigma pp]
  have jpp : 0 < J*p^t := Nat.mul_pos jp (pow_pos pp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma pp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have d := deficient_sigma_lt (deficient (J*p^t) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jpp qrp⟩))
  rw [sjp] at d
  have nsmall : J*p^t*p*p < 10^21 := by
    rw [mul_assoc (J*p^t)]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul qp' rp')).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or] at term
  exact tail_contradiction pq (by omega) jpp sjp Epos d qp rp qr hu hv
    (cq.mul_right (((Nat.coprime_primes qp pp).mpr (by omega)).pow_right _))
    size us vs deficient eq term
private lemma bound_four {J S E m e p q r t u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 31 ≤ m) (mm : m < p) (pq : p < q) (qr : q < r)
    (eq : S * (sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))) =
        2*J*(m^e*(p^t*(q^u*r^v)))+E) : m ≤ (43*S)/(10*(2*J-S))+1 := by
  let D := 2*J-S
  have dp : 0 < D := Nat.sub_pos_of_lt defi
  have de : S + D = 2*J := Nat.add_sub_of_le defi.le
  have hh := bound_mul (sigma_bound m e m mp mp.one_lt.le le_rfl)
    (bound_mul (sigma_bound p t m pp mp.one_lt.le mm.le)
      (bound_mul (sigma_bound q u m qp mp.one_lt.le (mm.trans pq).le)
        (sigma_bound r v m rp mp.one_lt.le (mm.trans (pq.trans qr)).le)))
  have h := Nat.mul_le_mul_left S hh
  rw [← mul_assoc, eq, Nat.add_mul] at h
  let z := m-1
  have zp : 1 ≤ z := by unfold z;omega
  have lt : 2*J*(m^e*(p^t*(q^u*r^v)))*(z*(z*(z*z))) < S*(m^e*(p^t*(q^u*r^v))*(m*(m*(m*m)))) :=
    lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.mul_pos Epos (by positivity : 0 < z*(z*(z*z))))) h
  rw [mul_right_comm (2*J), mul_comm _ (m^e*(p^t*(q^u*r^v))), mul_left_comm S] at lt
  have bound := Nat.lt_of_mul_lt_mul_left lt
  have hzz : D*(z*(z*(z*z))) < S*(4*(z*(z*z))+6*(z*z)+4*z+1) := by
    have meq : m = z+1 := (Nat.sub_add_cancel mp.one_lt.le).symm
    rw [← de, meq] at bound
    linarith only [bound]
  have zbound : 10*D*z ≤ 43*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h (Nat.mul_pos zp (Nat.mul_pos zp zp))
    have zl : 30 ≤ z := by unfold z;omega
    have zz : 30*z ≤ z*z := Nat.mul_le_mul_right _ zl
    have zzz : 30*(z*z) ≤ z*(z*z) := Nat.mul_le_mul_right _ zl
    have h4 := Nat.mul_le_mul_left S (show 10*(4*(z*(z*z))+6*(z*z)+4*z+1) ≤ 43*(z*(z*z)) by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (43*S)/(10*D) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) dp)).mpr (by rwa [mul_comm])
  exact le_trans (show m ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)

private def checkFour (J S E R : ℕ) : Bool :=
  (List.range' R ((43*S)/(10*(2*J-S))+2-R)).all fun m =>
    Nat.gcd m 30030 != 1 || (List.range' 1 7).all fun e =>
      let n := J*m^e
      let s := S*powerSum m e
      decide (10^21 ≤ n*m^3 ∨ 2*n ≤ s) ||
        (quick n s E || checkFirst n s E (m+2))

private lemma checkFour_ok {J S m e p q r t u v E R : ℕ}
    (jp : 0 < J) (sj : sigma 1 J = S) (defi : S < 2*J)
    (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (rl : R ≤ m) (cut : 31 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (cm : m.Coprime J) (cp : p.Coprime J) (cq : q.Coprime J)
    (size : J*(m^e*(p^t*(q^u*r^v))) < 10^21)
    (deficient : ∀ w ∈ (J*(m^e*(p^t*(q^u*r^v)))).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))) =
        2*J*(m^e*(p^t*(q^u*r^v)))+E)
    (ok : checkFour J S E R) (es : e ≤ 7) (ts : t ≤ 7)
    (us : u ≤ 7) (vs : v ≤ 7) (Epos : 0 < E) : False := by
  have pt : m ≤ p^t := le_trans (by omega : m ≤ p) (Nat.le_self_pow ht.ne' _)
  have qu : m ≤ q^u := le_trans (by omega : m ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : m ≤ r^v := le_trans (by omega : m ≤ r) (Nat.le_self_pow hv.ne' _)
  have hi := bound_four (by omega) defi mp pp qp rp cut (by omega) (by omega) qr eq
  have cf : m.Coprime 30030 := by
    have h : m.Coprime 2 ∧ m.Coprime 3 ∧ m.Coprime 5 ∧ m.Coprime 7 ∧
        m.Coprime 11 ∧ m.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes mp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  unfold checkFour at ok
  have mem : m ∈ List.range' R ((43*S)/(10*(2*J-S))+2-R) := by
    rw [List.mem_range']; exact ⟨m-R, by omega, by omega⟩
  have op := List.all_eq_true.mp ok m mem
  simp only [cf.gcd_eq_one,bne_self_eq_false,Bool.false_or] at op
  have em : e ∈ List.range' 1 7 := by
    rw [List.mem_range']; exact ⟨e-1, by omega, by omega⟩
  have term := List.all_eq_true.mp op e em
  have sjm : sigma 1 (J*m^e) = S * powerSum m e := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (cm.symm.pow_right _),sj,powerSum_eq_sigma mp]
  have jmp : 0 < J*m^e := Nat.mul_pos jp (pow_pos mp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma mp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have zbig : 1 < p^t*(q^u*r^v) := lt_of_lt_of_le (Nat.one_lt_pow ht.ne' pp.one_lt)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _)))
  have d := deficient_sigma_lt (deficient (J*m^e) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jmp zbig⟩))
  rw [sjm] at d
  have nsmall : J*m^e*m^3 < 10^21 := by
    rw [show m^3 = m*(m*m) by ring]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or,Bool.or_eq_true] at term
  rcases term with short|full
  · exact quick_ok short jmp size eq
  · exact rejectFirst_ok jmp sjm (by omega) d pp qp rp (by omega) mm pq qr ht hu hv
      (cp.mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right _))
      (cq.mul_right (((Nat.coprime_primes qp mp).mpr (by omega)).pow_right _))
      size deficient eq full ts us vs


private def checkFive (J S : ℕ) : Bool :=
  decide (10^21 ≤ J*31^5 ∨ 2*J ≤ S) ||
  (List.range' 31 14).all fun k =>
    Nat.gcd k 30030 != 1 || (List.range' 1 7).all fun f =>
      let n := J*k^f
      let s := S*powerSum k f
      decide (10^21 ≤ n*k^4 ∨ 2*n ≤ s) ||
        ([2,10,14] : List ℕ).all fun E => quick n s E || checkFour n s E (k+2)

private lemma checkFive_ok {J S k f m e p q r t u v E : ℕ}
    (jp : 0 < J) (sj : sigma 1 J = S) (defi : S < 2*J)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 31 ≤ k) (ks : k ≤ 44) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (ck : k.Coprime J) (cm : m.Coprime J) (cp : p.Coprime J) (cq : q.Coprime J)
    (size : J*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21)
    (deficient : ∀ w ∈ (J*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) =
        2*J*(k^f*(m^e*(p^t*(q^u*r^v))))+E)
    (ok : checkFive J S) (fs : f ≤ 7) (es : e ≤ 7) (ts : t ≤ 7)
    (us : u ≤ 7) (vs : v ≤ 7) (exc : E ∈ ([2,10,14] : List ℕ)) : False := by
  have kf := Nat.le_self_pow hf.ne' k
  have me : k ≤ m^e := le_trans (by omega : k ≤ m) (Nat.le_self_pow he.ne' _)
  have pt : k ≤ p^t := le_trans (by omega : k ≤ p) (Nat.le_self_pow ht.ne' _)
  have qu : k ≤ q^u := le_trans (by omega : k ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : k ≤ r^v := le_trans (by omega : k ≤ r) (Nat.le_self_pow hv.ne' _)
  have small : J*31^5 < 10^21 := (Nat.mul_le_mul_left _ (Nat.mul_le_mul (cut.trans kf)
    (Nat.mul_le_mul (cut.trans me) (Nat.mul_le_mul (cut.trans pt)
      (Nat.mul_le_mul (cut.trans qu) (cut.trans rv)))))).trans_lt size
  have Epos : 0 < E := by simp at exc; omega
  have cf : k.Coprime 30030 := by
    have h : k.Coprime 2 ∧ k.Coprime 3 ∧ k.Coprime 5 ∧ k.Coprime 7 ∧
        k.Coprime 11 ∧ k.Coprime 13 := by
      repeat' first | constructor | exact (Nat.coprime_primes kp (by decide)).mpr (by omega)
    obtain ⟨h2,h3,h5,h7,h11,h13⟩ := h
    exact ((((h2.mul_right h3).mul_right h5).mul_right h7).mul_right h11).mul_right h13
  simp only [checkFive,not_le_of_gt small,not_le_of_gt defi,or_self,decide_false,Bool.false_or] at ok
  have mem : k ∈ List.range' 31 14 := by
    rw [List.mem_range']; exact ⟨k-31, by omega, by omega⟩
  have op := List.all_eq_true.mp ok k mem
  simp only [cf.gcd_eq_one,bne_self_eq_false,Bool.false_or] at op
  have fm : f ∈ List.range' 1 7 := by
    rw [List.mem_range']; exact ⟨f-1, by omega, by omega⟩
  have term := List.all_eq_true.mp op f fm
  have sjk : sigma 1 (J*k^f) = S * powerSum k f := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (ck.symm.pow_right _),sj,powerSum_eq_sigma kp]
  have jkp : 0 < J*k^f := Nat.mul_pos jp (pow_pos kp.pos _)
  rw [← mul_assoc J] at size deficient
  rw [← mul_assoc S,powerSum_eq_sigma kp,← mul_assoc (2*J),mul_assoc 2 J] at eq
  have zbig : 1 < m^e*(p^t*(q^u*r^v)) := lt_of_lt_of_le (Nat.one_lt_pow he.ne' mp.one_lt)
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos pp.pos _) (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _))))
  have d := deficient_sigma_lt (deficient (J*k^f) (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jkp zbig⟩))
  rw [sjk] at d
  have nsmall : J*k^f*k^4 < 10^21 := by
    rw [show k^4 = k*(k*(k*k)) by ring]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv)))).trans_lt size
  simp only [not_le_of_gt nsmall,not_le_of_gt d,or_self,decide_false,Bool.false_or] at term
  have test : quick (J*k^f) (S*powerSum k f) E || checkFour (J*k^f) (S*powerSum k f) E (k+2) := by
    exact List.all_eq_true.mp term E exc
  simp only [Bool.or_eq_true] at test
  rcases test with short|full
  · exact quick_ok short jkp size eq
  · exact checkFour_ok jkp sjk d mp pp qp rp km (by omega) mm pq qr he ht hu hv
      (cm.mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right _))
      (cp.mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right _))
      (cq.mul_right (((Nat.coprime_primes qp kp).mpr (by omega)).pow_right _))
      size deficient eq full es ts us vs Epos


private def prefixN (a b c : ℕ) : ℕ := B * valu a b c
private def prefixS (a b c : ℕ) : ℕ :=
  4*powerSum 5 (a+2)*powerSum 17 (b+1)*powerSum 19 (c+1)
private lemma small_factors (a b c : ℕ) {p : ℕ} (hp : p.Prime) (large : 19 < p) :
    p.Coprime (prefixN a b c) := by
  have h : p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 17 ∧ p.Coprime 19 := by
    repeat' first | constructor | exact (Nat.coprime_primes hp (by decide)).mpr (by omega)
  obtain ⟨h3,h5,h17,h19⟩ := h
  have fixed : p.Coprime B :=
    ((h3.mul_right (h5.pow_right 2)).mul_right h17).mul_right h19
  exact fixed.mul_right (((h5.pow_right a).mul_right (h17.pow_right b)).mul_right (h19.pow_right c))

private lemma sigma_prefix (a b c : ℕ) :
    sigma 1 (prefixN a b c) = prefixS a b c := by
  let l : List (ℕ × ℕ) := [(3,1),(5,a+2),(17,b+1),(19,c+1)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    decide
  have eq := sigma_list l pr pw
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),
    powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma (by decide : Nat.Prime 17),
    powerSum_eq_sigma (by decide : Nat.Prime 19)] at eq
  have prod : prefixN a b c =
      3^1 * (5^(a+2) * (17^(b+1) * 19^(c+1))) := by
    unfold prefixN B valu;ring
  rw [prod, eq]
  change 4 * (_ * _) = _
  unfold prefixS
  ring

private lemma sigma_prime5 {a b c k f m e p q r t u v : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 31 ≤ k) (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r) :
    sigma 1 (prefixN a b c * (k^f*(m^e*(p^t*(q^u*r^v))))) =
      prefixS a b c * (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) := by
  have ck := small_factors a b c kp (by omega)
  have cm := small_factors a b c mp (by omega)
  have cp := small_factors a b c pp (by omega)
  have cq := small_factors a b c qp (by omega)
  have cr := small_factors a b c rp (by omega)
  have hkm := ((Nat.coprime_primes kp mp).mpr km.ne).pow_right e
  have hkp := ((Nat.coprime_primes kp pp).mpr (km.trans mm).ne).pow_right t
  have hkq := ((Nat.coprime_primes kp qp).mpr (km.trans (mm.trans pq)).ne).pow_right u
  have hkr := ((Nat.coprime_primes kp rp).mpr (km.trans (mm.trans (pq.trans qr))).ne).pow_right v
  have hmp := ((Nat.coprime_primes mp pp).mpr mm.ne).pow_right t
  have hmq := ((Nat.coprime_primes mp qp).mpr (mm.trans pq).ne).pow_right u
  have hmr := ((Nat.coprime_primes mp rp).mpr (mm.trans (pq.trans qr)).ne).pow_right v
  have hpq := ((Nat.coprime_primes pp qp).mpr pq.ne).pow_right u
  have hpr := ((Nat.coprime_primes pp rp).mpr (pq.trans qr).ne).pow_right v
  have hqr := ((Nat.coprime_primes qp rp).mpr qr.ne).pow_right v
  rw [isMultiplicative_sigma.map_mul_of_coprime ((ck.symm.pow_right f).mul_right
      ((cm.symm.pow_right e).mul_right
      ((cp.symm.pow_right t).mul_right ((cq.symm.pow_right u).mul_right (cr.symm.pow_right v))))),sigma_prefix,
    isMultiplicative_sigma.map_mul_of_coprime ((hkm.mul_right (hkp.mul_right (hkq.mul_right hkr))).pow_left f),
    isMultiplicative_sigma.map_mul_of_coprime ((hmp.mul_right (hmq.mul_right hmr)).pow_left e),
    isMultiplicative_sigma.map_mul_of_coprime ((hpq.mul_right hpr).pow_left t),
    isMultiplicative_sigma.map_mul_of_coprime (hqr.pow_left u)]


private lemma coverage (a b c f e t u v : ℕ) {k m p q r : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (g1 : k+2 ≤ m) (g2 : m+2 ≤ p) (g3 : p+2 ≤ q) (qr : q < r)
    (ck : k.Coprime (B*valu a b c))
    (cm : m.Coprime (B*valu a b c)) (cp : p.Coprime (B*valu a b c))
    (cq : q.Coprime (B*valu a b c)) (cr : r.Coprime (B*valu a b c))
    (cut : 31 ≤ k) (ks : k ≤ 1200) (hf : 0 < f)
    (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (deficient : ∀ d ∈ (B*valu a b c*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors, d.Deficient)
    (size : B*valu a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21) :
    Covered (B*valu a b c*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors 15
      (T * (valu a b c * (k^f*(m^e*(p^t*(q^u*r^v)))))) := by
  have vp : 0 < valu a b c := by unfold valu; positivity
  have kf := Nat.le_self_pow hf.ne' k
  have me := Nat.le_self_pow he.ne' m
  have pt := Nat.le_self_pow ht.ne' p
  have qu := Nat.le_self_pow hu.ne' q
  have rv := Nat.le_self_pow hv.ne' r
  have small := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B vp)
    (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
  have ml : 33 ≤ m := by omega
  have pl : 35 ≤ p := by omega
  have ql : 37 ≤ q := by omega
  have km : k < m := by omega
  have mm : m < p := by omega
  have pq : p < q := by omega
  have ms : m ≤ 6500 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left B (Nat.mul_le_mul cut (Nat.mul_le_mul h.le
      (Nat.mul_le_mul (h.trans mm).le (Nat.mul_le_mul (h.trans (mm.trans pq)).le
        (h.trans (mm.trans (pq.trans qr))).le))))).trans_lt small
    exact absurd no (by decide)
  have ps : p ≤ 36000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left B (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul h.le (Nat.mul_le_mul (h.trans pq).le (h.trans (pq.trans qr)).le))))).trans_lt small
    exact absurd no (by decide)
  have qs : q ≤ 1200000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left B (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul pl (Nat.mul_le_mul h.le (h.trans qr).le))))).trans_lt small
    exact absurd no (by decide)
  have low : 4800000 < k*(m*(p*q)) := by
    let d := B*(k*(m*(p*q)))
    have dp : 0 < d := by unfold d B;positivity
    have dr : d*r ≤ B*valu a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) := by
      unfold d; simp only [mul_assoc]
      simpa only [mul_assoc] using Nat.mul_le_mul (Nat.le_mul_of_pos_right B vp)
        (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))
    have dn : d ∣ B*valu a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) :=
      Nat.mul_dvd_mul (dvd_mul_right _ _) (Nat.mul_dvd_mul (dvd_pow_self _ hf.ne')
        (Nat.mul_dvd_mul (dvd_pow_self _ he.ne') (Nat.mul_dvd_mul (dvd_pow_self _ ht.ne')
          (dvd_mul_of_dvd_left (dvd_pow_self _ hu.ne') _))))
    have de := deficient_sigma_lt (deficient d (Nat.mem_properDivisors.mpr
      ⟨dn,lt_of_lt_of_le (lt_mul_of_one_lt_right dp rp.one_lt) dr⟩))
    have sd := sigma_prime5 (a := 0) (b := 0) (c := 0) (f := 1) (e := 1)
      (t := 1) (u := 1) (v := 0) kp mp pp qp rp cut km mm pq qr
    rw [show prefixN 0 0 0 = B by decide, show prefixS 0 0 0 = 44640 by decide,
      powerSum_eq_sigma kp, powerSum_eq_sigma mp, powerSum_eq_sigma pp, powerSum_eq_sigma qp,
      powerSum_eq_sigma rp] at sd
    simp only [pow_one, pow_zero, mul_one, powerSum, one_mul] at sd
    unfold d at de
    rw [sd] at de
    exact product_lower de
  have rs : r ≤ 8600000000 := by
    rw [← mul_assoc p, ← mul_assoc m, ← mul_assoc k] at small
    have := Nat.mul_le_mul_right r low.le; unfold B at small; omega
  have h0 : Covered (B*1).properDivisors 15 (T*1) := by simpa using covered_base
  have h1 := grow (by positivity) (by decide) res5 (by decide) h0 a
  have h2 := grow (by positivity) (by decide) res17 (by decide) h1 b
  have h3 := grow (by positivity) (by decide) res19 (by decide) h2 c
  rw [one_mul] at h3
  have pos : 0 < B*valu a b c := Nat.mul_pos (by decide) vp
  have lo : T ≤ T*valu a b c := Nat.le_mul_of_pos_right _ vp
  have h4 := cover_mul_fresh_pow pos kp.pos (by decide : 1 ≤ 15)
    (kp.coprime_iff_not_dvd.mp ck) h3 (by unfold T valu at *;omega) f
  have lo0 := Nat.mul_le_mul lo (cut.trans kf)
  have pos0 := Nat.mul_pos pos (pow_pos kp.pos f)
  have mk := cm.mul_right (((Nat.coprime_primes mp kp).mpr km.ne').pow_right f)
  have pk := cp.mul_right (((Nat.coprime_primes pp kp).mpr (km.trans mm).ne').pow_right f)
  have qk := cq.mul_right (((Nat.coprime_primes qp kp).mpr (km.trans (mm.trans pq)).ne').pow_right f)
  have rk := cr.mul_right (((Nat.coprime_primes rp kp).mpr (km.trans (mm.trans (pq.trans qr))).ne').pow_right f)
  have h5 := cover_mul_fresh_pow pos0 mp.pos (by decide : 1 ≤ 15)
    (mp.coprime_iff_not_dvd.mp mk) h4 (by unfold T valu at *;omega) e
  have lo1 := Nat.mul_le_mul lo0 (ml.trans me)
  have pm := pk.mul_right (((Nat.coprime_primes pp mp).mpr mm.ne').pow_right e)
  have pos1 := Nat.mul_pos pos0 (pow_pos mp.pos e)
  have h6 := cover_mul_fresh_pow pos1 pp.pos (by decide : 1 ≤ 15)
    (pp.coprime_iff_not_dvd.mp pm) h5 (by unfold T valu at *;omega) t
  have lo2 := Nat.mul_le_mul lo1 (pl.trans pt)
  have qm := qk.mul_right (((Nat.coprime_primes qp mp).mpr (mm.trans pq).ne').pow_right e)
  have qt := qm.mul_right (((Nat.coprime_primes qp pp).mpr pq.ne').pow_right t)
  have pos2 := Nat.mul_pos pos1 (pow_pos pp.pos t)
  have h7 := cover_mul_fresh_pow pos2 qp.pos (by decide : 1 ≤ 15)
    (qp.coprime_iff_not_dvd.mp qt) h6 (by unfold T valu at *;omega) u
  have lo3 := Nat.mul_le_mul lo (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt qu)))
  have rm := rk.mul_right (((Nat.coprime_primes rp mp).mpr (mm.trans (pq.trans qr)).ne').pow_right e)
  have rt := rm.mul_right (((Nat.coprime_primes rp pp).mpr (pq.trans qr).ne').pow_right t)
  have ru := rt.mul_right (((Nat.coprime_primes rp qp).mpr qr.ne').pow_right u)
  have bm : B ≤ B*valu a b c*k^f*m^e*p^t*q^u :=
    (((Nat.le_mul_of_pos_right B vp).trans (Nat.le_mul_of_pos_right _ (pow_pos kp.pos f))).trans
      (Nat.le_mul_of_pos_right _ (pow_pos mp.pos e))).trans
      ((Nat.le_mul_of_pos_right _ (pow_pos pp.pos t)).trans (Nat.le_mul_of_pos_right _ (pow_pos qp.pos u)))
  have div5 : 5 ∣ B*valu a b c*k^f*m^e*p^t*q^u := by
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide : 5 ∣ B) _) _) _) _) _
  have step : 11*r+15 ≤ T*valu a b c*k^f*m^e*p^t*q^u := by
    simp only [mul_assoc] at lo3 ⊢
    unfold T at *;omega
  have h8 := cover_last (lt_of_lt_of_le (by decide : 5 < B) bm) div5 (by omega : 5 < r)
    (rp.coprime_iff_not_dvd.mp ru) h7 step v
  simpa only [valu,mul_assoc] using h8

private def branchTest (a b c : ℕ) : Bool := checkFive (prefixN a b c) (prefixS a b c)

set_option maxHeartbeats 950000 in
private theorem certify (a b c : ℕ) {k f m e p q r t u v : ℕ}
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 31 ≤ k) (ks : k ≤ 44) (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : prefixN a b c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21)
    (hw : (prefixN a b c*(k^f*(m^e*(p^t*(q^u*r^v))))).Weird)
    (deficient : ∀ w ∈ (prefixN a b c*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors, w.Deficient)
    (ok : ∀ x : Fin 14, ∀ y z : Fin 8, branchTest x.val y.val z.val) : False := by
  let J := prefixN a b c
  let V := k^f*(m^e*(p^t*(q^u*r^v)))
  let n := J*V
  have jp : 0 < J := by unfold J prefixN B valu;positivity
  have Vbig : 1 < V := by
    have he' := Nat.one_lt_pow hf.ne' kp.one_lt
    exact lt_of_lt_of_le he' (Nat.le_mul_of_pos_right _
       (Nat.mul_pos (pow_pos mp.pos _) (Nat.mul_pos (pow_pos pp.pos _)
         (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _)))))
  have np : 0 < n := Nat.mul_pos jp (by omega : 0 < V)
  have sj := sigma_prefix a b c
  have se : sigma 1 n = prefixS a b c *
      (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) :=
    sigma_prime5 kp mp pp qp rp cut (by omega) (by omega) (by omega) qr
  have defj := deficient_sigma_lt (deficient J (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right J V,lt_mul_of_one_lt_right jp Vbig⟩))
  unfold J at defj
  rw [sj] at defj
  have ck := small_factors a b c kp (by omega)
  have cm := small_factors a b c mp (by omega)
  have cp := small_factors a b c pp (by omega)
  have cq := small_factors a b c qp (by omega)
  have cr := small_factors a b c rp (by omega)
  have ab : 2*n < sigma 1 n := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  have dvd : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let E := sigma 1 n - 2*n
  have Epos : 0 < E := Nat.sub_pos_of_lt ab
  have eq : sigma 1 n = 2*J*V+E := by
    rw [mul_assoc 2]; exact (Nat.add_sub_of_le ab.le).symm
  rw [se] at eq
  by_cases lo : 15 ≤ sigma 1 n - 2*n
  · have ratio := bound_mul (sigma_bound k f 31 kp (by decide) cut)
      (bound_mul (sigma_bound m e 31 mp (by decide) (by omega))
        (bound_mul (sigma_bound p t 31 pp (by decide) (by omega))
          (bound_mul (sigma_bound q u 31 qp (by decide) (by omega))
            (sigma_bound r v 31 rp (by decide) (by omega)))))
    have hi := upper_five (m := valu a b c) defj ratio
    rw [se] at lo
    apply hw.2
    apply pp_of_sum hw.1
    change ∃ z ⊆ n.properDivisors, ∑ d ∈ z, d = sigma 1 n - 2*n
    rw [se]
    exact coverage a b c f e t u v kp mp pp qp rp km mm pq qr
      ck cm cp cq cr cut (by omega) hf he ht hu hv deficient size _ lo hi
  have sm : 4 ∣ sigma 1 n := by
    rw [se]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  have no : Odd n := by
    have om := mp.odd_of_ne_two (by omega)
    have op := pp.odd_of_ne_two (by omega)
    have oq := qp.odd_of_ne_two (by omega)
    have or' := rp.odd_of_ne_two (by omega)
    have ok' := kp.odd_of_ne_two (by omega)
    have oj : Odd J := (by decide : Odd B).mul
       ((((by decide : Odd 5).pow).mul (by decide : Odd 17).pow).mul (by decide : Odd 19).pow)
    exact oj.mul (ok'.pow.mul (om.pow.mul (op.pow.mul (oq.pow.mul or'.pow))))
  by_cases low : sigma 1 n - 2*n = 6
  · exact hw.2 (tiny dvd np hw.1 low)
  have exc : E ∈ ([2,10,14] : List ℕ) := excess_mem ab sm no lo low
  obtain ⟨ha,hb,hc,fs,es,ts,us,vs⟩ := prefix_bounds (a := a) (b := b) (c := c)
    cut (by omega) (by omega) (by omega) qr hf he ht hu hv size
  exact checkFive_ok jp sj defj kp mp pp qp rp cut ks km mm pq qr hf he ht hu hv ck cm cp cq size deficient eq
    (ok ⟨_,ha⟩ ⟨_,hb⟩ ⟨_,hc⟩) fs es ts us vs exc

set_option maxHeartbeats 0 in
set_option maxRecDepth 16384 in
private lemma all_checks : ∀ x : Fin 14, ∀ y z : Fin 8, branchTest x.val y.val z.val := by
  decide +kernel

end WeirdNine25

open WeirdNine25 in
set_option maxHeartbeats 950000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  intro closes assumptions xs ys hs ordered
  obtain ⟨single, next29, _, high, _⟩ := assumptions
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(k,f),(m,e),(p,t),(q,u),(r,v)] =>
    have tail := ht.2.2.2.2.2
    obtain ⟨large,gt,kp,odd,hf,gapK,_,mp,_,he,gapM,_,pp,_,htp,gap,_,qp,_,hu,gap',_,rp,_,hv,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h17 hs =>
    cases hs with | cons h19 hs =>
    cases hs
    change Nat.Prime k at kp
    have g29 : 29 ≤ k := by
      by_contra! h
      interval_cases k <;> revert kp <;> decide
    obtain ⟨_,hp3,_,he3⟩ := h3
    obtain ⟨prime5,hp5,he5,_⟩ := h5
    have h17' := h17
    have h19' := h19
    obtain ⟨_,hp17,he17,_⟩ := h17
    obtain ⟨_,hp19,he19,_⟩ := h19
    have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : 1 ≤ w.2) : ∃ e, w = (p,e+1) :=
      ⟨w.2-1, Prod.ext hw.symm (by dsimp; omega)⟩
    have one (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : (true : Bool) = true → 1 = w.2) : w = (p,1) :=
      Prod.ext hw.symm (he rfl).symm
    cases one _ hp3 he3

    have two (z : ℕ × ℕ) (hp : 5 = z.1) (he : 2 ≤ z.2) : ∃ w, z = (5,w+2) :=
      ⟨z.2-2,Prod.ext hp.symm (by dsimp;omega)⟩
    have split5 (z : ℕ × ℕ) (he : 1 ≤ z.2) : 1 = z.2 ∨ 2 ≤ z.2 := by omega
    rcases split5 _ he5 with h | h
    · refine single _ [(k,f),(m,e),(p,t),(q,u),(r,v)] ⟨?_,?_,rfl⟩ ordered
      · exact .cons (by decide) (.cons ⟨prime5,hp5,he5,fun _ => h⟩ (.cons h17' (.cons h19' .nil)))
      · exact ⟨g29,gt,kp,odd,hf,tail⟩
    obtain ⟨a,rfl⟩ := two _ hp5 h
    obtain ⟨x,rfl⟩ := pe _ hp17 he17
    obtain ⟨y,rfl⟩ := pe _ hp19 he19
    have prefix_ok : List.Forall₂ (fun (s : ℕ × ℕ × Bool) (x : ℕ × ℕ) =>
        x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2))
        [(3,1,true),(5,2,false),(17,1,false),(19,1,false)]
        [(3,1),(5,a+2),(17,x+1),(19,y+1)] := by
      exact .cons (by decide) (.cons ⟨by dsimp; decide,rfl,by dsimp;omega,by simp⟩
        (.cons ⟨by dsimp; decide,rfl,by dsimp;omega,by simp⟩ (.cons ⟨by dsimp; decide,rfl,by dsimp;omega,by simp⟩ .nil)))
    by_cases big : 45 ≤ k
    · exact high _ [(k,f),(m,e),(p,t),(q,u),(r,v)]
        ⟨prefix_ok,⟨big,gt,kp,odd,hf,tail⟩,rfl⟩ ordered
    by_cases eq : k = 29
    · subst k
      refine next29 [(3,1),(5,a+2),(17,x+1),(19,y+1),(29,f)] [(m,e),(p,t),(q,u),(r,v)]
        ⟨?_,tail,rfl⟩ ordered
      exact .cons (by decide) (.cons ⟨by dsimp; decide,rfl,by dsimp;omega,by simp⟩
        (.cons ⟨by dsimp; decide,rfl,by dsimp;omega,by simp⟩ (.cons ⟨by dsimp; decide,rfl,by dsimp;omega,by simp⟩
          (.cons ⟨by dsimp; decide,rfl,hf,by simp⟩ .nil))))
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have prod : 3^1 * (5^(a+2) * (17^(x+1) * (19^(y+1) *
        (k^f*(m^e*(p^t*(q^u*r^v))))))) =
        prefixN a x y * (k^f*(m^e*(p^t*(q^u*r^v)))) := by unfold prefixN B valu; ring
    rw [prod]
    intro bound weird deficient
    have cut : 31 ≤ k := by
      by_contra! h
      have : k = 30 := by omega
      subst k;exact absurd kp (by decide)
    exact certify a x y kp mp pp qp rp cut (by omega) gapK gapM gap (by omega) hf he htp hu hv
      bound weird deficient all_checks
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | [_,_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl

