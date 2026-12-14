import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H3_R1
import Mathlib

-- Credit: @para1lel
/-
# Four further primes after 3⁹, 7, 23, 29 and 31

The proper divisors of 3³·7·23·29 realize every sum in [19,104318]. Lift
this interval through the remaining prime powers and bound σ by a
product of geometric series to control its upper endpoint.

Since σ(3⁹) is even, only four possible small excesses remain
to exclude, namely 2, 6, 14 and 18. For a prefix J with σ(J) = S and remaining
product z, the congruence S ∣ 2Jz + E is incompatible with Jz < 10²¹
after including 31 and at most two of the remaining primes.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/

namespace NineThreeTwentyThreeTwentyNineThirtyOne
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

private abbrev B : ℕ := 126063
private abbrev T : ℕ := 104318

private lemma covered_base : Covered B.properDivisors 19 T :=
  checkDivSet_sound (specs := [(3,3),(7,1),(23,1),(29,1)])
    (prefLen := 10) (targetSum := 104337) (by decide +kernel)

private lemma res3 : Residues B 3 100 :=
  checkResidues_sound (ds := [1,7]) (by decide +kernel)

private lemma res7 : Residues B 7 100 :=
  checkResidues_sound (ds := [1,3,9]) (by decide +kernel)

private lemma res23 : Residues B 23 100 :=
  checkResidues_sound (ds := [1,3,7,9,21,27]) (by decide +kernel)

private lemma res29 : Residues B 29 100 :=
  checkResidues_sound (ds := [1,3,7,9,21,23,27]) (by decide +kernel)

private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*19 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 19 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 19 (T*(X*p^e)) := by
  have pos : 0 < B*X := Nat.mul_pos (by decide) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right B X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e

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


private def candidates (limit : ℕ) : List ℕ :=
  (List.range' 29 (limit-29)).filter fun x => Nat.gcd x (Nat.factorial 28) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (10^21 ≤ J*limit*limit^d) && (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^6*p^d) && (List.range' 1 5).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def fixedN (a b h : ℕ) : ℕ := B * (3^6 * 7^a * 23^b * 29^h)
private def fixedS (a b h : ℕ) : ℕ := 29524 * (powerSum 7 (a+1) * (powerSum 23 (b+1) * powerSum 29 (h+1)))

private def checkPrefix (J S E : ℕ) : Bool :=
  quick J S E || (List.range' 1 5).all fun i =>
    let n := J*31^i
    let s := S*powerSum 31 i
    decide (10^21 ≤ n*31^4) || quick n s E || scan n s 33 3 871 fun r t v =>
      quick r t E || scan r t v 2 2705 fun w z _ => quick w z E

private def branchTest (a b h E : ℕ) : Bool :=
  decide (10^21 ≤ fixedN a b h * 29^5) || checkPrefix (fixedN a b h) (fixedS a b h) E

private abbrev Verified : Prop :=
  ∀ a : Fin 7, ∀ b : Fin 5, ∀ h : Fin 5, ∀ E ∈ [2,6,14,18], branchTest a.val b.val h.val E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 29 ≤ p) (lo : low ≤ p)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  rw [scan,Bool.and_eq_true,decide_eq_true_eq] at test
  have pu := Nat.le_self_pow he.ne' p
  have ub : p < limit := by
    by_contra! h
    exact (not_le_of_gt sz) (test.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left J (h.trans pu))
      (Nat.pow_le_pow_left h d)))
  have cop : p.Coprime (Nat.factorial 28) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-29, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test.2 p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 6 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 5 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)

private lemma fixed_ratio (a b h : ℕ) :
    fixedS a b h * (19683 * (6 * (22 * 28))) ≤ fixedN a b h * (29524 * (7 * (23 * 29))) := by
  have bound := bound_mul (show 29524*19683 ≤ 19683*29524 by decide)
    (bound_mul (sigma_bound 7 (a+1) 7 (by decide) (by decide) (by decide))
      (bound_mul (sigma_bound 23 (b+1) 23 (by decide) (by decide) (by decide))
        (sigma_bound 29 (h+1) 29 (by decide) (by decide) (by decide))))
  rw [powerSum_eq_sigma (by decide : Nat.Prime 7),powerSum_eq_sigma (by decide : Nat.Prime 23),
    powerSum_eq_sigma (by decide : Nat.Prime 29)] at bound
  have hn : 19683 * (7^(a+1) * (23^(b+1) * 29^(h+1))) = fixedN a b h := by unfold fixedN B;ring
  rw [hn] at bound
  exact bound

private lemma sigma_total {a b h x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t))))) = fixedS a b h * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := by
  let l : List (ℕ × ℕ) := [(3,9),(7,a+1),(23,b+1),(29,h+1),(x,i),(g,c),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,xp,gp,kp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 7),
    powerSum_eq_sigma (by decide : Nat.Prime 23),powerSum_eq_sigma (by decide : Nat.Prime 29)] at eq
  have hn : fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t)))) = 3^9*(7^(a+1)*(23^(b+1)*(29^(h+1)*(x^i*(g^c*(k^f*(m^e*p^t))))))) := by
    unfold fixedN B;ring
  rw [hn, eq]
  change 29524 * (powerSum 7 (a+1) * (powerSum 23 (b+1) * (powerSum 29 (h+1) * _))) = _
  unfold fixedS;ac_rfl

private lemma excess_upper {a b h x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    fixedS a b h * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) - 2*(fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t))))) ≤ T*((3^6 * 7^a * 23^b * 29^h)*(x^i*(g^c*(k^f*(m^e*p^t))))) := by
  have bound := bound_mul (fixed_ratio a b h)
    (bound_mul (sigma_bound x i 29 xp (by omega) (by omega))
      (bound_mul (sigma_bound g c 29 gp (by omega) (by omega))
      (bound_mul (sigma_bound k f 29 kp (by omega) (by omega))
      (bound_mul (sigma_bound m e 29 mp (by omega) (by omega))
      (sigma_bound p t 29 pp (by omega) (by omega))))))
  unfold fixedN B at *
  rw [mul_assoc 126063] at bound ⊢
  unfold T
  norm_num at bound ⊢
  omega

private lemma base_lower (a b h : ℕ) : 91899927 ≤ fixedN a b h := by
  have ha : 1 ≤ 7^a := by apply Nat.succ_le_of_lt; positivity
  have hb : 1 ≤ 23^b := by apply Nat.succ_le_of_lt; positivity
  have hc : 1 ≤ 29^h := by apply Nat.succ_le_of_lt; positivity
  exact Nat.mul_le_mul_left B (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (3^6) ha) hb) hc)

private lemma not_in_base (a b h p : ℕ) (pp : p.Prime) (hp : 29 < p) : p.Coprime (fixedN a b h) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ 29) : p.Coprime q :=
    pp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt (hq.trans_lt hp) (Nat.le_of_dvd pos h))
  have c₃ := f 3 (by decide) (by decide)
  have c₇ := f 7 (by decide) (by decide)
  have c₂₃ := f 23 (by decide) (by decide)
  have c₂₉ := f 29 (by decide) (by decide)
  have base : p.Coprime B := (((c₃.pow_right 3).mul_right c₇).mul_right c₂₃).mul_right c₂₉
  exact base.mul_right ((((c₃.pow_right 6).mul_right (c₇.pow_right a)).mul_right (c₂₃.pow_right b)).mul_right (c₂₉.pow_right h))

set_option maxHeartbeats 1200000 in
private lemma coverage {a b h x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) :
    Covered (fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t))))).properDivisors 19 (T*((3^6 * 7^a * 23^b * 29^h)*(x^i*(g^c*(k^f*(m^e*p^t)))))) := by
  have base := base_lower a b h
  have L0 : 29 ≤ x^i := (show 29 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 29 ≤ g^c := (show 29 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 29 ≤ k^f := (show 29 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 29 ≤ m^e := (show 29 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 29 ≤ p^t := (show 29 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have C0 : Covered (fixedN a b h).properDivisors 19 (T*((3^6 * 7^a * 23^b * 29^h))) := by
    have c₃ := grow (X:=1) (by decide) (by decide) res3 (by decide) (by simpa using covered_base) 6
    have c₇ := grow (by positivity) (by decide) res7 (by decide) c₃ a
    have c₂₃ := grow (by positivity) (by decide) res23 (by decide) c₇ b
    have c₂₉ := grow (by positivity) (by decide) res29 (by decide) c₂₃ h
    simpa only [one_mul,fixedN] using c₂₉
  have P0 : 0 < fixedN a b h := by omega
  have V0 : 1 ≤ (3^6 * 7^a * 23^b * 29^h) := by apply Nat.succ_le_of_lt; positivity
  have ub0 : x ≤ 1728 := by
    by_contra! h
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul ((show 1729 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)) (Nat.mul_le_mul ((show 1729 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 1729 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 1729 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 1729 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have D0 := (not_in_base a b h x xp (by omega))
  have C1 := cover_mul_fresh_pow P0 xp.pos (by decide : 1 ≤ 19)
    (xp.coprime_iff_not_dvd.mp D0) C0 (by unfold T; omega) i
  have P1 := Nat.mul_pos P0 (pow_pos xp.pos i)
  have V1 := Nat.mul_le_mul V0 L0
  have ub1 : g ≤ 4401 := by
    by_contra! h
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul ((show 4402 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 4402 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 4402 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 4402 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have D1 := ((not_in_base a b h g gp (by omega)).mul_right
      (((Nat.coprime_primes gp xp).mpr (by omega)).pow_right i))
  have C2 := cover_mul_fresh_pow P1 gp.pos (by decide : 1 ≤ 19)
    (gp.coprime_iff_not_dvd.mp D1) C1 (by unfold T; simp only [mul_assoc] at V1 ⊢;omega) c
  have P2 := Nat.mul_pos P1 (pow_pos gp.pos c)
  have V2 := Nat.mul_le_mul V1 L1
  have ub2 : k ≤ 20915 := by
    by_contra! h
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul ((show 20916 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 20916 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 20916 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have D2 := (((not_in_base a b h k kp (by omega)).mul_right
      (((Nat.coprime_primes kp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c))
  have C3 := cover_mul_fresh_pow P2 kp.pos (by decide : 1 ≤ 19)
    (kp.coprime_iff_not_dvd.mp D2) C2 (by unfold T; simp only [mul_assoc] at V2 ⊢;omega) f
  have P3 := Nat.mul_pos P2 (pow_pos kp.pos f)
  have V3 := Nat.mul_le_mul V2 L2
  have ub3 : m ≤ 472400 := by
    by_contra! h
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul ((show 472401 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 472401 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have D3 := ((((not_in_base a b h m mp (by omega)).mul_right
      (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f))
  have C4 := cover_mul_fresh_pow P3 mp.pos (by decide : 1 ≤ 19)
    (mp.coprime_iff_not_dvd.mp D3) C3 (by unfold T; simp only [mul_assoc] at V3 ⊢;omega) e
  have P4 := Nat.mul_pos P3 (pow_pos mp.pos e)
  have V4 := Nat.mul_le_mul V3 L3
  have ub4 : p ≤ 23500000 := by
    by_contra! h
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 ((show 23500001 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have D4 := (((((not_in_base a b h p pp (by omega)).mul_right
      (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right
      (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e))
  have C5 := cover_mul_fresh_pow P4 pp.pos (by decide : 1 ≤ 19)
    (pp.coprime_iff_not_dvd.mp D4) C4 (by unfold T; simp only [mul_assoc] at V4 ⊢;omega) t
  simpa only [mul_assoc] using C5

private def divisors : List ℕ := [1,3,7,9]

private lemma small_sum (E : ℕ) (sm : E < 19) (mod2 : E%2 = 0) (left : E ∉ [2,6,14,18]) :
    ∃ t ⊆ B.properDivisors, ∑ d ∈ t, d = E := by
  have test : ∀ e : Fin 19, e.val % 2 = 0 → e.val ∉ [2,6,14,18] →
      (subsetMask divisors).testBit e.val = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup (by decide : strictlyInc divisors = true))
    (test ⟨E,sm⟩ mod2 left)
  refine ⟨t,?_,hs⟩
  intro d hd
  have valid : ∀ v ∈ divisors, B % v = 0 ∧ v < B := by decide
  have dv := valid d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero dv.1,dv.2⟩

private lemma exponents {a b h : ℕ} (bound : fixedN a b h * 29^5 < 10^21) :
    a < 7 ∧ b < 5 ∧ h < 5 := by
  unfold fixedN at bound
  have small : 7^a * 23^b * 29^h < 809729 := by
    rw [mul_assoc (3^6),mul_assoc (3^6)] at bound
    unfold B at bound
    omega
  have ha : 0 < 7^a := by positivity
  have hb : 0 < 23^b := by positivity
  have hh : 0 < 29^h := by positivity
  have m := (Nat.le_mul_of_pos_right _ hh).trans_lt small
  have c := (Nat.le_mul_of_pos_left _ (Nat.mul_pos ha hb)).trans_lt small
  have x := (Nat.le_mul_of_pos_right _ hb).trans_lt m
  have y := (Nat.le_mul_of_pos_left _ ha).trans_lt m
  refine ⟨?_,?_,?_⟩
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 7) bad
    omega
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 23) bad
    omega
  · by_contra! bad
    have := Nat.pow_le_pow_right (by decide : 0 < 29) bad
    omega

set_option maxHeartbeats 1700000 in
private lemma scan_excludes {a b h x g k m p i c f e t E : ℕ} (xe : x = 31)
    (xp : x.Prime) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (ml : k+2 ≤ m) (he : 0 < e)
    (pl : m+2 ≤ p) (ht : 0 < t)
    (size : fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (ok : Verified) (ex : E ∈ [2,6,14,18])
    (eq : fixedS a b h * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) = 2*(fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t))))) + E) : False := by
  have L0 : 29 ≤ x^i := (show 29 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 29 ≤ g^c := (show 29 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 29 ≤ k^f := (show 29 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 29 ≤ m^e := (show 29 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 29 ≤ p^t := (show 29 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have sz0 := (Nat.mul_le_mul_left (fixedN a b h) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt size
  obtain ⟨a0,b0,h0⟩ := exponents sz0
  have test0 := ok ⟨a,a0⟩ ⟨b,b0⟩ ⟨h,h0⟩ E ex
  simp only [branchTest,checkPrefix,Bool.or_eq_true,decide_eq_true_eq] at test0
  have test0 := test0.resolve_left (not_le_of_gt sz0)
  have test0 := test0.resolve_left (by
    intro quickTest
    apply quick_ok (s:=(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))))) quickTest (by have := base_lower a b h;omega) size
    simpa only [mul_assoc] using eq)
  have small1 : (fixedN a b h*x^i) * (g^c*(k^f*(m^e*p^t))) < 10^21 := by
    simpa only [mul_assoc] using size
  have size1 : (fixedN a b h*x^i)*x^4 < 10^21 := by
    have h := (Nat.mul_le_mul ((show x ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show x ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show x ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show x ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))
    have h' : x^4 ≤ (g^c*(k^f*(m^e*p^t))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small1
  have i6 : i < 6 := by
    by_contra! bad
    have upper := (Nat.mul_le_mul_right (x^4) (Nat.mul_le_mul (base_lower a b h)
      (Nat.pow_le_pow_right xp.pos bad))).trans_lt size1
    rw [xe] at upper
    exact absurd upper (by decide)
  have im : i ∈ List.range' 1 5 := by
    rw [List.mem_range']; exact ⟨i-1, by omega, by omega⟩
  have test1 := List.all_eq_true.mp test0 i im
  simp only [Bool.or_eq_true,decide_eq_true_eq,← xe,← powerSum_eq_sigma xp] at test1
  have test1 := (or_assoc.mp test1).resolve_left (not_le_of_gt size1)
  have jp1 : 0 < (fixedN a b h*x^i) := by
    unfold fixedN B
    have := xp.pos
    positivity
  have hq1 : quick (fixedN a b h*x^i) (fixedS a b h*sigma 1 (x^i)) E ≠ true := by
    intro h
    apply quick_ok (s:=(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) h jp1 small1
    simpa only [mul_assoc] using eq
  have test1 := test1.resolve_left hq1
  have small2 : (fixedN a b h*x^i*g^c) * (k^f*(m^e*p^t)) < 10^21 := by
    simpa only [mul_assoc] using size
  have size2 : (fixedN a b h*x^i*g^c)*g^3 < 10^21 := by
    have h := (Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))
    have h' : g^3 ≤ (k^f*(m^e*p^t)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small2
  have test2 := scan_ok test1 gp (by omega) (by omega) hc size2
  rw [Bool.or_eq_true] at test2
  have jp2 : 0 < (fixedN a b h*x^i*g^c) := by
    unfold fixedN B
    have := xp.pos
    have := gp.pos
    positivity
  have hq2 : quick (fixedN a b h*x^i*g^c) (fixedS a b h*sigma 1 (x^i)*sigma 1 (g^c)) E ≠ true := by
    intro h
    apply quick_ok (s:=(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) h jp2 small2
    simpa only [mul_assoc] using eq
  have test2 := test2.resolve_left hq2
  have small3 : (fixedN a b h*x^i*g^c*k^f) * (m^e*p^t) < 10^21 := by
    simpa only [mul_assoc] using size
  have size3 : (fixedN a b h*x^i*g^c*k^f)*k^2 < 10^21 := by
    have h := (Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h' : k^2 ≤ (m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small3
  have test3 := scan_ok test2 kp (by omega) kl hf size3
  apply quick_ok (s:=sigma 1 (m^e)*sigma 1 (p^t)) test3 (by
    have := base_lower a b h
    have := xp.pos
    have := gp.pos
    have := kp.pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos xp.pos _)) (pow_pos gp.pos _)) (pow_pos kp.pos _)) small3
  simpa only [mul_assoc] using eq

set_option maxHeartbeats 1100000 in
private lemma certify {a b h x g k m p i c f e t : ℕ} (xe : x = 31)
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (hw : (fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t))))).Weird)
    (ok : Verified) : False := by
  let n := fixedN a b h * (x^i*(g^c*(k^f*(m^e*p^t))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = fixedS a b h * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := sigma_total xp xl gp gl kp kl mp ml pp pl
  have cv := coverage xp xl hi gp gl hc kp kl hf mp ml he pp pl ht size
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ T*((3^6 * 7^a * 23^b * 29^h)*(x^i*(g^c*(k^f*(m^e*p^t))))) := by
    unfold E
    rw [eq]
    exact excess_upper xp xl gp gl kp kl mp ml pp pl
  by_cases L : 19 ≤ E
  · exact cv E L bound
  have dv : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have dv2 : 2 ∣ sigma 1 n := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 29524) _) _
  have mod2 : E%2 = 0 := by unfold E;omega
  have avoid : E ∉ [2,6,14,18] := by
    intro h
    apply scan_excludes xe xp hi gp gl hc kp kl hf ml he pl ht size ok h
    rw [← eq]
    change sigma 1 n = 2*n+E
    unfold E;omega
  obtain ⟨D,hD,hs⟩ := small_sum E (by omega) mod2 avoid
  exact ⟨D,Finset.Subset.trans hD (properDivisors_mono dv ha.pos),hs⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end NineThreeTwentyThreeTwentyNineThirtyOne

open NineThreeTwentyThreeTwentyNineThirtyOne

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H1_R2_H2_R1_H3_R1.H3
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
    ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
  intro closes xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(g,c),(k,f),(m,e),(p,t)] =>
    obtain ⟨gl,_,gp,_,hc,kl,_,kp,_,hf,ml,_,mp,_,he,pl,_,pp,_,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h7 hs =>
    cases hs with | cons h23 hs =>
    cases hs with | cons h29 hs =>
    cases hs with | cons h31 hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := pe _ h7.2.1 h7.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h23.2.1 h23.2.2.1
    obtain ⟨h,rfl⟩ := pe _ h29.2.1 h29.2.2.1
    obtain ⟨j,rfl⟩ := pe _ h31.2.1 h31.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^9*(7^(a+1)*(23^(b+1)*(29^(h+1)*(31^(j+1)*(g^c*(k^f*(m^e*p^t))))))) =
        fixedN a b h * (31^(j+1)*(g^c*(k^f*(m^e*p^t)))) := by unfold fixedN B;ring
    rw [pack]
    intro size weird _
    exact certify rfl (by decide) (by decide) (by omega) gp gl hc kp kl hf mp ml he pp pl ht size weird checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

