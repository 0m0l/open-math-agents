import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @para1lel
/-
# Six further primes after 3, 5², 11 and 17

Treat the three clauses uniformly, allowing the first new prime to be any
g ≥ 29. The proper divisors of 14025 give every sum from 14 through 12745.
Use short residue certificates to lift this interval to the extra powers
of 11 and 17. Ordering and size bound each new prime in terms of the
interval already obtained, so its powers preserve coverage as well.
Deficiency before the last five prime powers bounds the final excess.

The excess is 2 modulo 4. Below 14 we have 6 = 1+5, or the excess is 2
or 10, forcing the prefix divisor sum to be coprime to 3. For these two
cases, if J is a prefix with divisor sum S and z is the remaining product,
S divides 2Jz + E. A multiplier certifies that a positive representative
is less than S for all z ≤ 10^21/J. The finite check tries this after two
new prime powers and, where needed, after the third.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/


namespace SixFrom29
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

private abbrev B : ℕ := 14025
private abbrev T : ℕ := 12745

private def valu (a b g c : ℕ) : ℕ := 11^a * 17^b * g^c

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma covered_base : Covered B.properDivisors 14 T :=
  checkDivSet_sound (specs := [(3,1),(5,2),(11,1),(17,1)])
    (prefLen := 13) (targetSum := 12759) (by decide +kernel)

private lemma res11 : Residues B 11 100 :=
  checkResidues_sound (ds := [1,3,5,15]) (by decide +kernel)
private lemma res17 : Residues B 17 100 :=
  checkResidues_sound (ds := [1,3,5,11,15]) (by decide +kernel)
private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*14 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 14 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 14 (T*(X*p^e)) := by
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
private lemma upper_five {m z S s : ℕ} (deficit : S < 2*(B*m))
    (ratio : s * (30*(30*(30*(30*30)))) ≤ z*(31*(31*(31*(31*31))))) :
    S*s - 2*(B*m*z) ≤ T*(m*z) := by
  have h := bound_mul (show S*1 ≤ m*(2*B) by rw [mul_one, mul_comm m, mul_assoc]; exact deficit.le) ratio
  rw [mul_assoc B m z]
  unfold B T at *
  norm_num at h
  omega

private def prefixN (a b g c : ℕ) : ℕ := B * valu a b g c
private def prefixS (a b g c : ℕ) : ℕ :=
  124*powerSum 11 (a+1)*powerSum 17 (b+1)*powerSum g c
private lemma small_factors (a b g c : ℕ) (gp : g.Prime) (gl : 29 ≤ g) {p : ℕ} (hp : p.Prime) (large : g < p) :
    p.Coprime (prefixN a b g c) := by
  have h : p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 11 ∧ p.Coprime 17 ∧ p.Coprime g := by
    repeat' first | constructor | exact (Nat.coprime_primes hp (by first | assumption | decide)).mpr (by omega)
  obtain ⟨h3,h5,h11,h17,hg⟩ := h
  have fixed : p.Coprime B :=
    ((h3.mul_right (h5.pow_right 2)).mul_right h11).mul_right h17
  exact fixed.mul_right (((h11.pow_right a).mul_right (h17.pow_right b)).mul_right (hg.pow_right c))

private lemma sigma_prefix (a b g c : ℕ) (gp : g.Prime) (gl : 29 ≤ g) :
    sigma 1 (prefixN a b g c) = prefixS a b g c := by
  let l : List (ℕ × ℕ) := [(3,1),(5,2),(11,a+1),(17,b+1),(g,c)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,gp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),
    powerSum_eq_sigma (by decide : Nat.Prime 5),powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 17),
    powerSum_eq_sigma gp] at eq
  have prod : prefixN a b g c =
      3^1 * (5^2 * (11^(a+1) * (17^(b+1) * g^c))) := by
    unfold prefixN B valu;ring
  rw [prod, eq]
  change 4 * (31 * (_ * _)) = _
  unfold prefixS
  ring

private lemma sigma_prime5 {a b g c k f m e p q r t u v : ℕ}
    (gp : g.Prime) (gl : 29 ≤ g) (gk : g+2 ≤ k)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (km : k < m) (mm : m < p) (pq : p < q) (qr : q < r) :
    sigma 1 (prefixN a b g c * (k^f*(m^e*(p^t*(q^u*r^v))))) =
      prefixS a b g c * (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) := by
  have ck := small_factors a b g c gp gl kp (by omega)
  have cm := small_factors a b g c gp gl mp (by omega)
  have cp := small_factors a b g c gp gl pp (by omega)
  have cq := small_factors a b g c gp gl qp (by omega)
  have cr := small_factors a b g c gp gl rp (by omega)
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
      ((cp.symm.pow_right t).mul_right ((cq.symm.pow_right u).mul_right (cr.symm.pow_right v))))),sigma_prefix a b g c gp gl,
    isMultiplicative_sigma.map_mul_of_coprime ((hkm.mul_right (hkp.mul_right (hkq.mul_right hkr))).pow_left f),
    isMultiplicative_sigma.map_mul_of_coprime ((hmp.mul_right (hmq.mul_right hmr)).pow_left e),
    isMultiplicative_sigma.map_mul_of_coprime ((hpq.mul_right hpr).pow_left t),
    isMultiplicative_sigma.map_mul_of_coprime (hqr.pow_left u)]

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

private def candidates : List ℕ :=
  (List.range' 29 812).filter fun x => Nat.gcd x (Nat.factorial 28) == 1

private def scan (J S low d : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (10^21 ≤ J*841*841^d) && candidates.all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^7*p^d) && (List.range' 1 6).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def stage (n s low : ℕ) : Bool :=
  ([2,10] : List ℕ).all fun E => quick n s E ||
    scan n s low 3 fun u v _ => quick u v E

private def fixedN (a b : ℕ) : ℕ := B * (11^a * 17^b)
private def fixedS (a b : ℕ) : ℕ := 124 * powerSum 11 (a+1) * powerSum 17 (b+1)

private def branchTest (a b : ℕ) : Bool :=
  decide (3 ∣ fixedS a b) ||
    scan (fixedN a b) (fixedS a b) 29 5 fun J S k =>
      decide (3 ∣ S) || scan J S k 4 stage


private lemma scan_ok {J S low d p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d good = true) (hp : p.Prime) (bound : 29 ≤ p) (lo : low ≤ p)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  rw [scan,Bool.and_eq_true,decide_eq_true_eq] at test
  have pu := Nat.le_self_pow he.ne' p
  have ub : p < 841 := by
    by_contra! h
    exact (not_le_of_gt sz) (test.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left J (h.trans pu))
      (Nat.pow_le_pow_left h d)))
  have cop : p.Coprime (Nat.factorial 28) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-29, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test.2 p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 7 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 6 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)
private lemma coverage (a b g c f e t u v : ℕ) {k m p q r : ℕ}
    (gp : g.Prime) (gl : 29 ≤ g) (gs : g ≤ 643) (hc : 0 < c)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (g1 : k+2 ≤ m) (g2 : m+2 ≤ p) (g3 : p+2 ≤ q) (qr : q < r)
    (ck : k.Coprime (B*valu a b g c))
    (cm : m.Coprime (B*valu a b g c)) (cp : p.Coprime (B*valu a b g c))
    (cq : q.Coprime (B*valu a b g c)) (cr : r.Coprime (B*valu a b g c))
    (cut : 31 ≤ k) (ks : k ≤ 1197) (hf : 0 < f)
    (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : B*valu a b g c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21) :
    Covered (B*valu a b g c*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors 14
      (T * (valu a b g c * (k^f*(m^e*(p^t*(q^u*r^v)))))) := by
  have vp : 0 < valu a b g c := by unfold valu; positivity
  have gc : 29 ≤ g^c := gl.trans (Nat.le_self_pow hc.ne' g)
  have vp29 : 29 ≤ valu a b g c := gc.trans (Nat.le_mul_of_pos_left _ (by positivity))
  have kf := Nat.le_self_pow hf.ne' k
  have me := Nat.le_self_pow he.ne' m
  have pt := Nat.le_self_pow ht.ne' p
  have qu := Nat.le_self_pow hu.ne' q
  have rv := Nat.le_self_pow hv.ne' r
  have small := (Nat.mul_le_mul (Nat.mul_le_mul_left B vp29)
    (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
  have ml : 31 ≤ m := by omega
  have pl : 31 ≤ p := by omega
  have ql : 31 ≤ q := by omega
  have km : k < m := by omega
  have mm : m < p := by omega
  have pq : p < q := by omega
  have ms : m ≤ 6000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left (B*29) (Nat.mul_le_mul cut (Nat.mul_le_mul h.le
      (Nat.mul_le_mul (h.trans mm).le (Nat.mul_le_mul (h.trans (mm.trans pq)).le
        (h.trans (mm.trans (pq.trans qr))).le))))).trans_lt small
    exact absurd no (by decide)
  have ps : p ≤ 30000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left (B*29) (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul h.le (Nat.mul_le_mul (h.trans pq).le (h.trans (pq.trans qr)).le))))).trans_lt small
    exact absurd no (by decide)
  have qs : q ≤ 650000 := by
    by_contra! h
    have no := (Nat.mul_le_mul_left (B*29) (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul pl (Nat.mul_le_mul h.le (h.trans qr).le))))).trans_lt small
    exact absurd no (by decide)
  have rs : r ≤ 3500000000 := by
    have no := (Nat.mul_le_mul_left (B*29) (Nat.mul_le_mul cut (Nat.mul_le_mul ml
      (Nat.mul_le_mul pl (Nat.mul_le_mul_right r ql))))).trans_lt small
    unfold B at no;omega
  have h0 : Covered (B*1).properDivisors 14 (T*1) := by simpa using covered_base
  have h1 := grow (by positivity) (by decide) res11 (by decide) h0 a
  have h2 := grow (by positivity) (by decide) res17 (by decide) h1 b
  rw [one_mul] at h2
  have h3 : Covered (B*valu a b g c).properDivisors 14 (T*valu a b g c) := by
    have lo := Nat.le_mul_of_pos_right T (by positivity : 0 < 11^a * 17^b)
    have cop : g.Coprime 3 ∧ g.Coprime 5 ∧ g.Coprime 11 ∧ g.Coprime 17 := by
      repeat' first | constructor | exact (Nat.coprime_primes gp (by decide)).mpr (by omega)
    obtain ⟨h₃,h₅,h₁,h₇⟩ := cop
    have main : g.Coprime B := ((h₃.mul_right (h₅.pow_right 2)).mul_right h₁).mul_right h₇
    have all := main.mul_right ((h₁.pow_right a).mul_right (h₇.pow_right b))
    have cv := cover_mul_fresh_pow (by unfold B; positivity) gp.pos (by decide : 1 ≤ 14)
      (gp.coprime_iff_not_dvd.mp all) h2 (by unfold T at *; omega) c
    simpa only [valu,mul_assoc] using cv
  have pos : 0 < B*valu a b g c := Nat.mul_pos (by decide) vp
  have lo : T*29 ≤ T*valu a b g c := Nat.mul_le_mul_left T vp29
  have h4 := cover_mul_fresh_pow pos kp.pos (by decide : 1 ≤ 14)
    (kp.coprime_iff_not_dvd.mp ck) h3 (by unfold T valu at *;omega) f
  have lo0 := Nat.mul_le_mul lo (cut.trans kf)
  have pos0 := Nat.mul_pos pos (pow_pos kp.pos f)
  have mk := cm.mul_right (((Nat.coprime_primes mp kp).mpr km.ne').pow_right f)
  have pk := cp.mul_right (((Nat.coprime_primes pp kp).mpr (km.trans mm).ne').pow_right f)
  have qk := cq.mul_right (((Nat.coprime_primes qp kp).mpr (km.trans (mm.trans pq)).ne').pow_right f)
  have rk := cr.mul_right (((Nat.coprime_primes rp kp).mpr (km.trans (mm.trans (pq.trans qr))).ne').pow_right f)
  have h5 := cover_mul_fresh_pow pos0 mp.pos (by decide : 1 ≤ 14)
    (mp.coprime_iff_not_dvd.mp mk) h4 (by unfold T valu at *;omega) e
  have lo1 := Nat.mul_le_mul lo0 (ml.trans me)
  have pm := pk.mul_right (((Nat.coprime_primes pp mp).mpr mm.ne').pow_right e)
  have pos1 := Nat.mul_pos pos0 (pow_pos mp.pos e)
  have h6 := cover_mul_fresh_pow pos1 pp.pos (by decide : 1 ≤ 14)
    (pp.coprime_iff_not_dvd.mp pm) h5 (by unfold T valu at *;omega) t
  have lo2 := Nat.mul_le_mul lo1 (pl.trans pt)
  have qm := qk.mul_right (((Nat.coprime_primes qp mp).mpr (mm.trans pq).ne').pow_right e)
  have qt := qm.mul_right (((Nat.coprime_primes qp pp).mpr pq.ne').pow_right t)
  have pos2 := Nat.mul_pos pos1 (pow_pos pp.pos t)
  have h7 := cover_mul_fresh_pow pos2 qp.pos (by decide : 1 ≤ 14)
    (qp.coprime_iff_not_dvd.mp qt) h6 (by unfold T valu at *;omega) u
  have lo3 := Nat.mul_le_mul lo2 (ql.trans qu)
  have rm := rk.mul_right (((Nat.coprime_primes rp mp).mpr (mm.trans (pq.trans qr)).ne').pow_right e)
  have rt := rm.mul_right (((Nat.coprime_primes rp pp).mpr (pq.trans qr).ne').pow_right t)
  have ru := rt.mul_right (((Nat.coprime_primes rp qp).mpr qr.ne').pow_right u)
  have pos3 := Nat.mul_pos pos2 (pow_pos qp.pos u)
  have h8 := cover_mul_fresh_pow pos3 rp.pos (by decide : 1 ≤ 14)
    (rp.coprime_iff_not_dvd.mp ru) h7 (by unfold T valu at *;omega) v
  simpa only [valu,mul_assoc] using h8

private lemma power_bound {p a k m : ℕ} (hp : 0 < p) (mp : 0 < m)
    (small : m ≤ 119869623) (dv : p^a ∣ m) (lim : 119869623 < p^k) : a < k := by
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hp h).trans ((Nat.le_of_dvd mp dv).trans small))) lim

private lemma prefix_bounds {a b g c : ℕ}
    (gl : 29 ≤ g) (hc : 0 < c) (size : fixedN a b * g^c * g^5 < 10^21) :
    a < 8 ∧ b < 7 ∧ g ≤ 643 := by
  have mp : 0 < 11^a * 17^b := by positivity
  have gc := gl.trans (Nat.le_self_pow hc.ne' g)
  have sz := (Nat.mul_le_mul (Nat.mul_le_mul_left (fixedN a b) gc)
    (Nat.pow_le_pow_left gl 5)).trans_lt size
  have small : 11^a * 17^b ≤ 119869623 := by unfold fixedN B at sz;omega
  have gs : g ≤ 643 := by
    by_contra! h
    have big : 644 ≤ g := by omega
    have no := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (big.trans (Nat.le_self_pow hc.ne' g))) (Nat.pow_le_pow_left big 5)).trans_lt size
    exact absurd no (by decide)
  exact ⟨power_bound (by decide : 0 < 11) mp small (dvd_mul_right _ _) (by decide),
    power_bound (by decide : 0 < 17) mp small (dvd_mul_left _ _) (by decide),gs⟩

set_option maxHeartbeats 1400000 in
private theorem certify (a b g c : ℕ) {k f m e p q r t u v : ℕ}
    (gp : g.Prime) (gl : 29 ≤ g) (gk : g+2 ≤ k) (hc : 0 < c)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (km : k+2 ≤ m) (mm : m+2 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (hf : 0 < f) (he : 0 < e) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : prefixN a b g c*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21)
    (hw : (prefixN a b g c*(k^f*(m^e*(p^t*(q^u*r^v))))).Weird)
    (deficient : ∀ w ∈ (prefixN a b g c*(k^f*(m^e*(p^t*(q^u*r^v))))).properDivisors, w.Deficient)
    (ok : ∀ a : Fin 8, ∀ b : Fin 7, branchTest a.val b.val = true) : False := by
  have cut : 31 ≤ k := by omega
  let J := prefixN a b g c
  let V := k^f*(m^e*(p^t*(q^u*r^v)))
  let n := J*V
  have jp : 0 < J := by unfold J prefixN B valu;positivity
  have Vbig : 1 < V := by
    have he' := Nat.one_lt_pow hf.ne' kp.one_lt
    exact lt_of_lt_of_le he' (Nat.le_mul_of_pos_right _
       (Nat.mul_pos (pow_pos mp.pos _) (Nat.mul_pos (pow_pos pp.pos _)
         (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _)))))
  have np : 0 < n := Nat.mul_pos jp (by omega : 0 < V)
  have sj := sigma_prefix a b g c gp gl
  have se : sigma 1 n = prefixS a b g c *
      (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) :=
    sigma_prime5 gp gl gk kp mp pp qp rp (by omega) (by omega) (by omega) qr
  have defj := deficient_sigma_lt (deficient J (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right J V,lt_mul_of_one_lt_right jp Vbig⟩))
  unfold J at defj
  rw [sj] at defj
  have ck := small_factors a b g c gp gl kp (by omega)
  have cm := small_factors a b g c gp gl mp (by omega)
  have cp := small_factors a b g c gp gl pp (by omega)
  have cq := small_factors a b g c gp gl qp (by omega)
  have cr := small_factors a b g c gp gl rp (by omega)
  have ab : 2*n < sigma 1 n := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  have dvd : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  let E := sigma 1 n - 2*n
  have Epos : 0 < E := Nat.sub_pos_of_lt ab
  have eq : sigma 1 n = 2*J*V+E := by
    rw [mul_assoc 2]; exact (Nat.add_sub_of_le ab.le).symm
  rw [se] at eq
  have kf := Nat.le_self_pow hf.ne' k
  have me : k ≤ m^e := le_trans (by omega : k ≤ m) (Nat.le_self_pow he.ne' _)
  have pt : k ≤ p^t := le_trans (by omega : k ≤ p) (Nat.le_self_pow ht.ne' _)
  have qu : k ≤ q^u := le_trans (by omega : k ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : k ≤ r^v := le_trans (by omega : k ≤ r) (Nat.le_self_pow hv.ne' _)
  have small : J*k^5 < 10^21 := by
    rw [show k^5 = k*(k*(k*(k*k))) by ring]
    exact (Nat.mul_le_mul_left J (Nat.mul_le_mul kf (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
  have jdef : fixedN a b * g^c = J := by unfold J prefixN fixedN valu;ring
  have slim : fixedN a b * g^c * g^5 < 10^21 := by
    rw [jdef]
    exact (Nat.mul_le_mul_left J (Nat.pow_le_pow_left (by omega : g ≤ k) 5)).trans_lt small
  obtain ⟨ha,hb,gs⟩ := prefix_bounds gl hc slim
  have ks : k ≤ 1197 := by
    by_contra! bad
    have no := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_mul_of_pos_right B (by positivity : 0 < 11^a*17^b))
       (gl.trans (Nat.le_self_pow hc.ne' g)))
       (Nat.pow_le_pow_left (show 1198 ≤ k by omega) 5))
    unfold fixedN at jdef
    rw [jdef] at no
    exact absurd (no.trans_lt small) (by decide)
  by_cases lo : 14 ≤ sigma 1 n - 2*n
  · have ratio := bound_mul (sigma_bound k f 31 kp (by decide) cut)
      (bound_mul (sigma_bound m e 31 mp (by decide) (by omega))
        (bound_mul (sigma_bound p t 31 pp (by decide) (by omega))
          (bound_mul (sigma_bound q u 31 qp (by decide) (by omega))
            (sigma_bound r v 31 rp (by decide) (by omega)))))
    have hi := upper_five (m := valu a b g c) defj ratio
    rw [se] at lo
    apply hw.2
    apply pp_of_sum hw.1
    change ∃ z ⊆ n.properDivisors, ∑ d ∈ z, d = sigma 1 n - 2*n
    rw [se]
    exact coverage a b g c f e t u v gp gl gs hc kp mp pp qp rp km mm pq qr
      ck cm cp cq cr cut ks hf he ht hu hv size _ lo hi
  have sm : 4 ∣ sigma 1 n := by
    rw [se]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 124) _) _) _) _
  have no : Odd n := by
    have om := mp.odd_of_ne_two (by omega)
    have op := pp.odd_of_ne_two (by omega)
    have oq := qp.odd_of_ne_two (by omega)
    have or' := rp.odd_of_ne_two (by omega)
    have ok' := kp.odd_of_ne_two (by omega)
    have oj : Odd J := (by decide : Odd B).mul
       ((((by decide : Odd 11).pow).mul (by decide : Odd 17).pow).mul (gp.odd_of_ne_two (by omega)).pow)
    exact oj.mul (ok'.pow.mul (om.pow.mul (op.pow.mul (oq.pow.mul or'.pow))))
  by_cases exc : E ∈ ([2,10] : List ℕ)
  case neg =>
    have h : sigma 1 n - 2*n = 6 := by
      obtain ⟨w,hw'⟩ := no
      simp [E] at exc;omega
    have sub := properDivisors_mono dvd np
    apply hw.2
    apply pp_of_sum hw.1
    refine ⟨{1,5}, ?_, ?_⟩
    · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
        (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
    · rw [h];decide
  have three : ¬3 ∣ prefixS a b g c := by
    intro h
    have ds := dvd_mul_of_dvd_left h
      (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))))
    rw [eq] at ds
    have dj : 3 ∣ J := dvd_mul_of_dvd_left (by decide : 3 ∣ B) _
    have de := (Nat.dvd_add_right (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right dj 2) _)).mp ds
    simp at exc;omega
  have h := ok ⟨_,ha⟩ ⟨_,hb⟩
  change branchTest a b = true at h
  rw [branchTest,Bool.or_eq_true,decide_eq_true_eq] at h
  have h₀ : ¬3 ∣ fixedS a b := fun h₁ => three (dvd_mul_of_dvd_left h₁ _)
  have h₁ := scan_ok (h.resolve_left h₀) gp gl gl hc slim
  rw [jdef,powerSum_eq_sigma gp] at h₁
  rw [Bool.or_eq_true,decide_eq_true_eq] at h₁
  have step : scan J (prefixS a b g c) (g+2) 4 stage = true := h₁.resolve_left three
  have nsmall : J*k^f*k^4 < 10^21 := by
    rw [show k^4 = k*(k*(k*k)) by ring, mul_assoc J]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul me (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))))).trans_lt size
  have ts := scan_ok step kp (by omega) gk hf nsmall
  rw [stage] at ts
  have result := List.all_eq_true.mp ts E exc
  rw [Bool.or_eq_true] at result
  have jkp : 0 < J*k^f := Nat.mul_pos jp (pow_pos kp.pos _)
  change J*(k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21 at size
  rw [← mul_assoc] at size
  unfold V at eq
  rw [← mul_assoc (prefixS a b g c),← mul_assoc (2*J),mul_assoc 2 J] at eq
  rcases result with fast|check
  · exact quick_ok fast jkp size eq
  have msmall : J*k^f*m^e*m^3 < 10^21 := by
    rw [show m^3 = m*(m*m) by ring,mul_assoc (J*k^f)]
    have ap : m ≤ p^t := (le_of_lt (by omega : m < p)).trans (Nat.le_self_pow ht.ne' _)
    have aq : m ≤ q^u := (le_of_lt (by omega : m < q)).trans (Nat.le_self_pow hu.ne' _)
    have ar : m ≤ r^v := (le_of_lt (by omega : m < r)).trans (Nat.le_self_pow hv.ne' _)
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul ap (Nat.mul_le_mul aq ar)))).trans_lt size
  have endCheck := scan_ok check mp (by omega) km he msmall
  rw [← mul_assoc] at size
  rw [← mul_assoc (prefixS a b g c * _),← mul_assoc (2*(J*k^f)),mul_assoc 2 (J*k^f)] at eq
  exact quick_ok endCheck (Nat.mul_pos jkp (pow_pos mp.pos _)) size eq

set_option maxHeartbeats 0 in
set_option maxRecDepth 12288 in
private lemma checked : ∀ a : Fin 8, ∀ b : Fin 7, branchTest a.val b.val := by
  decide +kernel

end SixFrom29

open SixFrom29

set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2
  intro closes
  have pack (a b g c z : ℕ) : 3^1 * (5^2 * (11^(a+1) * (17^(b+1) * (g^c*z)))) =
      prefixN a b g c * z := by unfold prefixN B valu;ring
  refine ⟨?_,?_,?_⟩
  · intro xs ys hs _
    rcases hs with ⟨hs,ht,hl⟩
    match ys with
    | [(k,f),(m,e),(p,t),(q,u),(r,v)] =>
      obtain ⟨large,_,kp,_,hf,gap,_,mp,_,he,mm,_,pp,_,htp,pq,_,qp,_,hu,qr,_,rp,_,hv,_⟩ := ht
      cases hs with | cons h3 hs =>
      cases hs with | cons h5 hs =>
      cases hs with | cons h11 hs =>
      cases hs with | cons h17 hs =>
      cases hs with | cons h29 hs =>
      cases hs
      have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
        Prod.ext hw.symm (he rfl).symm
      have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : 1 ≤ w.2) : ∃ e, w = (p,e+1) :=
        ⟨w.2-1, Prod.ext hw.symm (by dsimp; omega)⟩
      cases fixed _ h3.2.1 h3.2.2.2
      cases fixed _ h5.2.1 h5.2.2.2
      obtain ⟨a,rfl⟩ := pe _ h11.2.1 h11.2.2.1
      obtain ⟨b,rfl⟩ := pe _ h17.2.1 h17.2.2.1
      obtain ⟨c,rfl⟩ := pe _ h29.2.1 h29.2.2.1
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      rw [pack a b]
      intro size weird deficient
      exact certify a b 29 (c+1) (by norm_num : Nat.Prime 29) (by omega) (by omega) (by omega)
        kp mp pp qp rp gap mm pq (by omega) hf he htp hu hv size weird deficient checked
    | [] => cases hl
    | [_] => cases hl
    | [_,_] => cases hl
    | [_,_,_] => cases hl
    | [_,_,_,_] => cases hl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl
  · intro xs ys hs _
    rcases hs with ⟨hs,ht,hl⟩
    match ys with
    | [(k,f),(m,e),(p,t),(q,u),(r,v)] =>
      obtain ⟨large,_,kp,_,hf,gap,_,mp,_,he,mm,_,pp,_,htp,pq,_,qp,_,hu,qr,_,rp,_,hv,_⟩ := ht
      cases hs with | cons h3 hs =>
      cases hs with | cons h5 hs =>
      cases hs with | cons h11 hs =>
      cases hs with | cons h17 hs =>
      cases hs with | cons h37 hs =>
      cases hs
      have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
        Prod.ext hw.symm (he rfl).symm
      have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : 1 ≤ w.2) : ∃ e, w = (p,e+1) :=
        ⟨w.2-1, Prod.ext hw.symm (by dsimp; omega)⟩
      cases fixed _ h3.2.1 h3.2.2.2
      cases fixed _ h5.2.1 h5.2.2.2
      obtain ⟨a,rfl⟩ := pe _ h11.2.1 h11.2.2.1
      obtain ⟨b,rfl⟩ := pe _ h17.2.1 h17.2.2.1
      obtain ⟨c,rfl⟩ := pe _ h37.2.1 h37.2.2.1
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      rw [pack a b]
      intro size weird deficient
      exact certify a b 37 (c+1) (by norm_num : Nat.Prime 37) (by omega) (by omega) (by omega)
        kp mp pp qp rp gap mm pq (by omega) hf he htp hu hv size weird deficient checked
    | [] => cases hl
    | [_] => cases hl
    | [_,_] => cases hl
    | [_,_,_] => cases hl
    | [_,_,_,_] => cases hl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl
  · intro xs ys hs _
    rcases hs with ⟨hs,ht,hl⟩
    match ys with
    | [(g,c),(k,f),(m,e),(p,t),(q,u),(r,v)] =>
      obtain ⟨large,_,gp,_,hc,gl,_,kp,_,hf,gap,_,mp,_,he,mm,_,pp,_,htp,pq,_,qp,_,hu,qr,_,rp,_,hv,_⟩ := ht
      cases hs with | cons h3 hs =>
      cases hs with | cons h5 hs =>
      cases hs with | cons h11 hs =>
      cases hs with | cons h17 hs =>
      cases hs
      have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
        Prod.ext hw.symm (he rfl).symm
      have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : 1 ≤ w.2) : ∃ e, w = (p,e+1) :=
        ⟨w.2-1, Prod.ext hw.symm (by dsimp; omega)⟩
      cases fixed _ h3.2.1 h3.2.2.2
      cases fixed _ h5.2.1 h5.2.2.2
      obtain ⟨a,rfl⟩ := pe _ h11.2.1 h11.2.2.1
      obtain ⟨b,rfl⟩ := pe _ h17.2.1 h17.2.2.1
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      rw [pack a b]
      intro size weird deficient
      exact certify a b g c gp (by omega) (by omega) (by omega)
        kp mp pp qp rp gap mm pq (by omega) hf he htp hu hv size weird deficient checked
    | [] => cases hl
    | [_] => cases hl
    | [_,_] => cases hl
    | [_,_,_] => cases hl
    | [_,_,_,_] => cases hl
    | [_,_,_,_,_] => cases hl
    | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl
