import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @para1lel
/-!
# Three remaining prime factors at least 173 after 3, 5, 13, 19, 23, 31 and 71

We need only check exponents of 13 at least two.
The core 187558215 has proper-divisor subset sums covering an interval
starting at 31. Lifting this through the extra prime powers covers the
excess σ(n) - 2n whenever the excess is at least 31. The excess is a
multiple of 6, and 6, 18 and 24 have direct representations.

For an excess E of 12 or 30, use deficiency of proper divisors and the
abundancy bound to constrain the first remaining prime p. For each
possible prefix J through p, the remaining tail z must satisfy
σ(J) ∣ 2Jz + E. A Euclidean multiplier turns this into a short progression.
The smaller prime q of the tail must divide z. If q² does not divide z,
then q+1 divides σ(z). These tests eliminate all candidates.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/
namespace Weird71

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
    (hstep : p * C + A ≤ T + 1) : Covered (m * p).properDivisors C (T * p) := by
  intro x hx hxt
  have hmp : 0 < m * p := Nat.mul_pos hm hp
  have hsub := properDivisors_mono (dvd_mul_right m p) hmp
  by_cases hsmall : x ≤ T
  · obtain ⟨t, ht, ht'⟩ := hcov x hx hsmall
    exact ⟨t, ht.trans hsub, ht'⟩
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
    exact cover_mul hm' hp (residues_mono (dvd_mul_right m _) hm' hres) ih hstep'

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

private abbrev B : ℕ := 187558215
private abbrev T : ℕ := 184030874

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private lemma covered_base : Covered B.properDivisors 31 T := by
  exact checkDivSet_sound (specs := [(3,1),(5,1),(13,1),(19,1),(23,1),(31,1),(71,1)])
    (prefLen := 10) (targetSum := 184030905) (by decide +kernel)

private lemma res23 : Residues B 23 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,19]) (by decide +kernel)

private lemma res31 : Residues B 31 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,19,23]) (by decide +kernel)

private lemma res71 : Residues B 71 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,19,23,31,39]) (by decide +kernel)

private lemma res13 : Residues B 13 160 :=
  checkResidues_sound (ds := [1,3,5,15,19]) (by decide +kernel)

private lemma res19 : Residues B 19 160 :=
  checkResidues_sound (ds := [1,3,5,13,15,23,31]) (by decide +kernel)

private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*31 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 31 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 31 (T*(X*p^e)) := by
  have pos : 0 < B*X := Nat.mul_pos (by decide) xp
  rw [← mul_assoc, ← mul_assoc]
  exact cover_mul_pow pos hp (residues_mono (dvd_mul_right B X) pos res) cov
    (size.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right T xp) 1)) e

private def valu (a b c d e : ℕ) : ℕ := 13^a * 19^b * 23^c * 31^d * 71^e

private lemma coverage (a b c d e t u v : ℕ) {p q r : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) (cut : 173 ≤ p)
    (pq : p < q) (qr : q < r) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (cp : p.Coprime (B*valu a b c d e)) (cq : q.Coprime (B*valu a b c d e))
    (cr : r.Coprime (B*valu a b c d e))
    (size : B*valu a b c d e*(p^t*(q^u*r^v)) < 10^21) :
    Covered (B*valu a b c d e*(p^t*(q^u*r^v))).properDivisors 31
      (T * (valu a b c d e * (p^t*(q^u*r^v)))) := by
  have mp : 0 < valu a b c d e := by unfold valu;positivity
  have pt : p ≤ p^t := Nat.le_self_pow ht.ne' _
  have qu : q ≤ q^u := Nat.le_self_pow hu.ne' _
  have rv : r ≤ r^v := Nat.le_self_pow hv.ne' _
  have bs := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
    (Nat.mul_le_mul (by omega : 173 ≤ p^t) (Nat.mul_le_mul qu rv))).trans_lt size
  have qs : q ≤ 3000000 := by
    by_contra! h
    have hh := (Nat.mul_le_mul_left B (Nat.mul_le_mul_left 173
      (Nat.mul_le_mul h.le (h.trans qr).le))).trans_lt bs
    exact absurd hh (by decide)
  have rs : r ≤ 650000000 := by
    have hh := (Nat.mul_le_mul_left B (Nat.mul_le_mul_left 173
      (Nat.mul_le_mul_right r (by omega : 173 ≤ q)))).trans_lt bs
    unfold B at hh; omega
  have h0 : Covered (B*1).properDivisors 31 (T*1) := by simpa using covered_base
  have h1 := grow (by positivity) (by decide) res13 (by decide) h0 a
  have h2 := grow (by positivity) (by decide) res19 (by decide) h1 b
  have h3 := grow (by positivity) (by decide) res23 (by decide) h2 c
  have h4 := grow (by positivity) (by decide) res31 (by decide) h3 d
  have h5 := grow (by positivity) (by decide) res71 (by decide) h4 e
  rw [one_mul] at h5
  have pos : 0 < B*valu a b c d e := Nat.mul_pos (by decide) mp
  have lo : T ≤ T*valu a b c d e := Nat.le_mul_of_pos_right _ mp
  have h6 := cover_mul_fresh_pow pos pp.pos (by decide : 1 ≤ 31)
    (pp.coprime_iff_not_dvd.mp cp) h5 (by unfold T valu at *;omega) t
  have qt := cq.mul_right (((Nat.coprime_primes qp pp).mpr pq.ne').pow_right t)
  have pos2 := Nat.mul_pos pos (pow_pos pp.pos t)
  have lo2 := Nat.mul_le_mul lo (by omega : 173 ≤ p^t)
  have h7 := cover_mul_fresh_pow pos2 qp.pos (by decide : 1 ≤ 31)
    (qp.coprime_iff_not_dvd.mp qt) h6 (by unfold T valu at *;omega) u
  have rt := cr.mul_right (((Nat.coprime_primes rp pp).mpr (pq.trans qr).ne').pow_right t)
  have ru := rt.mul_right (((Nat.coprime_primes rp qp).mpr qr.ne').pow_right u)
  have pos3 := Nat.mul_pos pos2 (pow_pos qp.pos u)
  have lo3 := Nat.mul_le_mul lo2 (by omega : 173 ≤ q^u)
  have h8 := cover_mul_fresh_pow pos3 rp.pos (by decide : 1 ≤ 31)
    (rp.coprime_iff_not_dvd.mp ru) h7 (by unfold T valu at *;omega) v
  simpa only [valu,mul_assoc] using h8
private lemma power_bound {p a k m : ℕ} (hp : 0 < p) (mp : 0 < m)
    (small : m ≤ 1029735) (dv : p^a ∣ m) (lim : 1029735 < p^k) : a < k := by
  by_contra! h
  exact (not_lt_of_ge ((Nat.pow_le_pow_right hp h).trans ((Nat.le_of_dvd mp dv).trans small))) lim

private lemma prefix_bounds {a b c d e t p q r u v : ℕ}
    (cut : 173 ≤ p) (pq : p < q) (qr : q < r) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : B*valu a b c d e*(p^t*(q^u*r^v)) < 10^21) :
    a < 6 ∧ b < 5 ∧ c < 5 ∧ d < 5 ∧ e < 4 ∧ t ≤ 3 := by
  have mp : 0 < valu a b c d e := by unfold valu; positivity
  have pt := cut.trans (Nat.le_self_pow ht.ne' _)
  have qu : 173 ≤ q^u := le_trans (by omega : 173 ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : 173 ≤ r^v := le_trans (by omega : 173 ≤ r) (Nat.le_self_pow hv.ne' _)
  have sz := (Nat.mul_le_mul_left (B*valu a b c d e)
    (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))).trans_lt size
  have small : valu a b c d e ≤ 1029735 := by unfold B at sz;omega
  have ts : t ≤ 3 := by
    by_contra! h
    have lo : 173^4 ≤ p^t := (Nat.pow_le_pow_left cut 4).trans (Nat.pow_le_pow_right (by omega : 0 < p) h)
    have no := (Nat.mul_le_mul (Nat.le_mul_of_pos_right B mp)
      (Nat.mul_le_mul lo (Nat.mul_le_mul qu rv))).trans_lt size
    exact absurd no (by decide)
  exact ⟨power_bound (by decide : 0 < 13) mp small
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) (by decide),
    power_bound (by decide : 0 < 19) mp small
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) (by decide),
    power_bound (by decide : 0 < 23) mp small
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) (by decide),
    power_bound (by decide : 0 < 31) mp small
    (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) (by decide),
    power_bound (by decide : 0 < 71) mp small (dvd_mul_left _ _) (by decide),ts⟩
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
private lemma upper_three {m z S s : ℕ} (deficit : S < 2*(B*m))
    (ratio : s * (172*(172*172)) ≤ z*(173*(173*173))) :
    S*s - 2*(B*m*z) ≤ T*(m*z) := by
  have h := bound_mul (show S*1 ≤ m*(2*B) by rw [mul_one, mul_comm m, mul_assoc]; exact deficit.le) ratio
  rw [mul_assoc B m z]
  unfold B T at *
  norm_num at h
  omega

private lemma tiny {n : ℕ} (dvd : B ∣ n) (pos : 0 < n)
    (ha : n.Abundant) (h : sigma 1 n - 2*n = 6 ∨ sigma 1 n - 2*n = 18 ∨ sigma 1 n - 2*n = 24) :
    n.Pseudoperfect := by
  have sub := properDivisors_mono dvd pos
  apply pp_of_sum ha
  rcases h with h|h|h
  · refine ⟨{1,5}, ?_, ?_⟩
    · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
        (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
    · rw [h];decide
  · refine ⟨{13,5}, ?_, ?_⟩
    · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
        (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
    · rw [h];decide
  · refine ⟨{19,5}, ?_, ?_⟩
    · exact Finset.insert_subset (sub (by rw [Nat.mem_properDivisors];decide))
        (Finset.singleton_subset_iff.mpr (sub (by rw [Nat.mem_properDivisors];decide)))
    · rw [h];decide
private def multiplier (J S : ℕ) : ℕ :=
  let g := Nat.gcd (2*J) S
  let modulus := S/g
  if 30 < g then modulus else
    (Nat.gcdA (2*J/g) modulus % (modulus : ℤ)).toNat

private lemma sigma_divisible {q r u v : ℕ} (qp : q.Prime) (hu : 0 < u) :
    q^2 ∣ q^u*r^v ∨ (q+1) ∣ sigma 1 (q^u)*sigma 1 (r^v) := by
  by_cases hu2 : 2 ≤ u
  · exact Or.inl (dvd_mul_of_dvd_left (pow_dvd_pow q hu2) _)
  · have e : u = 1 := by omega
    rw [e, powerSum_eq_sigma qp, powerSum, powerSum, one_mul]
    exact Or.inr (dvd_mul_right _ _)

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private def testProgression (J S E : ℕ) (f : ℕ → Bool) : Bool :=
  let w := multiplier J S
  let a := (w*(2*J)) % S
  let b := w*E % S
  if a = 0 then b != 0 else
  (List.range ((a*(10^21/J)+b)/S+1)).all fun k =>
     k*S < b || (k*S-b)%a != 0 || f ((k*S-b)/a)

private lemma testProgression_ok {J S E s z : ℕ} {f : ℕ → Bool}
    (pos : 0 < J) (pS : 0 < S) (size : J*z < 10^21)
    (eq : S*s = 2*J*z+E) (ok : testProgression J S E f = true) : f z := by
  let w := multiplier J S
  let a := (w*(2*J)) % S
  let b := w*E % S
  have reduced : (a*z+b)%S = 0 := by
    unfold a b
    rw [Nat.add_mod_mod, Nat.add_mod, Nat.mod_mul_mod, ← Nat.add_mod]
    rw [mul_assoc, ← Nat.mul_add, ← eq, mul_left_comm, Nat.mul_mod_right]
  unfold testProgression at ok
  dsimp only at ok
  by_cases h : a = 0
  · rw [if_pos h] at ok
    rw [h, zero_mul, zero_add, Nat.mod_eq_of_lt (Nat.mod_lt _ pS)] at reduced
    exact False.elim ((bne_iff_ne.mp ok) reduced)
  rw [if_neg h] at ok
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero reduced
  have ske : k*S-b = a*z := by rw [mul_comm k]; omega
  have le : z ≤ 10^21/J := (Nat.le_div_iff_mul_le pos).mpr (by rw [mul_comm];exact size.le)
  have kle : k ≤ (a*(10^21/J)+b)/S := by
    rw [Nat.le_div_iff_mul_le pS,mul_comm k, ← hk]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _
  have kbe : ¬k*S < b := by rw [mul_comm k];omega
  have term := List.all_eq_true.mp ok k (List.mem_range.mpr (Nat.lt_succ_of_le kle))
  change (decide (k*S < b) || (k*S-b)%a != 0 || f ((k*S-b)/a)) = true at term
  simpa only [kbe, decide_false, ske, Nat.mul_mod_right, bne_self_eq_false,
    Bool.false_or, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero h)] using term

private lemma tail_bounds {J S E q r u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r)
    (eq : S * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*J*(q^u*r^v)+E)
    (defq : S*(q+1) < 2*J*q) :
    S/(2*J-S) < q ∧ q ≤ (3*S)/(2*J-S)+1 := by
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
  have zbound : D*z ≤ 3*S := by
    by_contra! h
    have h3 := Nat.mul_lt_mul_of_pos_right h zp
    have h4 := Nat.mul_le_mul_left S (show 2*z+1 ≤ 3*z by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (3*S)/D := (Nat.le_div_iff_mul_le dp).mpr (by rwa [mul_comm])
  exact le_trans (show q ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)

private def sieve (J S R z : ℕ) : Bool :=
  let lo := min 12000 (max R (S/(2*J-S)+1))
  let hi := (3*S)/(2*J-S)+1
  Nat.gcd (Nat.factorial (lo-1)) z != 1 ||
    (decide (hi ≤ 12000) && Nat.gcd (Nat.factorial hi) z == 1)

private lemma sieve_false {J S R q r u v : ℕ}
    (qp : q.Prime) (rp : r.Prime) (qr : q < r) (hu : 0 < u) (cut : R ≤ q)
    (lo : S/(2*J-S) < q) (hi : q ≤ (3*S)/(2*J-S)+1) :
    sieve J S R (q^u*r^v) = false := by
  let low := min 12000 (max R (S/(2*J-S)+1))
  have lt : low-1 < q := by dsimp [low];have := qp.one_lt;omega
  have cop := ((qp.coprime_factorial_of_lt lt).symm.pow_right u).mul_right
    ((rp.coprime_factorial_of_lt (lt.trans qr)).symm.pow_right v)
  have dvd := Nat.dvd_gcd (Nat.dvd_factorial qp.pos hi)
    (dvd_mul_of_dvd_left (dvd_pow_self q hu.ne') (r^v))
  have ne : Nat.gcd (Nat.factorial (3*S/(2*J-S)+1)) (q^u*r^v) ≠ 1 :=
    fun h => qp.not_dvd_one (h ▸ dvd)
  unfold sieve
  dsimp only
  rw [cop.gcd_eq_one]
  simp [ne]

private def rejectTail (J S E R z : ℕ) : Bool :=
  let lo := max R (S/(2*J-S)+1)
  let hi := min (Nat.sqrt z) ((3*S)/(2*J-S)+1)
  sieve J S R z || J.gcd z != 1 || (List.range' lo (hi+1-lo)).all fun q =>
    z%q != 0 || (z%(q^2) != 0 && (2*J*z+E)%(S*(q+1)) != 0)

private lemma rejectTail_ok {J S E R q r u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r) (hu : 0 < u) (hv : 0 < v) (cut : R ≤ q)
    (eq : S * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*J*(q^u*r^v)+E)
    (defq : S*(q+1) < 2*J*q) (cop : J.Coprime (q^u*r^v))
    (ok : rejectTail J S E R (q^u*r^v)) : False := by
  obtain ⟨lo,hi⟩ := tail_bounds Epos defi qp rp qr eq defq
  have sq : q ≤ Nat.sqrt (q^u*r^v) := Nat.le_sqrt.mpr
    (Nat.mul_le_mul (Nat.le_self_pow hu.ne' _) (qr.le.trans (Nat.le_self_pow hv.ne' _)))
  unfold rejectTail at ok
  simp only [sieve_false qp rp qr hu cut lo hi, cop.gcd_eq_one, bne_self_eq_false, Bool.false_or] at ok
  have mem : q ∈ List.range' (max R (S/(2*J-S)+1))
      (min (Nat.sqrt (q^u*r^v)) ((3*S)/(2*J-S)+1)+1-max R (S/(2*J-S)+1)) := by
    rw [List.mem_range']
    refine ⟨q-max R (S/(2*J-S)+1), by omega, ?_⟩
    simp only [one_mul]
    omega
  have check := List.all_eq_true.mp ok q mem
  have div : q ∣ q^u*r^v := dvd_mul_of_dvd_left (dvd_pow_self _ hu.ne') _
  simp only [Nat.mod_eq_zero_of_dvd div, bne_self_eq_false, Bool.false_or,
    Bool.and_eq_true,bne_iff_ne] at check
  rcases sigma_divisible (v := v) (r := r) qp hu with h|h
  · exact check.1 (Nat.mod_eq_zero_of_dvd h)
  · rw [← eq] at check
    exact check.2 (Nat.mod_eq_zero_of_dvd (Nat.mul_dvd_mul_left _ h))

private lemma tail_contradiction {J S E R q r u v : ℕ} (cut : R ≤ q)
    (jp : 0 < J) (sp : 0 < S) (sj : sigma 1 J = S)
    (Epos : 0 < E) (defi : S < 2*J) (qp : q.Prime) (rp : r.Prime)
    (qr : q < r) (hu : 0 < u) (hv : 0 < v) (cq : q.Coprime J) (cr : r.Coprime J)
    (size : J*(q^u*r^v) < 10^21)
    (deficient : ∀ w ∈ (J*(q^u*r^v)).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (q^u)*sigma 1 (r^v)) = 2*J*(q^u*r^v)+E)
    (ok : testProgression J S E (rejectTail J S E R)) : False := by
  have less : q < q^u*r^v := lt_of_le_of_lt (Nat.le_self_pow hu.ne' _)
    (lt_mul_of_one_lt_right (pow_pos qp.pos _) (Nat.one_lt_pow hv.ne' rp.one_lt))
  have defq := deficient_sigma_lt (deficient (J*q) (Nat.mem_properDivisors.mpr
    ⟨Nat.mul_dvd_mul_left J (dvd_mul_of_dvd_left (dvd_pow_self _ hu.ne') _),
      Nat.mul_lt_mul_of_pos_left less jp⟩))
  have qsum : sigma 1 q = q+1 := by
    have hs := powerSum_eq_sigma qp 1
    simpa only [pow_one, powerSum, one_mul] using hs
  rw [isMultiplicative_sigma.map_mul_of_coprime cq.symm, qsum, sj, ← mul_assoc 2] at defq
  exact rejectTail_ok Epos defi qp rp qr hu hv cut eq defq
    ((cq.symm.pow_right u).mul_right (cr.symm.pow_right v))
    (testProgression_ok jp sp size eq ok)

private lemma bound_three {J S E p q r t u v : ℕ}
    (Epos : 0 < E) (defi : S < 2*J) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 40 < p) (pq : p < q) (qr : q < r)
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
    have zl : 40 ≤ z := by unfold z;omega
    have zz : 40*z ≤ z*z := Nat.mul_le_mul_right _ zl
    have h4 := Nat.mul_le_mul_left S (show 10*(3*(z*z)+3*z+1) ≤ 31*(z*z) by omega)
    linarith only [h3,h4,hzz]
  have zd : z ≤ (31*S)/(10*D) := (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide : 0 < 10) dp)).mpr (by rwa [mul_comm])
  exact le_trans (show p ≤ z+1 by unfold z;omega) (Nat.add_le_add_right zd _)
private def checkFirst (J S E R : ℕ) : Bool :=
  let lo := max R (S/(2*J-S)+1)
  let hi := (31*S)/(10*(2*J-S))+1
  (List.range' lo (hi+1-lo)).all fun p =>
    Nat.gcd p 30030 != 1 || (List.range' 1 3).all fun e =>
      let n := J*p^e
      let s := S*powerSum p e
      decide (10^21 ≤ n*p*p ∨ 2*n ≤ s) ||
        testProgression n s E (rejectTail n s E (p+2))

private lemma rejectFirst_ok {J S E R p q r t u v : ℕ}
    (jp : 0 < J) (sj : sigma 1 J = S)
    (Epos : 0 < E) (defi : S < 2*J) (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 40 < R) (ple : R ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (cp : p.Coprime J) (cq : q.Coprime J) (cr : r.Coprime J)
    (size : J*(p^t*(q^u*r^v)) < 10^21)
    (deficient : ∀ w ∈ (J*(p^t*(q^u*r^v))).properDivisors, w.Deficient)
    (eq : S * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) = 2*J*(p^t*(q^u*r^v))+E)
    (ok : checkFirst J S E R) (ts : t ≤ 3) : False := by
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
  have tm : t ∈ List.range' 1 3 := by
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
  have sp' : 0 < S * powerSum p t := Nat.pos_of_mul_pos_right
      (lt_of_le_of_lt (Nat.zero_le _) (eq.symm ▸ Nat.lt_add_of_pos_right Epos))
  exact tail_contradiction pq jpp sp' sjp Epos d qp rp qr hu hv
    (cq.mul_right (((Nat.coprime_primes qp pp).mpr (by omega)).pow_right _))
    (cr.mul_right (((Nat.coprime_primes rp pp).mpr (by omega)).pow_right _))
    size deficient eq term
private def quick (J S E : ℕ) : Bool :=
  let w := multiplier J S
  let a := w*(2*J)%S
  let b := w*E%S
  decide (0 < b ∧ a*(10^21/J)+b < S)

private lemma quick_ok {J S E s z : ℕ} (ok : quick J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) : False := by
  let w := multiplier J S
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

private def prefixN (a b c d e : ℕ) : ℕ := B * valu a b c d e
private def prefixS (a b c d e : ℕ) : ℕ :=
  24*powerSum 13 (a+1)*powerSum 19 (b+1)*powerSum 23 (c+1)*powerSum 31 (d+1)*powerSum 71 (e+1)
private def branchTest (a b c d e : ℕ) : Bool :=
  let J := prefixN a b c d e
  let S := prefixS a b c d e
  decide (10^21 ≤ J*173^3 ∨ 2*J ≤ S) ||
    ((quick J S 12 || checkFirst J S 12 173) && (quick J S 30 || checkFirst J S 30 173))

private lemma eq_small {a b c d e p q r t u v E : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 173 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (cp : p.Coprime (prefixN a b c d e)) (cq : q.Coprime (prefixN a b c d e))
    (cr : r.Coprime (prefixN a b c d e))
    (sj : sigma 1 (prefixN a b c d e) = prefixS a b c d e)
    (size : prefixN a b c d e*(p^t*(q^u*r^v)) < 10^21)
    (deficient : ∀ w ∈ (prefixN a b c d e*(p^t*(q^u*r^v))).properDivisors, w.Deficient)
    (eq : prefixS a b c d e * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) =
      2*prefixN a b c d e*(p^t*(q^u*r^v))+E)
    (ok : branchTest a b c d e) (ts : t ≤ 3) (exc : E=12 ∨ E=30) : False := by
  have pt := cut.trans (Nat.le_self_pow ht.ne' _)
  have qu : 173 ≤ q^u := le_trans (by omega : 173 ≤ q) (Nat.le_self_pow hu.ne' _)
  have rv : 173 ≤ r^v := le_trans (by omega : 173 ≤ r) (Nat.le_self_pow hv.ne' _)
  have lt : prefixN a b c d e*173^3 < 10^21 :=
    (Nat.mul_le_mul_left (prefixN a b c d e) (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))).trans_lt size
  have jp : 0 < prefixN a b c d e := by unfold prefixN B valu;positivity
  have zbig : 1 < p^t*(q^u*r^v) := lt_of_lt_of_le (by decide : 1 < 173*(173*173))
    (Nat.mul_le_mul pt (Nat.mul_le_mul qu rv))
  have deflt := deficient_sigma_lt (deficient _ (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right _ _,lt_mul_of_one_lt_right jp zbig⟩))
  rw [sj] at deflt
  simp only [branchTest,not_le_of_gt lt,not_le_of_gt deflt,or_self,decide_false,
    Bool.false_or, Bool.and_eq_true] at ok
  have op : quick (prefixN a b c d e) (prefixS a b c d e) E ||
      checkFirst (prefixN a b c d e) (prefixS a b c d e) E 173 := by
    rcases exc with rfl|rfl
    · exact ok.1
    · exact ok.2
  simp only [Bool.or_eq_true] at op
  rcases op with short|full
  · exact quick_ok short jp size eq
  · exact rejectFirst_ok jp sj (by omega) deflt pp qp rp (by decide : 40 < 173) cut pq qr ht hu hv cp cq cr
      size deficient eq full ts
private lemma small_factors (a b c d e : ℕ) {p : ℕ} (hp : p.Prime) (large : 71 < p) :
    p.Coprime (prefixN a b c d e) := by
  have h : p.Coprime 3 ∧ p.Coprime 5 ∧ p.Coprime 13 ∧ p.Coprime 19 ∧
      p.Coprime 23 ∧ p.Coprime 31 ∧ p.Coprime 71 := by
    repeat' first | constructor | exact (Nat.coprime_primes hp (by decide)).mpr (by omega)
  obtain ⟨h3,h5,h13,h19,h23,h31,h71⟩ := h
  have fixed : p.Coprime B :=
    (((((h3.mul_right h5).mul_right h13).mul_right h19).mul_right h23).mul_right h31).mul_right h71
  exact fixed.mul_right (((((h13.pow_right a).mul_right (h19.pow_right b)).mul_right
    (h23.pow_right c)).mul_right (h31.pow_right d)).mul_right (h71.pow_right e))

private lemma sigma_prefix (a b c d e : ℕ) :
    sigma 1 (prefixN a b c d e) = prefixS a b c d e := by
  let l : List (ℕ × ℕ) := [(3,1),(5,1),(13,a+1),(19,b+1),(23,c+1),(31,d+1),(71,e+1)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    decide
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    decide
  have eq := sigma_list l pr pw
  simp only [l, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),
    powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma (by decide : Nat.Prime 13),
    powerSum_eq_sigma (by decide : Nat.Prime 19),
    powerSum_eq_sigma (by decide : Nat.Prime 23),
    powerSum_eq_sigma (by decide : Nat.Prime 31),
    powerSum_eq_sigma (by decide : Nat.Prime 71)] at eq
  have prod : prefixN a b c d e =
      3^1 * (5^1 * (13^(a+1) * (19^(b+1) * (23^(c+1) * (31^(d+1) * 71^(e+1)))))) := by
    unfold prefixN B valu;ring
  rw [prod, eq]
  change 4 * (6 * _) = _
  unfold prefixS
  ring

private lemma sigma_prime3 {a b c d e p q r t u v : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 173 ≤ p) (pq : p < q) (qr : q < r) :
    sigma 1 (prefixN a b c d e * (p^t*(q^u*r^v))) =
      prefixS a b c d e * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) := by
  have cp := small_factors a b c d e pp (by omega)
  have cq := small_factors a b c d e qp (by omega)
  have cr := small_factors a b c d e rp (by omega)
  have hpq := ((Nat.coprime_primes pp qp).mpr pq.ne).pow_right u
  have hpr := ((Nat.coprime_primes pp rp).mpr (pq.trans qr).ne).pow_right v
  have hqr := ((Nat.coprime_primes qp rp).mpr qr.ne).pow_right v
  rw [isMultiplicative_sigma.map_mul_of_coprime ((cp.symm.pow_right t).mul_right
      ((cq.symm.pow_right u).mul_right (cr.symm.pow_right v))),sigma_prefix,
    isMultiplicative_sigma.map_mul_of_coprime ((hpq.mul_right hpr).pow_left t),
    isMultiplicative_sigma.map_mul_of_coprime (hqr.pow_left u)]

private theorem certify (a b c d e : ℕ) {p q r t u v : ℕ}
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime)
    (cut : 173 ≤ p) (pq : p+2 ≤ q) (qr : q < r)
    (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (size : prefixN a b c d e*(p^t*(q^u*r^v)) < 10^21)
    (hw : (prefixN a b c d e*(p^t*(q^u*r^v))).Weird)
    (deficient : ∀ w ∈ (prefixN a b c d e*(p^t*(q^u*r^v))).properDivisors, w.Deficient)
    (high13 : 0 < a)
    (ok : ∀ x : Fin 6, 0 < x.val → ∀ y z : Fin 5, ∀ l : Fin 5, ∀ k : Fin 4,
      branchTest x.val y.val z.val l.val k.val) : False := by
  let J := prefixN a b c d e
  let V := p^t*(q^u*r^v)
  let n := J*V
  have jp : 0 < J := by unfold J prefixN B valu;positivity
  have Vbig : 1 < V := by
    have ht' := Nat.one_lt_pow ht.ne' pp.one_lt
    exact lt_of_lt_of_le ht' (Nat.le_mul_of_pos_right _
       (Nat.mul_pos (pow_pos qp.pos _) (pow_pos rp.pos _)))
  have np : 0 < n := Nat.mul_pos jp (by omega : 0 < V)
  have sj := sigma_prefix a b c d e
  have se : sigma 1 n = prefixS a b c d e * (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))) :=
    sigma_prime3 pp qp rp cut (by omega) qr
  have defj := deficient_sigma_lt (deficient J (Nat.mem_properDivisors.mpr
    ⟨dvd_mul_right J V,lt_mul_of_one_lt_right jp Vbig⟩))
  unfold J at defj
  rw [sj] at defj
  have cp := small_factors a b c d e pp (by omega)
  have cq := small_factors a b c d e qp (by omega)
  have cr := small_factors a b c d e rp (by omega)
  have ab : 2*n < sigma 1 n := by
    simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hw.1
  have dvd : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have sm : 6 ∣ sigma 1 n := by
    rw [se]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 6 ∣ 24) _) _) _) _) _) _
  have dm : 6 ∣ 2*n := by
    rw [show 6 = 2*3 by decide]
    exact Nat.mul_dvd_mul_left 2 (dvd_trans (by decide : 3 ∣ B) dvd)
  by_cases lo : 31 ≤ sigma 1 n - 2*n
  · have ratio := bound_mul (sigma_bound p t 173 pp (by decide) cut)
      (bound_mul (sigma_bound q u 173 qp (by decide) (by omega))
        (sigma_bound r v 173 rp (by decide) (by omega)))
    have hi := upper_three (m := valu a b c d e) defj ratio
    rw [se] at lo
    apply hw.2
    apply pp_of_sum hw.1
    change ∃ z ⊆ n.properDivisors, ∑ d ∈ z, d = sigma 1 n - 2*n
    rw [se]
    exact coverage a b c d e t u v pp qp rp cut (by omega) qr ht hu hv cp cq cr size _ lo hi
  by_cases low : sigma 1 n - 2*n = 6 ∨ sigma 1 n - 2*n = 18 ∨ sigma 1 n - 2*n = 24
  · exact hw.2 (tiny dvd np hw.1 low)
  have exc : sigma 1 n - 2*n = 12 ∨ sigma 1 n - 2*n = 30 := by omega
  obtain ⟨ha,hb,hc,hd,he,ts⟩ := prefix_bounds (a := a) (b := b) (c := c) (d := d) (e := e)
    cut (by omega) qr ht hu hv size
  have eq : sigma 1 n = 2*J*V+(sigma 1 n - 2*n) := by
    rw [mul_assoc 2];change sigma 1 n = 2*n+(sigma 1 n - 2*n);omega
  rw [se] at eq exc
  exact eq_small pp qp rp cut pq qr ht hu hv cp cq cr sj size deficient eq
    (ok ⟨_,ha⟩ high13 ⟨_,hb⟩ ⟨_,hc⟩ ⟨_,hd⟩ ⟨_,he⟩) ts exc


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem all_checks : ∀ x : Fin 6, 0 < x.val → ∀ y z : Fin 5, ∀ l : Fin 5, ∀ k : Fin 4,
    branchTest x.val y.val z.val l.val k.val := by
  decide +kernel

end Weird71

open Weird71 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H1 := by
  intro xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(p,t),(q,u),(r,v)] =>
    obtain ⟨large,_,pp,_,htp,gap,_,qp,_,hu,gap',_,rp,_,hv,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h13 hs =>
    cases hs with | cons h19 hs =>
    cases hs with | cons h23 hs =>
    cases hs with | cons h31 hs =>
    cases hs with | cons h71 hs =>
    cases hs
    obtain ⟨_,hp3,_,he3⟩ := h3
    obtain ⟨_,hp5,_,he5⟩ := h5
    obtain ⟨_,hp13,he13,_⟩ := h13
    obtain ⟨_,hp19,he19,_⟩ := h19
    obtain ⟨_,hp23,he23,_⟩ := h23
    obtain ⟨_,hp31,he31,_⟩ := h31
    obtain ⟨_,hp71,he71,_⟩ := h71
    have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : 1 ≤ w.2) : ∃ e, w = (p,e+1) :=
      ⟨w.2-1, Prod.ext hw.symm (by dsimp; omega)⟩
    have one (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) (he : (true : Bool) = true → 1 = w.2) : w = (p,1) :=
      Prod.ext hw.symm (he rfl).symm
    cases one _ hp3 he3
    cases one _ hp5 he5
    obtain ⟨x,rfl⟩ := pe _ hp13 (Nat.le_trans (by decide : 1 ≤ 2) he13)
    have high13 : 0 < x := by change 2 ≤ x+1 at he13; omega
    obtain ⟨y,rfl⟩ := pe _ hp19 he19
    obtain ⟨a,rfl⟩ := pe _ hp23 he23
    obtain ⟨b,rfl⟩ := pe _ hp31 he31
    obtain ⟨c,rfl⟩ := pe _ hp71 he71
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have prod : 3^1 * (5^1 * (13^(x+1) * (19^(y+1) * (23^(a+1) *
        (31^(b+1) * (71^(c+1) * (p^t*(q^u*r^v)))))))) =
        prefixN x y a b c * (p^t*(q^u*r^v)) := by unfold prefixN B valu; ring
    rw [prod]
    intro bound weird deficient
    exact certify x y a b c pp qp rp large gap (by omega) htp hu hv bound weird deficient high13 all_checks
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ => simp at hl
