import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H3_R1
import Mathlib

-- Credit: @para1lel
/-
# Four primes after 3², 5², 17 and 29

The proper divisors of 110925 cover [12,106683] by subset sums.
Lift the interval through powers of 5, 17 and 29 and the four new
prime powers. For the last lift we need an upper bound on the largest
prime. Write x, g, k for the first three new primes. Deficiency of
110925xgk gives 50(xg + gk + kx) < xgk. AM-GM yields xgk > 3375000.
Since the whole number is less than 10²¹ this bounds the fourth prime
by 2700000000, enough to lift through its power as well.

A geometric estimate puts the excess below the lifted upper endpoint.
For the only unrepresented excesses E in {2,7,11}, take a prefix J
with divisor sum S and complementary factor z. Use S dividing 2Jz + E
and Jz < 10²¹ to exclude candidates after at most two new prime powers.
We also check geometric bounds, proper-divisor deficiency and 3 ∤ S.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/


namespace FourAfter29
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

private abbrev B : ℕ := 110925
private abbrev T : ℕ := 106683

private lemma covered_base : Covered B.properDivisors 12 T :=
  checkDivSet_sound (specs := [(3,2),(5,2),(17,1),(29,1)])
    (prefLen := 17) (targetSum := 106695) (by decide +kernel)

private lemma res5 : Residues B 5 100 :=
  checkResidues_sound (ds := [1,3,9,17]) (by decide +kernel)
private lemma res17 : Residues B 17 190 :=
  checkResidues_sound (ds := [1,3,5,9,15,25,45,75]) (by decide +kernel)
private lemma res29 : Residues B 29 190 :=
  checkResidues_sound (ds := [1,3,5,9,15,25,45,75]) (by decide +kernel)
private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*12 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 12 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 12 (T*(X*p^e)) := by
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


private def candidates : List ℕ :=
  (List.range' 31 8369).filter fun x => Nat.gcd x (Nat.factorial 30) == 1

private def scan (J S low d : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (10^21 ≤ J*8400*8400^d) && candidates.all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^7*p^d) && (List.range' 1 6).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def fixedN (a b w : ℕ) : ℕ := B * (5^a * 17^b * 29^w)
private def fixedS (a b w : ℕ) : ℕ := 13 * (powerSum 5 (a+2) * (powerSum 17 (b+1)*powerSum 29 (w+1)))

private def lowSum (n s low d : ℕ) : Bool := decide (s * low^d ≤ 2*n*(low-1)^d)

private def ruled (J S : ℕ) : Bool := quick J S 2 && quick J S 7 && quick J S 11

private def stage (n s low : ℕ) : Bool :=
  decide (3 ∣ s) || lowSum n s low 2 || decide (2*n+11 < s) || ruled n s

private def branchTest (a b w : ℕ) : Bool :=
  decide (3 ∣ fixedS a b w) || ruled (fixedN a b w) (fixedS a b w) ||
    scan (fixedN a b w) (fixedS a b w) 31 3 fun J S k =>
      decide (3 ∣ S) || lowSum J S k 3 || ruled J S || scan J S k 2 stage

private lemma ruled_ok {J S E s z : ℕ} (ok : ruled J S = true) (ex : E = 2 ∨ E = 7 ∨ E = 11)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) : False := by
  simp only [ruled, Bool.and_eq_true] at ok
  rcases ex with rfl|rfl|rfl
  · exact quick_ok ok.1.1 pos bound eq
  · exact quick_ok ok.1.2 pos bound eq
  · exact quick_ok ok.2 pos bound eq

private lemma scan_ok {J S low d p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d good = true) (hp : p.Prime) (bound : 31 ≤ p) (lo : low ≤ p)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  rw [scan,Bool.and_eq_true,decide_eq_true_eq] at test
  have pu := Nat.le_self_pow he.ne' p
  have ub : p < 8400 := by
    by_contra! h
    exact (not_le_of_gt sz) (test.1.trans (Nat.mul_le_mul (Nat.mul_le_mul_left J (h.trans pu))
      (Nat.pow_le_pow_left h d)))
  have cop : p.Coprime (Nat.factorial 30) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-31, by omega, by omega⟩,cop⟩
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

private lemma fixed_ratio (a b w : ℕ) :
    fixedS a b w * (9 * (4 * (16 * 28))) ≤ fixedN a b w * (13 * (5 * (17 * 29))) := by
  have h₅ := sigma_bound 5 (a+2) 5 (by decide) (by decide) (by decide)
  have h₇ := sigma_bound 17 (b+1) 17 (by decide) (by decide) (by decide)
  have h₉ := sigma_bound 29 (w+1) 29 (by decide) (by decide) (by decide)
  have h := bound_mul (show 13*9 ≤ 9*13 by decide) (bound_mul h₅ (bound_mul h₇ h₉))
  rw [powerSum_eq_sigma (by decide : Nat.Prime 5),powerSum_eq_sigma (by decide : Nat.Prime 17),
    powerSum_eq_sigma (by decide : Nat.Prime 29)] at h
  have hn : 9*(5^(a+2)*(17^(b+1)*29^(w+1))) = fixedN a b w := by unfold fixedN B;ring
  rw [hn] at h
  exact h

private lemma sigma_total {a b w x g k m i c f e : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) :
    sigma 1 (fixedN a b w * (x^i*(g^c*(k^f*m^e)))) = fixedS a b w * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))) := by
  let l : List (ℕ × ℕ) := [(3,2),(5,a+2),(17,b+1),(29,w+1),(x,i),(g,c),(k,f),(m,e)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,by decide,xp,gp,kp,mp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma (by decide : Nat.Prime 17),powerSum_eq_sigma (by decide : Nat.Prime 29)] at eq
  have hn : fixedN a b w * (x^i*(g^c*(k^f*m^e))) = 3^2*(5^(a+2)*((17^(b+1)*29^(w+1))*(x^i*(g^c*(k^f*m^e))))) := by
    unfold fixedN B;ring
  rw [hn, mul_assoc (17^(b+1)), eq]
  change 13 * (powerSum 5 (a+2) * (powerSum 17 (b+1) * (powerSum 29 (w+1) * _))) = _
  unfold fixedS;ac_rfl

private lemma excess_upper {a b w x g k m i c f e : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m) :
    fixedS a b w * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))) - 2*(fixedN a b w * (x^i*(g^c*(k^f*m^e)))) ≤ T*(5^a*17^b*29^w*(x^i*(g^c*(k^f*m^e)))) := by
  have bound := bound_mul (fixed_ratio a b w)
    (bound_mul (sigma_bound x i 31 xp (by omega) (by omega))
      (bound_mul (sigma_bound g c 31 gp (by omega) (by omega))
      (bound_mul (sigma_bound k f 31 kp (by omega) (by omega))
      (sigma_bound m e 31 mp (by omega) (by omega)))))
  unfold fixedN B at *
  rw [mul_assoc 110925] at bound ⊢
  unfold T
  norm_num at bound
  omega

private lemma first_small {a b w x g k m i c f e : ℕ}
    (xp : x.Prime)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (ab : 2*(fixedN a b w * (x^i*(g^c*(k^f*m^e)))) < fixedS a b w * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))) : x ≤ 999 := by
  by_contra! hx
  have bound := bound_mul (fixed_ratio a b w)
    (bound_mul (sigma_bound x i 1000 xp (by omega) (by omega))
      (bound_mul (sigma_bound g c 1000 gp (by omega) (by omega))
      (bound_mul (sigma_bound k f 1000 kp (by omega) (by omega))
      (sigma_bound m e 1000 mp (by omega) (by omega)))))
  norm_num at bound
  omega

private lemma triple_geom (x y z : ℕ) : 27*x*y*z ≤ (x+y+z)^3 := by
  have aux (a b c : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
      27*a*b*c ≤ (a+b+c)^3 := by
    have eq : 2*((a+b+c)^3-27*a*b*c) =
        (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2) +
        6*(a*(b-c)^2+b*(a-c)^2+c*(a-b)^2) := by ring
    have p : 0 ≤ (a+b+c)*((a-b)^2+(b-c)^2+(c-a)^2) +
        6*(a*(b-c)^2+b*(a-c)^2+c*(a-b)^2) := by positivity
    omega
  exact_mod_cast aux x y z (by positivity) (by positivity) (by positivity)

private lemma triple_product {m p q : ℕ}
    (defi : 217620*((m+1)*((p+1)*(q+1))) < 2*(110925*(m*(p*q)))) :
    3375000 < m*(p*q) := by
  let d := m*(p*q)
  let S := m*p+p*q+q*m
  have low : d+S ≤ (m+1)*((p+1)*(q+1)) := by unfold d S; nlinarith
  have high := lt_of_le_of_lt (Nat.mul_le_mul_left 217620 low) defi
  have bound : 50*S < d := by omega
  have h := triple_geom (m*p) (p*q) (q*m)
  rw [show 27*(m*p)*(p*q)*(q*m) = 27*d^2 by unfold d; ring] at h
  have cmp : 3375000*d^2 ≤ (50*S)^3 := by
    rw [mul_pow 50 S 3]
    exact (show 3375000*d^2 = 50^3*(27*d^2) by ring).le.trans (Nat.mul_le_mul_left _ h)
  have lt := lt_of_le_of_lt cmp (Nat.pow_lt_pow_left bound (by decide : (3:ℕ) ≠ 0))
  rw [show d^3 = d*d^2 by ring] at lt
  exact Nat.lt_of_mul_lt_mul_right lt
private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma base_lower (a b w : ℕ) : 110925 ≤ fixedN a b w :=
  Nat.le_mul_of_pos_right _ (by positivity)

private lemma not_in_base (a b w p : ℕ) (pp : p.Prime) (hp : 29 < p) : p.Coprime (fixedN a b w) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ 29) : p.Coprime q :=
    pp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt (hq.trans_lt hp) (Nat.le_of_dvd pos h))
  change p.Coprime ((9*(25*(17*29)))*(5^a*17^b*29^w))
  exact ((f 9 (by decide) (by decide)).mul_right
    ((f 25 (by decide) (by decide)).mul_right ((f 17 (by decide) (by decide)).mul_right (f 29 (by decide) (by decide))))).mul_right
    ((((f 5 (by decide) (by decide)).pow_right a).mul_right ((f 17 (by decide) (by decide)).pow_right b)).mul_right ((f 29 (by decide) (by decide)).pow_right w))

set_option maxHeartbeats 1200000 in
private lemma coverage {a b w x g k m i c f e : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (size : fixedN a b w * (x^i*(g^c*(k^f*m^e))) < 10^21)
    (small : x ≤ 999)
    (deficient : ∀ d ∈ (fixedN a b w * (x^i*(g^c*(k^f*m^e)))).properDivisors, d.Deficient) :
    Covered (fixedN a b w * (x^i*(g^c*(k^f*m^e)))).properDivisors 12 (T*(5^a*17^b*29^w*(x^i*(g^c*(k^f*m^e))))) := by
  have base := base_lower a b w
  have L0 : 31 ≤ x^i := (show 31 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 31 ≤ g^c := (show 31 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 31 ≤ k^f := (show 31 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 31 ≤ m^e := (show 31 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have xi := Nat.le_self_pow hi.ne' x
  have gc := Nat.le_self_pow hc.ne' g
  have kf := Nat.le_self_pow hf.ne' k
  have low : 3375000 < x*(g*k) := by
    have mem : B*(x*(g*k)) ∈ (fixedN a b w * (x^i*(g^c*(k^f*m^e)))).properDivisors := by
      rw [Nat.mem_properDivisors]
      constructor
      · exact Nat.mul_dvd_mul (dvd_mul_right _ _) (Nat.mul_dvd_mul (dvd_pow_self _ hi.ne')
          (Nat.mul_dvd_mul (dvd_pow_self _ hc.ne') (dvd_mul_of_dvd_left (dvd_pow_self _ hf.ne') _)))
      · have lt : k < k^f*m^e := kf.trans_lt
          (lt_mul_of_one_lt_right (pow_pos kp.pos _) (Nat.one_lt_pow he.ne' mp.one_lt))
        exact Nat.mul_lt_mul_of_le_of_lt base
          (Nat.mul_lt_mul_of_le_of_lt xi (Nat.mul_lt_mul_of_le_of_lt gc lt (pow_pos gp.pos c)) (pow_pos xp.pos i)) (by omega)
    have d := deficient_sigma_lt (deficient _ mem)
    have sig := sigma_total (w:=0) (a:=0) (b:=0) (i:=1) (c:=1) (f:=1) (e:=0)
      xp xl gp gl kp kl mp ml
    rw [show fixedN 0 0 0 = B by decide, show fixedS 0 0 0 = 217620 by decide,
      pow_zero,isMultiplicative_sigma.map_one,mul_one, powerSum_eq_sigma xp,
      powerSum_eq_sigma gp,powerSum_eq_sigma kp] at sig
    simp only [pow_one,powerSum,one_mul,mul_one] at sig
    rw [sig] at d
    exact triple_product d
  have last : 3375000 ≤ x^i*(g^c*k^f) := low.le.trans (Nat.mul_le_mul xi (Nat.mul_le_mul gc kf))
  have ub3 : m ≤ 2700000000 := by
    have sz := size
    rw [← mul_assoc (g^c), ← mul_assoc (x^i)] at sz
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul last (Nat.le_self_pow he.ne' m))).trans_lt sz
    omega
  have C0 : Covered (fixedN a b w).properDivisors 12 (T*(5^a*17^b*29^w)) := by
    have h := grow (X:=1) (by decide) (by decide) res5 (by decide) (by simpa using covered_base) a
    simp only [one_mul] at h
    have r := grow (by positivity) (by decide) res17 (by decide) h b
    exact grow (by positivity) (by decide) res29 (by decide) r w
  have P0 : 0 < fixedN a b w := by omega
  have V0 : 1 ≤ 5^a*17^b*29^w := Nat.mul_pos (by positivity) (by positivity)
  have D0 := (not_in_base a b w x xp (by omega))
  have C1 := cover_mul_fresh_pow P0 xp.pos (by decide : 1 ≤ 12)
    (xp.coprime_iff_not_dvd.mp D0) C0 (by unfold T; omega) i
  have P1 := Nat.mul_pos P0 (pow_pos xp.pos i)
  have V1 := Nat.mul_le_mul V0 L0
  have ub1 : g ≤ 66300 := by
    by_contra! h
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul ((show 66301 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 66301 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show 66301 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)))))).trans_lt size
    exact absurd no (by decide)
  have D1 := ((not_in_base a b w g gp (by omega)).mul_right
      (((Nat.coprime_primes gp xp).mpr (by omega)).pow_right i))
  have C2 := cover_mul_fresh_pow P1 gp.pos (by decide : 1 ≤ 12)
    (gp.coprime_iff_not_dvd.mp D1) C1 (by unfold T; simp only [mul_assoc] at V1 ⊢;omega) c
  have P2 := Nat.mul_pos P1 (pow_pos gp.pos c)
  have V2 := Nat.mul_le_mul V1 L1
  have ub2 : k ≤ 3063000 := by
    by_contra! h
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul ((show 3063001 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show 3063001 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)))))).trans_lt size
    exact absurd no (by decide)
  have D2 := (((not_in_base a b w k kp (by omega)).mul_right
      (((Nat.coprime_primes kp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c))
  have C3 := cover_mul_fresh_pow P2 kp.pos (by decide : 1 ≤ 12)
    (kp.coprime_iff_not_dvd.mp D2) C2 (by unfold T; simp only [mul_assoc] at V2 ⊢;omega) f
  have P3 := Nat.mul_pos P2 (pow_pos kp.pos f)
  have V3 := Nat.mul_le_mul V0 last
  have D3 := ((((not_in_base a b w m mp (by omega)).mul_right
      (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f))
  have C4 := cover_mul_fresh_pow P3 mp.pos (by decide : 1 ≤ 12)
    (mp.coprime_iff_not_dvd.mp D3) C3 (by unfold T; simp only [mul_assoc] at V3 ⊢;omega) e
  simpa only [mul_assoc] using C4

private def divisors : List ℕ := [1,3,5,9,15,25]

private lemma small_sum (E : ℕ) (sm : E < 12) (n2 : ¬(E = 2 ∨ E = 7 ∨ E = 11)) :
    ∃ t ⊆ B.properDivisors, ∑ d ∈ t, d = E := by
  have test : ∀ e : Fin 12, ¬(e.val = 2 ∨ e.val = 7 ∨ e.val = 11) →
      (subsetMask divisors).testBit e.val = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup (by decide : strictlyInc divisors = true))
    (test ⟨E,sm⟩ n2)
  refine ⟨t,?_,hs⟩
  intro d hd
  have valid : ∀ v ∈ divisors, B % v = 0 ∧ v < B := by decide
  have dv := valid d (List.mem_toFinset.mp (ht hd))
  exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero dv.1,dv.2⟩

private lemma lowSum_ok {J S lo d z s : ℕ}
    (bad : lowSum J S lo d = true) (lb : 1 < lo)
    (ab : 2*(J*z) < S*s) (lim : s*(lo-1)^d ≤ z*lo^d) : False := by
  have h := bound_mul (of_decide_eq_true bad : S*lo^d ≤ 2*J*(lo-1)^d) lim
  rw [mul_comm (lo^d),mul_comm ((lo-1)^d) (lo^d)] at h
  have hpos : 0 < lo^d*((lo-1)^d) := by
    have : 0 < lo-1 := by omega
    positivity
  rw [← mul_assoc 2] at ab
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right ab hpos)) h

private lemma fixed_exponents {a b w : ℕ} (bound : fixedN a b w*31^4 < 10^21) : a < 15 ∧ b < 9 ∧ w < 7 := by
  unfold fixedN B at bound
  have ap : 0 < 5^a := by positivity
  have bp : 0 < 17^b := by positivity
  have wp : 0 < 29^w := by positivity
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have ha := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans ((Nat.le_mul_of_pos_right (5^a) bp).trans (Nat.le_mul_of_pos_right _ wp))
    omega
  · by_contra! h
    have hb := (Nat.pow_le_pow_right (by decide : 0 < 17) h).trans ((Nat.le_mul_of_pos_left (17^b) ap).trans (Nat.le_mul_of_pos_right _ wp))
    omega
  · by_contra! h
    have hw := (Nat.pow_le_pow_right (by decide : 0 < 29) h).trans (Nat.le_mul_of_pos_left (29^w) (Nat.mul_pos ap bp))
    omega

set_option maxHeartbeats 1700000 in
private lemma scan_excludes {a b w x g k m i c f e E : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (size : fixedN a b w * (x^i*(g^c*(k^f*m^e))) < 10^21)
    (ab : 2*(fixedN a b w * (x^i*(g^c*(k^f*m^e)))) < fixedS a b w * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))))
    (deficient : ∀ d ∈ (fixedN a b w * (x^i*(g^c*(k^f*m^e)))).properDivisors, d.Deficient)
    (ok : ∀ a : Fin 15, ∀ b : Fin 9, ∀ w : Fin 7, branchTest a.val b.val w.val = true) (ex : E = 2 ∨ E = 7 ∨ E = 11)
    (eq : fixedS a b w * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))) = 2*(fixedN a b w * (x^i*(g^c*(k^f*m^e)))) + E) : False := by
  have three : 3 ∣ fixedN a b w * (x^i*(g^c*(k^f*m^e))) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ B) _) _
  have not3 : ¬ 3 ∣ fixedS a b w * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))) := by omega
  have nd0 : ¬ 3 ∣ fixedS a b w := fun h => not3 (dvd_mul_of_dvd_left h _)
  have L0 : 31 ≤ x^i := (show 31 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 31 ≤ g^c := (show 31 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 31 ≤ k^f := (show 31 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 31 ≤ m^e := (show 31 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have sz0 := (Nat.mul_le_mul_left (fixedN a b w) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 L3)))).trans_lt size
  obtain ⟨ha,hb,hw⟩ := fixed_exponents sz0
  have test0 := ok ⟨a,ha⟩ ⟨b,hb⟩ ⟨w,hw⟩
  simp only [branchTest, Bool.or_eq_true, decide_eq_true_eq, nd0, false_or] at test0
  have test0 := test0.resolve_left (by
    intro h
    apply ruled_ok (s:=(sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))) h ex (by have := base_lower a b w;omega) size
    simpa only [mul_assoc] using eq)
  have small1 : (fixedN a b w*x^i) * (g^c*(k^f*m^e)) < 10^21 := by
    simpa only [mul_assoc] using size
  have size1 : (fixedN a b w*x^i)*x^3 < 10^21 := by
    have h := (Nat.mul_le_mul ((show x ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show x ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show x ≤ m by omega).trans (Nat.le_self_pow he.ne' m))))
    have h' : x^3 ≤ (g^c*(k^f*m^e)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small1
  have test1 := scan_ok test0 xp (by omega) xl hi size1
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test1
  have nd1 : ¬ 3 ∣ (fixedS a b w*sigma 1 (x^i)) := by
    intro bad
    apply not3
    simpa only [mul_assoc] using dvd_mul_of_dvd_left bad (sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))
  have high1 : lowSum (fixedN a b w*x^i) (fixedS a b w*sigma 1 (x^i)) (x+2) 3 ≠ true := by
    intro low
    have up := (bound_mul (sigma_bound g c (x+2) gp (by omega) (by omega)) (bound_mul (sigma_bound k f (x+2) kp (by omega) (by omega)) (sigma_bound m e (x+2) mp (by omega) (by omega))))
    apply lowSum_ok low (by omega) (z:=(g^c*(k^f*m^e))) (s:=(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))
    · simpa only [mul_assoc] using ab
    · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using up
  have hq1 : ruled (fixedN a b w*x^i) (fixedS a b w*sigma 1 (x^i)) ≠ true := by
    intro h
    apply ruled_ok (s:=(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))) h ex _ small1
    · simpa only [mul_assoc] using eq
    · unfold fixedN B
      have := xp.pos
      positivity
  have test1 := test1.resolve_left (not_or.mpr ⟨not_or.mpr ⟨nd1,high1⟩,hq1⟩)
  have small2 : (fixedN a b w*x^i*g^c) * (k^f*m^e) < 10^21 := by
    simpa only [mul_assoc] using size
  have size2 : (fixedN a b w*x^i*g^c)*g^2 < 10^21 := by
    have h := (Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m)))
    have h' : g^2 ≤ (k^f*m^e) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small2
  have test2 := scan_ok test1 gp (by omega) gl hc size2
  simp only [stage, Bool.or_eq_true,decide_eq_true_eq] at test2
  have nd2 : ¬ 3 ∣ (fixedS a b w*sigma 1 (x^i)*sigma 1 (g^c)) := by
    intro bad
    apply not3
    simpa only [mul_assoc] using dvd_mul_of_dvd_left bad (sigma 1 (k^f)*sigma 1 (m^e))
  have high2 : lowSum (fixedN a b w*x^i*g^c) (fixedS a b w*sigma 1 (x^i)*sigma 1 (g^c)) (g+2) 2 ≠ true := by
    intro low
    have up := (bound_mul (sigma_bound k f (g+2) kp (by omega) (by omega)) (sigma_bound m e (g+2) mp (by omega) (by omega)))
    apply lowSum_ok low (by omega) (z:=(k^f*m^e)) (s:=(sigma 1 (k^f)*sigma 1 (m^e)))
    · simpa only [mul_assoc] using ab
    · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using up
  have sufficient : ¬ 2*(fixedN a b w*x^i*g^c)+11 < fixedS a b w*sigma 1 (x^i)*sigma 1 (g^c) := by
    let J := fixedN a b w*x^i*g^c
    have jp : 0 < J := by
      unfold J fixedN B
      have := xp.pos
      have := gp.pos
      positivity
    have lt : 1 < k^f*m^e := lt_of_lt_of_le (Nat.one_lt_pow hf.ne' kp.one_lt)
      (Nat.le_mul_of_pos_right _ (pow_pos mp.pos e))
    have mem : J ∈ (fixedN a b w * (x^i*(g^c*(k^f*m^e)))).properDivisors := by
      rw [← mul_assoc (x^i), ← mul_assoc (fixedN a b w), ← mul_assoc (fixedN a b w), Nat.mem_properDivisors]
      exact ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right jp lt⟩
    have limit := deficient_sigma_lt (deficient _ mem)
    have sig := sigma_total (w:=w) (a:=a) (b:=b) (i:=i) (c:=c) (f:=0) (e:=0) xp xl gp gl kp kl mp ml
    simp only [pow_zero, isMultiplicative_sigma.map_one, mul_one, ← mul_assoc] at sig
    unfold J at limit
    rw [sig] at limit
    omega
  have hq2 : ruled (fixedN a b w*x^i*g^c) (fixedS a b w*sigma 1 (x^i)*sigma 1 (g^c)) ≠ true := by
    intro h
    apply ruled_ok (s:=(sigma 1 (k^f)*sigma 1 (m^e))) h ex _ small2
    · simpa only [mul_assoc] using eq
    · unfold fixedN B
      have := xp.pos
      have := gp.pos
      positivity
  exact hq2 (test2.resolve_left (not_or.mpr ⟨not_or.mpr ⟨nd2,high2⟩,sufficient⟩))

set_option maxHeartbeats 1100000 in
private lemma certify {a b w x g k m i c f e : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (size : fixedN a b w * (x^i*(g^c*(k^f*m^e))) < 10^21)
    (hw : (fixedN a b w * (x^i*(g^c*(k^f*m^e)))).Weird)
    (deficient : ∀ d ∈ (fixedN a b w * (x^i*(g^c*(k^f*m^e)))).properDivisors, d.Deficient)
    (ok : ∀ a : Fin 15, ∀ b : Fin 9, ∀ w : Fin 7, branchTest a.val b.val w.val = true) : False := by
  let n := fixedN a b w * (x^i*(g^c*(k^f*m^e)))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = fixedS a b w * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e)))) := sigma_total xp xl gp gl kp kl mp ml
  have ab' := ab
  rw [eq] at ab'
  have small := first_small xp gp gl kp kl mp ml ab'
  have cv := coverage xp xl hi gp gl hc kp kl hf mp ml he size small deficient
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ T*(5^a*17^b*29^w*(x^i*(g^c*(k^f*m^e)))) := by
    unfold E
    rw [eq]
    exact excess_upper xp xl gp gl kp kl mp ml
  by_cases L : 12 ≤ E
  · exact cv E L bound
  have dv : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have avoid : ¬(E = 2 ∨ E = 7 ∨ E = 11) := by
    intro h
    apply scan_excludes xp xl hi gp gl hc kp kl hf mp ml he size ab' deficient ok h
    rw [← eq]
    change sigma 1 n = 2*n+E
    unfold E;omega
  obtain ⟨D,hD,hs⟩ := small_sum E (by omega) avoid
  exact ⟨D,Finset.Subset.trans hD (properDivisors_mono dv ha.pos),hs⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : ∀ a : Fin 15, ∀ b : Fin 9, ∀ w : Fin 7, branchTest a.val b.val w.val := by
  decide +kernel

end FourAfter29

open FourAfter29

set_option maxHeartbeats 1600000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H3_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H3_R1.H1
  intro closes xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(x,i),(g,c),(k,f),(m,e)] =>
    obtain ⟨xl,_,xp,_,hi,gl,_,gp,_,hc,kl,_,kp,_,hf,ml,_,mp,_,he,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h17 hs =>
    cases hs with | cons h29 hs =>
    cases hs
    have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
      Prod.ext hw.symm (he rfl).symm
    have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
      ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := pe _ h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h17.2.1 h17.2.2.1
    obtain ⟨w,rfl⟩ := pe _ h29.2.1 h29.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^2*(5^(a+2)*(17^(b+1)*(29^(w+1)*(x^i*(g^c*(k^f*m^e)))))) = fixedN a b w * (x^i*(g^c*(k^f*m^e))) := by
      unfold fixedN B;ring
    rw [pack]
    intro size weird deficient
    exact certify xp xl hi gp gl hc kp kl hf mp ml he size weird deficient checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

