import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @para1lel
/-
# Seven primes at least 43 after 3², 5², 31

The proper divisors of 6975 represent every sum in [68,5853].
First lift this interval through the additional powers of 5 and 31.
A geometric bound gives x ≤ 123 for the first new prime x. The
proper divisor 31x fills the gap between the original interval and
sums obtained using multiples of x and residue representatives.
All further lifts use size bounds alone.

At least one of the last four primes occurs only once. If 31 is
repeated, then one of the first three new primes also occurs only
once. Thus the divisor sum is divisible by 4 and the excess is 2
modulo 4. Below 68 the only exceptions are 2 and 22. For these
excesses no partial divisor sum can be divisible by 3. Enumerate
up to four new prime powers. For prefix J and divisor sum S, a
remaining factor z must satisfy S ∣ 2Jz + E and Jz < 10²¹.
A modular multiplier eliminates each remaining possibility.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/


namespace SevenFrom43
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

private abbrev B : ℕ := 6975
private abbrev T : ℕ := 5853

private lemma first_lift {n x Y : ℕ} (big : 6975 ≤ n) (dvd : 31 ∣ n)
    (xp : x.Prime) (xl : 43 ≤ x) (xs : x ≤ 123) (hnd : ¬ x ∣ n)
    (large : T ≤ Y) (cov : Covered n.properDivisors 68 Y) (i : ℕ) :
    Covered (n * x ^ i).properDivisors 68 (Y * x ^ i) := by
  have pos : 0 < n := by omega
  have step : 68+x-1 ≤ Y := by unfold T at large;omega
  have res := residues_of_cover xp.pos hnd step cov
  cases i with
  | zero => simpa using cov
  | succ i =>
    have p := Nat.mul_pos pos xp.pos
    have first : Covered (n*x).properDivisors 68 (Y*x) := by
      apply cover_mul pos xp.pos res cov
      intro y yl yu
      obtain ⟨s,hs,eq⟩ := cov (y-31*x) (by unfold T at large;omega) (by unfold T at large;omega)
      have nd : 31*x ∉ s := by
        intro h
        exact hnd ((dvd_mul_left x 31).trans (Nat.mem_properDivisors.mp (hs h)).1)
      have mem : 31*x ∈ (n*x).properDivisors :=
        Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul dvd (dvd_refl x), Nat.mul_lt_mul_of_pos_right (by omega) xp.pos⟩
      refine ⟨insert (31*x) s, Finset.insert_subset mem (hs.trans (properDivisors_mono (dvd_mul_right n x) p)),?_⟩
      rw [Finset.sum_insert nd, eq]
      unfold T at large
      omega
    rw [pow_succ',← mul_assoc,← mul_assoc]
    have ybig := Nat.mul_le_mul large xl
    exact cover_mul_pow p xp.pos (residues_mono (dvd_mul_right n x) p res) first (by unfold T at ybig;omega) i

private lemma covered_base : Covered B.properDivisors 68 T :=
  checkDivSet_sound (specs := [(3,2),(5,2),(31,1)])
    (prefLen := 17) (targetSum := 5921) (by decide +kernel)

private lemma res5 : Residues B 5 100 :=
  checkResidues_sound (ds := [1,3,9,31]) (by decide +kernel)
private lemma res31 : Residues B 31 150 :=
  checkResidues_sound (ds := [1,3,5,9,15,25,45,75]) (by decide +kernel)
private lemma grow {X p A : ℕ} (xp : 0 < X) (hp : 0 < p)
    (res : Residues B p A) (size : p*68 + A ≤ T+1)
    (cov : Covered (B*X).properDivisors 68 (T*X)) (e : ℕ) :
    Covered (B*(X*p^e)).properDivisors 68 (T*(X*p^e)) := by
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
  (List.range' 31 969).filter fun x => Nat.gcd x (Nat.factorial 30) == 1

private def scan (J S low d : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  decide (10^21 ≤ J*1000*1000^d) && candidates.all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^5*p^d) && (List.range' 1 4).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def fixedN (a b : ℕ) : ℕ := B * (5^a * 31^b)
private def fixedS (a b : ℕ) : ℕ := 13 * (powerSum 5 (a+2) * powerSum 31 (b+1))

private def lowSum (n s low d : ℕ) : Bool := decide (s * low^d ≤ 2*n*(low-1)^d)

private def last (n s low : ℕ) : Bool :=
  decide (3 ∣ s) || lowSum n s low 3 ||
    ([2,22] : List ℕ).all fun E => quick n s E

private def stage (n s low : ℕ) : Bool :=
  decide (3 ∣ s) || lowSum n s low 4 ||
    (([2,22] : List ℕ).all fun E => quick n s E) || scan n s low 3 last

private def middle (n s low : ℕ) : Bool :=
  decide (3 ∣ s) || lowSum n s low 5 || scan n s low 4 stage

private def branchTest (a b : ℕ) : Bool :=
  decide (3 ∣ fixedS a b) ||
    scan (fixedN a b) (fixedS a b) 43 6 fun J S k =>
      decide (3 ∣ S) || lowSum J S k 6 || scan J S k 5 middle

private lemma scan_ok {J S low d p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d good = true) (hp : p.Prime) (bound : 31 ≤ p) (lo : low ≤ p)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  rw [scan,Bool.and_eq_true,decide_eq_true_eq] at test
  have pu := Nat.le_self_pow he.ne' p
  have ub : p < 1000 := by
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
  have es : e < 5 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 4 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)

private lemma fixed_ratio (a b : ℕ) :
    fixedS a b * (9 * (4 * 30)) ≤ fixedN a b * (13 * (5 * 31)) := by
  have h₅ := sigma_bound 5 (a+2) 5 (by decide) (by decide) (by decide)
  have h₇ := sigma_bound 31 (b+1) 31 (by decide) (by decide) (by decide)
  have h := bound_mul (show 13*9 ≤ 9*13 by decide) (bound_mul h₅ h₇)
  rw [powerSum_eq_sigma (by decide : Nat.Prime 5),powerSum_eq_sigma (by decide : Nat.Prime 31)] at h
  have hn : 9*(5^(a+2)*31^(b+1)) = fixedN a b := by unfold fixedN B;ring
  rw [hn] at h
  exact h

private lemma sigma_total {a b x g k m p q r i c f e t u v : ℕ}
    (xp : x.Prime) (xl : 43 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p)
    (qp : q.Prime) (ql : p+2 ≤ q)
    (rp : r.Prime) (rl : q+2 ≤ r) :
    sigma 1 (fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))) = fixedS a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))) := by
  let l : List (ℕ × ℕ) := [(3,2),(5,a+2),(31,b+1),(x,i),(g,c),(k,f),(m,e),(p,t),(q,u),(r,v)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,xp,gp,kp,mp,pp,qp,rp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 5),
    powerSum_eq_sigma (by decide : Nat.Prime 31)] at eq
  have hn : fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) = 3^2*(5^(a+2)*(31^(b+1)*(x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))))) := by
    unfold fixedN B;ring
  rw [hn, eq]
  change 13 * (powerSum 5 (a+2) * (powerSum 31 (b+1) * _)) = _
  unfold fixedS;ac_rfl

private lemma first_small {a b x g k m p q r i c f e t u v : ℕ}
    (xp : x.Prime)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p)
    (qp : q.Prime) (ql : p+2 ≤ q)
    (rp : r.Prime) (rl : q+2 ≤ r)
    (ab : 2*(fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))) < fixedS a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))))))) : x ≤ 123 := by
  by_contra! hx
  have bound := bound_mul (fixed_ratio a b)
    (bound_mul (sigma_bound x i 124 xp (by omega) (by omega))
      (bound_mul (sigma_bound g c 124 gp (by omega) (by omega))
      (bound_mul (sigma_bound k f 124 kp (by omega) (by omega))
      (bound_mul (sigma_bound m e 124 mp (by omega) (by omega))
      (bound_mul (sigma_bound p t 124 pp (by omega) (by omega))
      (bound_mul (sigma_bound q u 124 qp (by omega) (by omega))
      (sigma_bound r v 124 rp (by omega) (by omega))))))))
  norm_num at bound
  omega

private lemma excess_upper {a b x g k m p q r i c f e t u v : ℕ}
    (xp : x.Prime) (xl : 43 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p)
    (qp : q.Prime) (ql : p+2 ≤ q)
    (rp : r.Prime) (rl : q+2 ≤ r) :
    fixedS a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))) - 2*(fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))) ≤ T*(5^a*31^b*(x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))) := by
  have bound := bound_mul (fixed_ratio a b)
    (bound_mul (sigma_bound x i 31 xp (by omega) (by omega))
      (bound_mul (sigma_bound g c 31 gp (by omega) (by omega))
      (bound_mul (sigma_bound k f 31 kp (by omega) (by omega))
      (bound_mul (sigma_bound m e 31 mp (by omega) (by omega))
      (bound_mul (sigma_bound p t 31 pp (by omega) (by omega))
      (bound_mul (sigma_bound q u 31 qp (by omega) (by omega))
      (sigma_bound r v 31 rp (by omega) (by omega))))))))
  unfold fixedN B at *
  rw [mul_assoc 6975] at bound ⊢
  unfold T
  norm_num at bound
  omega

private lemma base_lower (a b : ℕ) : 6975 ≤ fixedN a b :=
  Nat.le_mul_of_pos_right _ (by positivity)

private lemma not_in_base (a b p : ℕ) (pp : p.Prime) (hp : 31 < p) : p.Coprime (fixedN a b) := by
  have f (q : ℕ) (pos : 0 < q) (hq : q ≤ 31) : p.Coprime q :=
    pp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt (hq.trans_lt hp) (Nat.le_of_dvd pos h))
  change p.Coprime ((9*(25*31))*(5^a*31^b))
  exact ((f 9 (by decide) (by decide)).mul_right
    ((f 25 (by decide) (by decide)).mul_right (f 31 (by decide) (by decide)))).mul_right
    (((f 5 (by decide) (by decide)).pow_right a).mul_right ((f 31 (by decide) (by decide)).pow_right b))

set_option maxHeartbeats 1200000 in
private lemma coverage {a b x g k m p q r i c f e t u v : ℕ}
    (xp : x.Prime) (xl : 43 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (qp : q.Prime) (ql : p+2 ≤ q) (hu : 0 < u)
    (rp : r.Prime) (rl : q+2 ≤ r) (hv : 0 < v)
    (small : x ≤ 123) (size : fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) < 10^21) :
    Covered (fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))).properDivisors 68 (T*(5^a*31^b*(x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))))) := by
  have base := base_lower a b
  have L0 : 43 ≤ x^i := (show 43 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 33 ≤ g^c := (show 33 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 35 ≤ k^f := (show 35 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 37 ≤ m^e := (show 37 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 39 ≤ p^t := (show 39 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have L5 : 41 ≤ q^u := (show 41 ≤ q by omega).trans (Nat.le_self_pow hu.ne' q)
  have L6 : 43 ≤ r^v := (show 43 ≤ r by omega).trans (Nat.le_self_pow hv.ne' r)
  have C0 : Covered (fixedN a b).properDivisors 68 (T*(5^a*31^b)) := by
    have h := grow (X:=1) (by decide) (by decide) res5 (by decide) (by simpa using covered_base) a
    simp only [one_mul] at h
    exact grow (by positivity) (by decide) res31 (by decide) h b
  have P0 : 0 < fixedN a b := by omega
  have V0 : 1 ≤ 5^a*31^b := by exact Nat.mul_pos (by positivity) (by positivity)
  have D0 := (not_in_base a b x xp (by omega))
  have div : 31 ∣ fixedN a b := dvd_mul_of_dvd_left (by decide : 31 ∣ B) _
  have C1 := first_lift base div xp xl small (xp.coprime_iff_not_dvd.mp D0)
    (Nat.le_mul_of_pos_right T V0) C0 i
  have P1 := Nat.mul_pos P0 (pow_pos xp.pos i)
  have V1 := Nat.mul_le_mul V0 L0
  have ub1 : g ≤ 450 := by
    have hg (u w : ℕ) (h : g ≤ u) (pw : 0 < w) : g ≤ u^w := h.trans (Nat.le_self_pow pw.ne' u)
    by_contra! no
    have big (u w : ℕ) (h : g ≤ u) (pw : 0 < w) := (show 451 ≤ g by omega).trans (hg u w h pw)
    have contra := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul (big g c (by omega) hc) (Nat.mul_le_mul (big k f (by omega) hf) (Nat.mul_le_mul (big m e (by omega) he) (Nat.mul_le_mul (big p t (by omega) ht) (Nat.mul_le_mul (big q u (by omega) hu) (big r v (by omega) hv)))))))).trans_lt size
    exact absurd contra (by decide)
  have D1 := ((not_in_base a b g gp (by omega)).mul_right
      (((Nat.coprime_primes gp xp).mpr (by omega)).pow_right i))
  have C2 := cover_mul_fresh_pow P1 gp.pos (by decide : 1 ≤ 68)
    (gp.coprime_iff_not_dvd.mp D1) C1 (by unfold T; simp only [mul_assoc] at V1 ⊢;omega) c
  have P2 := Nat.mul_pos P1 (pow_pos gp.pos c)
  have V2 := Nat.mul_le_mul V1 L1
  have ub2 : k ≤ 70000 := by
    by_contra! hk
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul ((show 70001 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 70001 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) (Nat.mul_le_mul L4 (Nat.mul_le_mul L5 L6))))))).trans_lt size
    exact absurd no (by decide)
  have D2 := (((not_in_base a b k kp (by omega)).mul_right
      (((Nat.coprime_primes kp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c))
  have C3 := cover_mul_fresh_pow P2 kp.pos (by decide : 1 ≤ 68)
    (kp.coprime_iff_not_dvd.mp D2) C2 (by unfold T; simp only [mul_assoc] at V2 ⊢;omega) f
  have P3 := Nat.mul_pos P2 (pow_pos kp.pos f)
  have V3 := Nat.mul_le_mul V2 L2
  have ub3 : m ≤ 2500000 := by
    by_contra! h
    have big (z w : ℕ) (hz : m ≤ z) (hw : 0 < w) : 2500001 ≤ z^w :=
      (show 2500001 ≤ z by omega).trans (Nat.le_self_pow hw.ne' z)
    have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2
      (Nat.mul_le_mul (big m e (by omega) he) (Nat.mul_le_mul (big p t (by omega) ht)
      (Nat.mul_le_mul L5 L6))))))).trans_lt size
    exact absurd no (by decide)
  have D3 := ((((not_in_base a b m mp (by omega)).mul_right
      (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f))
  have C4 := cover_mul_fresh_pow P3 mp.pos (by decide : 1 ≤ 68)
    (mp.coprime_iff_not_dvd.mp D3) C3 (by unfold T; simp only [mul_assoc] at V3 ⊢;omega) e
  have P4 := Nat.mul_pos P3 (pow_pos mp.pos e)
  have V4 := Nat.mul_le_mul V3 L3
  have ub4 : p ≤ 110000000 := by
    have lim := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 (Nat.mul_le_mul (Nat.le_self_pow ht.ne' p) (Nat.mul_le_mul L5 L6))))))).trans_lt size
    omega
  have D4 := (((((not_in_base a b p pp (by omega)).mul_right
      (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right
      (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e))
  have C5 := cover_mul_fresh_pow P4 pp.pos (by decide : 1 ≤ 68)
    (pp.coprime_iff_not_dvd.mp D4) C4 (by unfold T; simp only [mul_assoc] at V4 ⊢;omega) t
  have P5 := Nat.mul_pos P4 (pow_pos pp.pos t)
  have V5 := Nat.mul_le_mul V4 L4
  have ub5 : q ≤ 110000000 := by
    have lim := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 (Nat.mul_le_mul L4 (Nat.mul_le_mul (Nat.le_self_pow hu.ne' q) L6))))))).trans_lt size
    omega
  have D5 := ((((((not_in_base a b q qp (by omega)).mul_right
      (((Nat.coprime_primes qp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes qp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes qp kp).mpr (by omega)).pow_right f)).mul_right
      (((Nat.coprime_primes qp mp).mpr (by omega)).pow_right e)).mul_right
      (((Nat.coprime_primes qp pp).mpr (by omega)).pow_right t))
  have C6 := cover_mul_fresh_pow P5 qp.pos (by decide : 1 ≤ 68)
    (qp.coprime_iff_not_dvd.mp D5) C5 (by unfold T; simp only [mul_assoc] at V5 ⊢;omega) u
  have P6 := Nat.mul_pos P5 (pow_pos qp.pos u)
  have V6 := Nat.mul_le_mul V5 L5
  have ub6 : r ≤ 110000000 := by
    have lim := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 (Nat.mul_le_mul L4 (Nat.mul_le_mul L5 (Nat.le_self_pow hv.ne' r)))))))).trans_lt size
    omega
  have D6 := (((((((not_in_base a b r rp (by omega)).mul_right
      (((Nat.coprime_primes rp xp).mpr (by omega)).pow_right i)).mul_right
      (((Nat.coprime_primes rp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes rp kp).mpr (by omega)).pow_right f)).mul_right
      (((Nat.coprime_primes rp mp).mpr (by omega)).pow_right e)).mul_right
      (((Nat.coprime_primes rp pp).mpr (by omega)).pow_right t)).mul_right
      (((Nat.coprime_primes rp qp).mpr (by omega)).pow_right u))
  have C7 := cover_mul_fresh_pow P6 rp.pos (by decide : 1 ≤ 68)
    (rp.coprime_iff_not_dvd.mp D6) C6 (by unfold T; simp only [mul_assoc] at V6 ⊢;omega) v
  simpa only [mul_assoc] using C7

private def divisors : List ℕ := [1,3,5,9,15,25,31,45]

private lemma small_sum (E : ℕ) (sm : E < 68) (mod4 : E%4 = 2) (n2 : E ≠ 2) (n22 : E ≠ 22) :
    ∃ t ⊆ B.properDivisors, ∑ d ∈ t, d = E := by
  have test : ∀ e : Fin 68, e.val % 4 = 2 → e.val ≠ 2 → e.val ≠ 22 →
      (subsetMask divisors).testBit e.val = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (strictlyInc_nodup (by decide : strictlyInc divisors = true))
    (test ⟨E,sm⟩ mod4 n2 n22)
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

private lemma parity {a b x g k m p q r i c f e t u v : ℕ}
    (xl : 43 ≤ x) (hi : 0 < i)
    (gl : x+2 ≤ g) (hc : 0 < c)
    (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (qp : q.Prime) (ql : p+2 ≤ q) (hu : 0 < u)
    (rp : r.Prime) (rl : q+2 ≤ r) (hv : 0 < v)
    (size : fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) < 10^21) :
    2 ∣ (sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))) := by
  have base := base_lower a b
  have L0 : 43 ≤ x^i := (show 43 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 33 ≤ g^c := (show 33 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 35 ≤ k^f := (show 35 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have even (p : ℕ) (hp : p.Prime) (pl : 37 ≤ p) : 2 ∣ sigma 1 (p^1) := by
    rw [powerSum_eq_sigma hp]
    simp only [powerSum]
    obtain ⟨z,hz⟩ := hp.odd_of_ne_two (by omega)
    omega
  by_cases A : e = 1
  · subst e; exact dvd_mul_of_dvd_left (even m mp (by omega)) _
  by_cases D : t = 1
  · subst t; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (even p pp (by omega)) _) _
  by_cases F : u = 1
  · subst u; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_left (even q qp (by omega)) _) _) _
  by_cases G : v = 1
  · subst v; exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (even r rp (by omega)) _) _) _
  have big (d p e : ℕ) (pos : 0 < d) (pl : d ≤ p) (he : 2 ≤ e) : d^2 ≤ p^e :=
    (Nat.pow_le_pow_left pl 2).trans (Nat.pow_le_pow_right (by omega) he)
  have no := (Nat.mul_le_mul base (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2
    (Nat.mul_le_mul (big 37 m e (by decide) (by omega) (by omega)) (Nat.mul_le_mul (big 39 p t (by decide) (by omega) (by omega))
    (Nat.mul_le_mul (big 41 q u (by decide) (by omega) (by omega)) (big 43 r v (by decide) (by omega) (by omega))))))))).trans_lt size
  exact absurd no (by decide)

private lemma first_even {a b x g k m p q r i c f e t u v : ℕ}
    (xp : x.Prime) (xl : 43 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (ml : k+2 ≤ m) (he : 0 < e)
    (pl : m+2 ≤ p) (ht : 0 < t)
    (ql : p+2 ≤ q) (hu : 0 < u)
    (rl : q+2 ≤ r) (hv : 0 < v)
    (size : fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) < 10^21) :
    2 ∣ fixedS a b * (sigma 1 (x^i) * (sigma 1 (g^c) * sigma 1 (k^f))) := by
  by_cases hb : b = 0
  · subst b
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
      (by decide : 2 ∣ powerSum 31 (0+1)) _) _) _
  have even (z : ℕ) (hz : z.Prime) (zl : 31 ≤ z) : 2 ∣ sigma 1 (z^1) := by
    rw [powerSum_eq_sigma hz]
    simp only [powerSum]
    obtain ⟨w,hw⟩ := hz.odd_of_ne_two (by omega)
    omega
  apply dvd_mul_of_dvd_right
  by_cases I : i = 1
  · subst i;exact dvd_mul_of_dvd_left (even x xp (by omega)) _
  by_cases C : c = 1
  · subst c;exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (even g gp (by omega)) _) _
  by_cases F : f = 1
  · subst f;exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (even k kp (by omega)) _) _
  have big (d p e : ℕ) (pos : 0 < d) (pl : d ≤ p) (he : 2 ≤ e) : d^2 ≤ p^e :=
    (Nat.pow_le_pow_left pl 2).trans (Nat.pow_le_pow_right (by omega) he)
  have base : 6975 * 31 ≤ fixedN a b := Nat.mul_le_mul_left _
    ((Nat.le_self_pow hb 31).trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 5^a)))
  have no := (Nat.mul_le_mul base (Nat.mul_le_mul (big 43 x i (by decide) xl (by omega))
    (Nat.mul_le_mul (big 37 g c (by decide) (by omega) (by omega))
    (Nat.mul_le_mul (big 39 k f (by decide) (by omega) (by omega))
    (Nat.mul_le_mul ((show 41 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
    (Nat.mul_le_mul ((show 43 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    (Nat.mul_le_mul ((show 45 ≤ q by omega).trans (Nat.le_self_pow hu.ne' q))
      ((show 47 ≤ r by omega).trans (Nat.le_self_pow hv.ne' r))))))))).trans_lt size
  exact absurd no (by decide)

private lemma fixed_exponents {a b : ℕ} (bound : fixedN a b*(43*(33*(35*(37*(39*(41*43))))) ) < 10^21) : a < 10 ∧ b < 5 := by
  unfold fixedN B at bound
  have ap : 0 < 5^a := by positivity
  have bp : 0 < 31^b := by positivity
  constructor
  · by_contra! h
    have ha := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans (Nat.le_mul_of_pos_right (5^a) bp)
    omega
  · by_contra! h
    have hb := (Nat.pow_le_pow_right (by decide : 0 < 31) h).trans (Nat.le_mul_of_pos_left (31^b) ap)
    omega
set_option maxHeartbeats 1700000 in
private lemma scan_excludes {a b x g k m p q r i c f e t u v E : ℕ}
    (xp : x.Prime) (xl : 43 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (qp : q.Prime) (ql : p+2 ≤ q) (hu : 0 < u)
    (rp : r.Prime) (rl : q+2 ≤ r) (hv : 0 < v)
    (size : fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) < 10^21)
    (ab : 2*(fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))) < fixedS a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))))
    (ok : ∀ a : Fin 10, ∀ b : Fin 5, branchTest a.val b.val = true) (ex : E = 2 ∨ E = 22)
    (eq : fixedS a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))) = 2*(fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))) + E) : False := by
  have three : 3 ∣ fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ B) _) _
  have not3 : ¬ 3 ∣ fixedS a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))) := by omega
  have nd0 : ¬ 3 ∣ fixedS a b := fun h => not3 (dvd_mul_of_dvd_left h _)
  have L0 : 43 ≤ x^i := (show 43 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 33 ≤ g^c := (show 33 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 35 ≤ k^f := (show 35 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 37 ≤ m^e := (show 37 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 39 ≤ p^t := (show 39 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have L5 : 41 ≤ q^u := (show 41 ≤ q by omega).trans (Nat.le_self_pow hu.ne' q)
  have L6 : 43 ≤ r^v := (show 43 ≤ r by omega).trans (Nat.le_self_pow hv.ne' r)
  have sz0 := (Nat.mul_le_mul_left (fixedN a b) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 (Nat.mul_le_mul L4 (Nat.mul_le_mul L5 L6))))))).trans_lt size
  obtain ⟨ha,hb⟩ := fixed_exponents sz0
  have test0 := ok ⟨a,ha⟩ ⟨b,hb⟩
  simp only [branchTest, Bool.or_eq_true, decide_eq_true_eq, nd0, false_or] at test0
  have small1 : (fixedN a b*x^i) * (g^c*(k^f*(m^e*(p^t*(q^u*r^v))))) < 10^21 := by
    simpa only [mul_assoc] using size
  have size1 : (fixedN a b*x^i)*x^6 < 10^21 := by
    have h := (Nat.mul_le_mul ((show x ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show x ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show x ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) (Nat.mul_le_mul ((show x ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)) (Nat.mul_le_mul ((show x ≤ q by omega).trans (Nat.le_self_pow hu.ne' q)) ((show x ≤ r by omega).trans (Nat.le_self_pow hv.ne' r)))))))
    have h' : x^6 ≤ (g^c*(k^f*(m^e*(p^t*(q^u*r^v))))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small1
  have test1 := scan_ok test0 xp (by omega) xl hi size1
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test1
  have nd1 : ¬ 3 ∣ (fixedS a b*sigma 1 (x^i)) := by
    intro bad
    apply not3
    simpa only [mul_assoc] using dvd_mul_of_dvd_left bad (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))
  have high1 : lowSum (fixedN a b*x^i) (fixedS a b*sigma 1 (x^i)) (x+2) 6 ≠ true := by
    intro low
    have up := (bound_mul (sigma_bound g c (x+2) gp (by omega) (by omega))
      (bound_mul (sigma_bound k f (x+2) kp (by omega) (by omega))
      (bound_mul (sigma_bound m e (x+2) mp (by omega) (by omega))
      (bound_mul (sigma_bound p t (x+2) pp (by omega) (by omega))
      (bound_mul (sigma_bound q u (x+2) qp (by omega) (by omega))
      (sigma_bound r v (x+2) rp (by omega) (by omega)))))))
    apply lowSum_ok low (by omega) (z:=(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) (s:=(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))))))
    · simpa only [mul_assoc] using ab
    · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using up
  have test1 := test1.resolve_left (not_or.mpr ⟨nd1,high1⟩)
  have small2 : (fixedN a b*x^i*g^c) * (k^f*(m^e*(p^t*(q^u*r^v)))) < 10^21 := by
    simpa only [mul_assoc] using size
  have size2 : (fixedN a b*x^i*g^c)*g^5 < 10^21 := by
    have h := (Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) (Nat.mul_le_mul ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)) (Nat.mul_le_mul ((show g ≤ q by omega).trans (Nat.le_self_pow hu.ne' q)) ((show g ≤ r by omega).trans (Nat.le_self_pow hv.ne' r))))))
    have h' : g^5 ≤ (k^f*(m^e*(p^t*(q^u*r^v)))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small2
  have test2 := scan_ok test1 gp (by omega) gl hc size2
  simp only [middle, Bool.or_eq_true,decide_eq_true_eq] at test2
  have nd2 : ¬ 3 ∣ (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)) := by
    intro bad
    apply not3
    simpa only [mul_assoc] using dvd_mul_of_dvd_left bad (sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))))
  have high2 : lowSum (fixedN a b*x^i*g^c) (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)) (g+2) 5 ≠ true := by
    intro low
    have up := (bound_mul (sigma_bound k f (g+2) kp (by omega) (by omega))
      (bound_mul (sigma_bound m e (g+2) mp (by omega) (by omega))
      (bound_mul (sigma_bound p t (g+2) pp (by omega) (by omega))
      (bound_mul (sigma_bound q u (g+2) qp (by omega) (by omega))
      (sigma_bound r v (g+2) rp (by omega) (by omega))))))
    apply lowSum_ok low (by omega) (z:=(k^f*(m^e*(p^t*(q^u*r^v))))) (s:=(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))
    · simpa only [mul_assoc] using ab
    · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using up
  have test2 := test2.resolve_left (not_or.mpr ⟨nd2,high2⟩)
  have small3 : (fixedN a b*x^i*g^c*k^f) * (m^e*(p^t*(q^u*r^v))) < 10^21 := by
    simpa only [mul_assoc] using size
  have size3 : (fixedN a b*x^i*g^c*k^f)*k^4 < 10^21 := by
    have h := (Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) (Nat.mul_le_mul ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)) (Nat.mul_le_mul ((show k ≤ q by omega).trans (Nat.le_self_pow hu.ne' q)) ((show k ≤ r by omega).trans (Nat.le_self_pow hv.ne' r)))))
    have h' : k^4 ≤ (m^e*(p^t*(q^u*r^v))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small3
  have test3 := scan_ok test2 kp (by omega) kl hf size3
  simp only [stage, Bool.or_eq_true,decide_eq_true_eq] at test3
  have nd3 : ¬ 3 ∣ (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)) := by
    intro bad
    apply not3
    simpa only [mul_assoc] using dvd_mul_of_dvd_left bad (sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))
  have high3 : lowSum (fixedN a b*x^i*g^c*k^f) (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)) (k+2) 4 ≠ true := by
    intro low
    have up := (bound_mul (sigma_bound m e (k+2) mp (by omega) (by omega))
      (bound_mul (sigma_bound p t (k+2) pp (by omega) (by omega))
      (bound_mul (sigma_bound q u (k+2) qp (by omega) (by omega))
      (sigma_bound r v (k+2) rp (by omega) (by omega)))))
    apply lowSum_ok low (by omega) (z:=(m^e*(p^t*(q^u*r^v)))) (s:=(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))))
    · simpa only [mul_assoc] using ab
    · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using up
  have fast3 (h : ([2,22] : List ℕ).all (fun z => quick (fixedN a b*x^i*g^c*k^f) (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)) z) = true) : False := by
    have mem : E ∈ ([2,22] : List ℕ) := by simp [ex]
    have pos : 0 < (fixedN a b*x^i*g^c*k^f) := by
      unfold fixedN B
      have := xp.pos
      have := gp.pos
      have := kp.pos
      positivity
    apply quick_ok (s:=(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))) (List.all_eq_true.mp h E mem) pos small3
    simpa only [mul_assoc] using eq
  have test3 := test3.resolve_left (not_or.mpr ⟨not_or.mpr ⟨nd3,high3⟩,fast3⟩)
  have small4 : (fixedN a b*x^i*g^c*k^f*m^e) * (p^t*(q^u*r^v)) < 10^21 := by
    simpa only [mul_assoc] using size
  have size4 : (fixedN a b*x^i*g^c*k^f*m^e)*m^3 < 10^21 := by
    have h := (Nat.mul_le_mul ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)) (Nat.mul_le_mul ((show m ≤ q by omega).trans (Nat.le_self_pow hu.ne' q)) ((show m ≤ r by omega).trans (Nat.le_self_pow hv.ne' r))))
    have h' : m^3 ≤ (p^t*(q^u*r^v)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt small4
  have test4 := scan_ok test3 mp (by omega) ml he size4
  simp only [last, Bool.or_eq_true,decide_eq_true_eq] at test4
  have nd4 : ¬ 3 ∣ (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e)) := by
    intro bad
    apply not3
    simpa only [mul_assoc] using dvd_mul_of_dvd_left bad (sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))
  have high4 : lowSum (fixedN a b*x^i*g^c*k^f*m^e) (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e)) (m+2) 3 ≠ true := by
    intro low
    have up := (bound_mul (sigma_bound p t (m+2) pp (by omega) (by omega))
      (bound_mul (sigma_bound q u (m+2) qp (by omega) (by omega))
      (sigma_bound r v (m+2) rp (by omega) (by omega))))
    apply lowSum_ok low (by omega) (z:=(p^t*(q^u*r^v))) (s:=(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))
    · simpa only [mul_assoc] using ab
    · simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using up
  have test4 := test4.resolve_left (not_or.mpr ⟨nd4,high4⟩)
  have fast4 (h : ([2,22] : List ℕ).all (fun z => quick (fixedN a b*x^i*g^c*k^f*m^e) (fixedS a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e)) z) = true) : False := by
    have mem : E ∈ ([2,22] : List ℕ) := by simp [ex]
    have pos : 0 < (fixedN a b*x^i*g^c*k^f*m^e) := by
      unfold fixedN B
      have := xp.pos
      have := gp.pos
      have := kp.pos
      have := mp.pos
      positivity
    apply quick_ok (s:=(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v)))) (List.all_eq_true.mp h E mem) pos small4
    simpa only [mul_assoc] using eq
  exact fast4 test4

set_option maxHeartbeats 1100000 in
private lemma certify {a b x g k m p q r i c f e t u v : ℕ}
    (xp : x.Prime) (xl : 43 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (qp : q.Prime) (ql : p+2 ≤ q) (hu : 0 < u)
    (rp : r.Prime) (rl : q+2 ≤ r) (hv : 0 < v)
    (size : fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v)))))) < 10^21)
    (hw : (fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))).Weird)
    (ok : ∀ a : Fin 10, ∀ b : Fin 5, branchTest a.val b.val = true) : False := by
  let n := fixedN a b * (x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = fixedS a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*(sigma 1 (p^t)*(sigma 1 (q^u)*sigma 1 (r^v))))))) := sigma_total xp xl gp gl kp kl mp ml pp pl qp ql rp rl
  have ab' := ab
  rw [eq] at ab'
  have small := first_small xp gp gl kp kl mp ml pp pl qp ql rp rl ab'
  have cv := coverage xp xl hi gp gl hc kp kl hf mp ml he pp pl ht qp ql hu rp rl hv small size
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ T*(5^a*31^b*(x^i*(g^c*(k^f*(m^e*(p^t*(q^u*r^v))))))) := by
    unfold E
    rw [eq]
    exact excess_upper xp xl gp gl kp kl mp ml pp pl qp ql rp rl
  by_cases L : 68 ≤ E
  · exact cv E L bound
  have dv : B ∣ n := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  have ev := parity xl hi gl hc kl hf mp ml he pp pl ht qp ql hu rp rl hv size
  have first := first_even xp xl hi gp gl hc kp kl hf ml he pl ht ql hu rl hv size
  have dv4 : 4 ∣ sigma 1 n := by
    rw [eq]
    simpa only [mul_assoc] using Nat.mul_dvd_mul first ev
  have nodd : Odd n := by
    have ox := xp.odd_of_ne_two (by omega)
    have og := gp.odd_of_ne_two (by omega)
    have ok := kp.odd_of_ne_two (by omega)
    have om := mp.odd_of_ne_two (by omega)
    have op := pp.odd_of_ne_two (by omega)
    have oq := qp.odd_of_ne_two (by omega)
    have or := rp.odd_of_ne_two (by omega)
    have oB : Odd B := by decide
    exact (oB.mul (((by decide : Odd 5).pow).mul ((by decide : Odd 31).pow))).mul
      ((ox.pow).mul ((og.pow).mul ((ok.pow).mul ((om.pow).mul ((op.pow).mul ((oq.pow).mul (or.pow)))))))
  have mod4 : E%4 = 2 := by obtain ⟨z,hz⟩ := nodd;unfold E;omega
  have avoid : ¬(E = 2 ∨ E = 22) := by
    intro h
    apply scan_excludes xp xl hi gp gl hc kp kl hf mp ml he pp pl ht qp ql hu rp rl hv size ab' ok h
    rw [← eq]
    change sigma 1 n = 2*n+E
    unfold E;omega
  obtain ⟨D,hD,hs⟩ := small_sum E (by omega) mod4 (fun h => avoid (.inl h)) (fun h => avoid (.inr h))
  exact ⟨D,Finset.Subset.trans hD (properDivisors_mono dv ha.pos),hs⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : ∀ a : Fin 10, ∀ b : Fin 5, branchTest a.val b.val := by
  decide +kernel

end SevenFrom43

open SevenFrom43

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3
  intro closes xs ys hs _
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(k,f),(m,e),(p,t),(q,u),(r,v)] =>
    obtain ⟨kl,_,kp,_,hf,ml,_,mp,_,he,pl,_,pp,_,ht,ql,_,qp,_,hu,rl,_,rp,_,hv,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h31 hs =>
    cases hs with | cons h43 hs =>
    cases hs with | cons h47 hs =>
    cases hs
    have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
      Prod.ext hw.symm (he rfl).symm
    have pe (w : ℕ × ℕ) {p : ℕ} (hw : p = w.1) {u : ℕ} (he : u ≤ w.2) : ∃ e, w = (p,e+u) :=
      ⟨w.2-u, Prod.ext hw.symm (by dsimp; omega)⟩
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := pe _ h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := pe _ h31.2.1 h31.2.2.1
    obtain ⟨i,rfl⟩ := pe _ h43.2.1 h43.2.2.1
    obtain ⟨c,rfl⟩ := pe _ h47.2.1 h47.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^2*(5^(a+2)*(31^(b+1)*(43^(i+1)*(47^(c+1)*(k^f*(m^e*(p^t*(q^u*r^v)))))))) = fixedN a b * (43^(i+1)*(47^(c+1)*(k^f*(m^e*(p^t*(q^u*r^v)))))) := by
      unfold fixedN B;ring
    rw [pack]
    intro size weird _
    exact certify (by decide : Nat.Prime 43) (by decide) (by omega) (by decide : Nat.Prime 47) (by decide) (by omega) kp (by omega) hf mp ml he pp pl ht qp ql hu rp rl hv size weird checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | [_,_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl

