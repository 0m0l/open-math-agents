import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel
/-
# Four further primes after 3·5⁴·7ᵃ, a ≥ 2

The base 91875 has proper-divisor subset sums throughout [18,86175].
Lift this interval by powers of seven and then by the first three new
primes. On the last lift, a very large prime p must occur just once,
and deficiency of the preceding prefix makes the excess small enough
to cover by translating the interval using p and 3p.

For excesses below 18, the residue modulo 4 and the representations
6 = 1+5 and 10 = 3+7 leave only 2 and 14. Scan successive prefixes J
with divisor sum S. Use S ∣ 2Jz+E and Jz < 10²¹ to exclude the tail z,
with geometric bounds on its smallest prime. For four exceptional
prefixes, the congruence forces a unique tail whose divisor sum can be
calculated directly.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddSevenFourthPower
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

private lemma cover_last {m p T : ℕ} (hm : 9 < m) (h3 : 3 ∣ m) (h7 : 7 ∣ m)
    (h5 : 5 ∣ m) (hp : 17 ≤ p) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 18 T)
    (step : 3*p + 18 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 18 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 18+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 18 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    have fresh (v : ℕ) : v*p ∉ m.properDivisors := fun h =>
      hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
    have f1 := fresh 1
    have f3 := fresh 3
    have f7 := fresh 7
    have f5 := fresh 5
    have c1 := subsetSumIntervalInsert f1 hcov (by omega)
    have c3 := subsetSumIntervalInsert (v:=3*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c1 (by omega)
    have c7 := subsetSumIntervalInsert (v:=7*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c3 (by omega)
    have c5 := subsetSumIntervalInsert (v:=5*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c7 (by omega)
    have ins (v : ℕ) (dv : v ∣ m) (lt : v < m) : v*p ∈ (m*p).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp⟩
    obtain ⟨u,hu,hs⟩ := c5 x (by omega) (by omega)
    exact ⟨u, hu.trans (Finset.insert_subset (ins 5 h5 (by omega)) (Finset.insert_subset (ins 7 h7 (by omega))
      (Finset.insert_subset (ins 3 h3 (by omega)) (Finset.insert_subset (ins 1 (one_dvd _) (by omega))
        (properDivisors_mono (dvd_mul_right m p) (Nat.mul_pos mp pp)))))), hs⟩
  cases e with
  | zero => simpa using hcov
  | succ e =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow (Nat.mul_pos mp pp) pp
      (residues_mono (dvd_mul_right m p) (Nat.mul_pos mp pp) hres) first
    have := Nat.mul_le_mul_right p (show 40 ≤ T by omega)
    omega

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
private abbrev J (b : ℕ) := 91875*7^b
private abbrev S (b : ℕ) := 3124*powerSum 7 (b+2)
private abbrev T (b : ℕ) := 86175*7^b

private lemma covered_base (b : ℕ) : Covered (J b).properDivisors 18 (T b) := by
  have base : Covered (91875:ℕ).properDivisors 18 86175 :=
    checkDivSet_sound (specs := [(3,1),(5,4),(7,2)]) (prefLen := 7) (targetSum := 86193) (by decide +kernel)
  have res : Residues 91875 7 90 := checkResidues_sound (ds:=[1,3,5,15,25]) (by decide +kernel)
  exact cover_mul_pow (by decide) (by decide) res base (by decide) b

private lemma jb (b : ℕ) : 91875 ≤ J b := Nat.le_mul_of_pos_right _ (by positivity)

private lemma pb (b : ℕ) : 0 < J b := lt_of_lt_of_le (by decide) (jb b)

private lemma fbase (b : ℕ) : J b = 3^1*5^4*7^(b+2) := by unfold J;rw [pow_add];ring

private lemma sigma_total {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 23 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J b * (g^c*(k^f*(m^e*p^t)))) = S b * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,4),(7,b+2),(g,c),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,gp,kp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 7),
    powerSum_eq_sigma (by decide : Nat.Prime 5)] at eq
  have d : S b = powerSum 3 1 * powerSum 5 4 * powerSum 7 (b+2) := rfl
  rw [fbase,d]
  simpa only [mul_assoc] using eq

private lemma excess_upper {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 23 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S b * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) - 2*(J b * (g^c*(k^f*(m^e*p^t)))) ≤ T b * (g^c*(k^f*(m^e*p^t))) := by
  have br := bound_mul (sigma_bound 7 (b+2) 7 (by decide) (by decide) (by decide)) (bound_mul (sigma_bound g c 23 gp (by omega) (by omega))
      (bound_mul (sigma_bound k f 23 kp (by omega) (by omega))
      (bound_mul (sigma_bound m e 23 mp (by omega) (by omega))
      (sigma_bound p t 23 pp (by omega) (by omega))))
    )
  unfold J S T
  rw [powerSum_eq_sigma (by decide : Nat.Prime 7)] at br
  rw [pow_add] at br
  rw [mul_comm (7^b) (7^2)] at br
  norm_num at br
  rw [mul_comm _ 1405536,mul_comm _ 1958887] at br
  norm_num [mul_assoc] at br ⊢
  omega

private lemma large_last {X p t E : ℕ}
    (xl : 4913 ≤ X) (pp : p.Prime) (pl : 17 ≤ p) (ht : 0 < t)
    (hnd : ¬ p ∣ (91875*X)) (hcov : Covered (91875*X).properDivisors 18 (86175*X))
    (size : 91875*X*p^t < 10^21) (even : 2 ∣ sigma 1 (91875*X))
    (defic : ∀ d ∈ (91875*X*p^t).properDivisors, d.Deficient)
    (balance : sigma 1 (91875*X)*sigma 1 (p^t) = 2*(91875*X*p^t)+E)
    (low : 18 ≤ E) (high : E ≤ 86175*X*p^t) :
    ∃ u ⊆ (91875*X*p^t).properDivisors, ∑ d ∈ u, d = E := by
  have d3 : 3 ∣ 91875*X := dvd_mul_of_dvd_left (by decide) _
  by_cases short : 3*p+18 ≤ 86175*X
  · exact cover_last (by omega) d3 (dvd_mul_of_dvd_left (by decide) _)
      (dvd_mul_of_dvd_left (by decide) _) pl hnd hcov short t E low high
  have one : t = 1 := by
    by_contra! h
    have bound := (Nat.pow_le_pow_left (by omega : 10000000 ≤ p) 2).trans
      (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t))
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 91875 xl) bound).trans_lt size
    exact absurd this (by decide)
  subst t
  rw [pow_one] at balance ⊢
  rw [show sigma 1 p = p+1 by simpa [powerSum] using powerSum_eq_sigma pp 1] at balance
  have defA := defic (91875*X) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
    lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ pp.one_lt ht.ne')⟩)
  have defS : sigma 1 (91875*X) < 2*(91875*X) := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=91875*X)
    unfold Nat.Deficient at defA
    omega
  have gap := Nat.mul_le_mul_right p
    (show sigma 1 (91875*X)+2 ≤ 2*(91875*X) by omega)
  rw [add_mul, mul_assoc 2] at gap
  rw [mul_add,mul_one] at balance
  have pos : 0 < 91875*X*p := Nat.mul_pos (by omega) pp.pos
  have mono := properDivisors_mono (dvd_mul_right (91875*X) p) pos
  by_cases e0 : E ≤ 86175*X
  · obtain ⟨u,h,h'⟩ := hcov E low e0
    exact ⟨u,h.trans mono,h'⟩
  have fresh (v : ℕ) : v*p ∉ (91875*X).properDivisors := fun h =>
    hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
  have ins (v : ℕ) (dv : v ∣ 91875*X) (lt : v < 91875*X) : v*p ∈ (91875*X*p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp.pos⟩
  have c1 := subsetSumIntervalInsert (fresh 1) hcov (by omega)
  have m1 := Finset.insert_subset (ins 1 (one_dvd _) (by omega)) mono
  by_cases e1 : E ≤ 86175*X + 1*p
  · obtain ⟨u,h,h'⟩ := c1 E low (by omega)
    exact ⟨u,h.trans m1,h'⟩
  have c3 := subsetSumIntervalInsert (v:=3*p)
    (by simp only [Finset.mem_insert,not_or]; exact ⟨by omega,fresh 3⟩) c1 (by omega)
  obtain ⟨u,h,h'⟩ := c3 E low (by omega)
  exact ⟨u,h.trans (Finset.insert_subset (ins 3 d3 (by omega)) m1),h'⟩

private lemma not_in_base (b q : ℕ) (qp : q.Prime) (lq : 17 ≤ q) : q.Coprime (J b) := by
  rw [fbase]
  have ok (p : ℕ) (a : 0 < p) (b : p < q) : q.Coprime p :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt b (Nat.le_of_dvd a h))
  exact (((ok 3 (by decide) (by omega)).pow_right 1).mul_right
    ((ok 5 (by decide) (by omega)).pow_right 4)).mul_right ((ok 7 (by decide) (by omega)).pow_right (b+2))

set_option maxHeartbeats 1100000 in
private lemma coverage {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 23 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J b * (g^c*(k^f*(m^e*p^t))) < 10^21)
    (defic : ∀ d ∈ (J b * (g^c*(k^f*(m^e*p^t)))).properDivisors, d.Deficient) :
    ∀ E, 18 ≤ E → E ≤ T b * (g^c*(k^f*(m^e*p^t))) →
      S b * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2 * J b * (g^c*(k^f*(m^e*p^t))) + E →
      ∃ u ⊆ (J b * (g^c*(k^f*(m^e*p^t)))).properDivisors, ∑ d ∈ u, d = E := by
  have L0 : 23 ≤ g^c := (by omega : 23 ≤ g).trans (Nat.le_self_pow hc.ne' g)
  have L1 : 23 ≤ k^f := (show 23 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L2 : 17 ≤ m^e := (show 17 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  intro E low high balance
  have ub0 : g < 11000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb b) (Nat.mul_le_mul ((show 11000 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 11000 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 11000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 11000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))).trans_lt size
    exact absurd no (by decide)
  have ub1 : k < 80000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb b) (Nat.mul_le_mul L0 (Nat.mul_le_mul ((show 80000 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 80000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 80000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))).trans_lt size
    exact absurd no (by decide)
  have ub2 : m < 5000000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb b) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul ((show 5000000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 5000000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))).trans_lt size
    exact absurd no (by decide)
  have pt : 0 < 7^b := by positivity
  have C0 := covered_base b
  have P0 : 0 < J b := pb b
  have D0 := (not_in_base b g gp (by omega))
  have dd : 105 ∣ J b := dvd_mul_of_dvd_left (by decide) _
  have C1 := cover_last ((by decide : 9 < 91875).trans_le (jb b))
    (dvd_trans (by decide : 3 ∣ 105) dd) (dvd_trans (by decide : 7 ∣ 105) dd)
    (dvd_trans (by decide : 5 ∣ 105) dd) (by omega : 17 ≤ g)
    (gp.coprime_iff_not_dvd.mp D0) C0 (by unfold T; omega) c
  have P1 := Nat.mul_pos P0 (pow_pos gp.pos c)
  have V1 := Nat.mul_le_mul (show 1 ≤ 7^b by omega) L0
  have D1 := ((not_in_base b k kp (by omega)).mul_right
      (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c))
  have C2 := cover_mul_fresh_pow P1 kp.pos (by decide : 1 ≤ 18)
    (kp.coprime_iff_not_dvd.mp D1) C1 (by unfold T; simp only [mul_assoc] at V1 ⊢;omega) f
  have P2 := Nat.mul_pos P1 (pow_pos kp.pos f)
  have V2 := Nat.mul_le_mul V1 L1
  have D2 := (((not_in_base b m mp (by omega)).mul_right
      (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f))
  have dd2 : 105 ∣ J b*g^c*k^f := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dd _) _
  have C3 := cover_last ((by decide : 9 < 105).trans_le (Nat.le_of_dvd P2 dd2))
    (dvd_trans (by decide : 3 ∣ 105) dd2) (dvd_trans (by decide : 7 ∣ 105) dd2)
    (dvd_trans (by decide : 5 ∣ 105) dd2) (by omega : 17 ≤ m)
    (mp.coprime_iff_not_dvd.mp D2) C2 (by unfold T; simp only [mul_assoc] at V2 ⊢;omega) e
  have P3 := Nat.mul_pos P2 (pow_pos mp.pos e)
  have D3 := ((((not_in_base b p pp (by omega)).mul_right
      (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right
      (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right
      (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e))
  let X := 7^b*g^c*k^f*m^e
  have Xl : 4913 ≤ X := le_trans (by decide : 4913 ≤ 1*23*23*17) (Nat.mul_le_mul V2 L2)
  have pack : J b*g^c*k^f*m^e = 91875*X := by unfold J X; ring
  have pack' : J b*(g^c*(k^f*(m^e*p^t))) = 91875*X*p^t := by
    rw [← pack];simp only [mul_assoc]
  have sA : sigma 1 (91875*X) = S b * (sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))) := by
    rw [← pack]
    simpa only [pow_zero,mul_one,show sigma 1 1 = 1 by simp,mul_assoc] using
      sigma_total (b:=b) (c:=c) (f:=f) (e:=e) (t:=0) gp gl kp kl mp ml pp pl
  rw [pack'] at size defic ⊢
  rw [pack] at D3 C3
  apply large_last Xl pp (by omega : 17 ≤ p) ht (pp.coprime_iff_not_dvd.mp D3)
    (by simpa only [T,X,mul_assoc] using C3) size _ defic _ low
  · simpa only [T,X,mul_assoc] using high
  · rw [sA]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 3124) (powerSum 7 (b+2))) _
  · rw [sA,← pack']
    simpa only [mul_assoc] using balance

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
  (List.range' 17 (limit-17)).filter fun x => Nat.gcd x (Nat.factorial 16) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^10*p^d) && (List.range' 1 9).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def cap (d j a : ℕ) : ℕ := 2 + 2*d*j/(2*j-a)

private def branchTest (b E : ℕ) : Bool :=
  quick (J b) (S b) E ||
    (decide (S b * 155^4 ≤ 2*(J b)*154^4) &&
    scan (J b) (S b) 23 3 155 fun n s lo =>
      decide (b=2 ∧ 45 ≤ lo) || quick n s E || decide (2*n+E<s) ||
      (decide (s * cap 3 n s ^ 3 ≤ 2*n*(cap 3 n s - 1)^3) &&
        scan n s lo 2 (cap 3 n s) fun w a v =>
          decide ((w=101107610625 ∧ a=202167485696 ∧ E=2) ∨
          (w=96110529375 ∧ a=192192116336 ∧ E=14) ∨
          (w=107104108125 ∧ a=214137928928 ∧ E=14) ∨
          (w=121095935625 ∧ a=242068963136 ∧ E=14)) || quick w a E || decide (2*w+E < a) ||
          (decide (a * cap 2 w a ^ 2 ≤ 2*w*(cap 2 w a - 1)^2) &&
            scan w a v 1 (cap 2 w a) fun z t _ =>
              quick z t E || decide (2*z+E<t))))

private abbrev Verified : Prop := ∀ b ∈ List.range 13, ∀ E ∈ [2,14], branchTest b E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 17 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 16) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-17, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 10 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 9 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)


private lemma too_small4 {J S E v g k m p c f e t : ℕ} (vl : 1 < v)
    (gp : g.Prime) (gl : v ≤ g) (kp : k.Prime) (kl : v ≤ k) (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^4 ≤ 2 * J * (v - 1)^4) (ep : 0 < E)
    (eq : S * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2*J * (g^c*(k^f*(m^e*p^t))) + E) : False := by
  have hb := (bound_mul (sigma_bound g c v gp vl.le gl)
      (bound_mul (sigma_bound k f v kp vl.le kl)
      (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl))))
  have hb' : (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) * (v-1)^4 ≤ (g^c*(k^f*(m^e*p^t))) * v^4 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^4)] at hh
  have pos : 0 < v^4 * (v-1)^4 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

private lemma too_small3 {J S E v k m p f e t : ℕ} (vl : 1 < v)
    (kp : k.Prime) (kl : v ≤ k) (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^3 ≤ 2 * J * (v - 1)^3) (ep : 0 < E)
    (eq : S * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*J * (k^f*(m^e*p^t)) + E) : False := by
  have hb := (bound_mul (sigma_bound k f v kp vl.le kl)
      (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl)))
  have hb' : (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) * (v-1)^3 ≤ (k^f*(m^e*p^t)) * v^3 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^3)] at hh
  have pos : 0 < v^3 * (v-1)^3 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

private lemma too_small2 {J S E v m p e t : ℕ} (vl : 1 < v)
    (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^2 ≤ 2 * J * (v - 1)^2) (ep : 0 < E)
    (eq : S * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*J * (m^e*p^t) + E) : False := by
  have hb := (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl))
  have hb' : (sigma 1 (m^e)*sigma 1 (p^t)) * (v-1)^2 ≤ (m^e*p^t) * v^2 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^2)] at hh
  have pos : 0 < v^2 * (v-1)^2 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh


private lemma too_large {A N E m e p t : ℕ} (bad : 2*N+E < A)
    (mp : m.Prime) (pp : p.Prime)
    (eq : A * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*N*(m^e*p^t)+E) : False := by
  have bigger (d : ℕ) : d ≤ sigma 1 d := by
    rw [sigma_one_apply]
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  have p0 : 0 < m^e*p^t := Nat.mul_pos (pow_pos mp.pos e) (pow_pos pp.pos t)
  have h := (Nat.mul_lt_mul_of_pos_right bad p0).trans_le
    (Nat.mul_le_mul_left A (Nat.mul_le_mul (bigger (m^e)) (bigger (p^t))))
  rw [add_mul,eq] at h
  exact (not_lt_of_ge (Nat.le_mul_of_pos_right E p0)) (Nat.lt_of_add_lt_add_left h)


private lemma too_large3 {A N E k f m e p t : ℕ} (bad : 2*N+E < A)
    (kp : k.Prime) (mp : m.Prime) (pp : p.Prime)
    (eq : A * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*N*(k^f*(m^e*p^t))+E) : False := by
  have bigger (d : ℕ) : d ≤ sigma 1 d := by
    rw [sigma_one_apply]
    have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
    omega
  have p0 : 0 < k^f*(m^e*p^t) := Nat.mul_pos (pow_pos kp.pos f) (Nat.mul_pos (pow_pos mp.pos e) (pow_pos pp.pos t))
  have h := (Nat.mul_lt_mul_of_pos_right bad p0).trans_le
    (Nat.mul_le_mul_left A (Nat.mul_le_mul (bigger (k^f)) (Nat.mul_le_mul (bigger (m^e)) (bigger (p^t)))))
  rw [add_mul,eq] at h
  exact (not_lt_of_ge (Nat.le_mul_of_pos_right E p0)) (Nat.lt_of_add_lt_add_left h)


private lemma cap_gt (d n a : ℕ) : 1 < cap d n a := lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma exceptional0 {z w : ℕ} (sz : 101107610625*z < 10^21) (sig : sigma 1 z = w)
    (eq : 202167485696*w = 2*101107610625*z+2) : False := by
  let k : ℤ := 93329292033*(w:ℤ)-93351328838*z
  have rel : 202167485696*k = 2*(z:ℤ)+93329292033*2 := by
    dsimp only [k]
    zify at eq
    linarith only [eq]
  zify at sz
  have nn : 0 ≤ (z:ℤ) := by positivity
  have lower : 1 ≤ k := by apply Int.add_one_le_iff.mpr (by linarith : (0:ℤ) < k)
  have upper : k ≤ 1 := by exact Int.lt_add_one_iff.mp (by linarith : k < 2)
  rw [le_antisymm upper lower] at rel
  have hz : z = 7754450815 := by zify;linarith only [rel]
  have calcS := sigma_list [(5,1),(1550890163,1)]
    (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by norm_num : Nat.Prime 5),
    powerSum_eq_sigma (by norm_num : Nat.Prime 1550890163)] at calcS
  have sw : sigma 1 7754450815 = 9305340984 := calcS
  rw [hz,sw] at sig
  rw [hz,← sig] at eq
  exact absurd eq (by decide)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma exceptional1 {z w : ℕ} (sz : 96110529375*z < 10^21) (sig : sigma 1 z = w)
    (eq : 192192116336*w = 2*96110529375*z+14) : False := by
  let k : ℤ := 68067793567*(w:ℤ)-68078043968*z
  have rel : 192192116336*k = 2*(z:ℤ)+68067793567*14 := by
    dsimp only [k]
    zify at eq
    linarith only [eq]
  zify at sz
  have nn : 0 ≤ (z:ℤ) := by positivity
  have lower : 5 ≤ k := by apply Int.add_one_le_iff.mpr (by linarith : (4:ℤ) < k)
  have upper : k ≤ 5 := by exact Int.lt_add_one_iff.mp (by linarith : k < 6)
  rw [le_antisymm upper lower] at rel
  have hz : z = 4005735871 := by zify;linarith only [rel]
  have calcS := sigma_list [(12983,1),(308537,1)]
    (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by norm_num : Nat.Prime 12983),
    powerSum_eq_sigma (by norm_num : Nat.Prime 308537)] at calcS
  have sw : sigma 1 4005735871 = 4006057392 := calcS
  rw [hz,sw] at sig
  rw [hz,← sig] at eq
  exact absurd eq (by decide)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma exceptional2 {z w : ℕ} (sz : 107104108125*z < 10^21) (sig : sigma 1 z = w)
    (eq : 214137928928*w = 2*107104108125*z+14) : False := by
  let k : ℤ := 7349375523*(w:ℤ)-7351787837*z
  have rel : 214137928928*k = 14*(z:ℤ)+7349375523*14 := by
    dsimp only [k]
    zify at eq
    linarith only [eq]
  zify at sz
  have nn : 0 ≤ (z:ℤ) := by positivity
  have lower : 1 ≤ k := by apply Int.add_one_le_iff.mpr (by linarith : (0:ℤ) < k)
  have upper : k ≤ 1 := by exact Int.lt_add_one_iff.mp (by linarith : k < 2)
  rw [le_antisymm upper lower] at rel
  have hz : z = 7946190829 := by zify;linarith only [rel]
  have calcS := sigma_list [(15901,1),(499729,1)]
    (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by norm_num : Nat.Prime 15901),
    powerSum_eq_sigma (by norm_num : Nat.Prime 499729)] at calcS
  have sw : sigma 1 7946190829 = 7946706460 := calcS
  rw [hz,sw] at sig
  rw [hz,← sig] at eq
  exact absurd eq (by decide)

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 8192 in
private lemma exceptional3 {z w : ℕ} (sz : 121095935625*z < 10^21) (sig : sigma 1 z = w)
    (eq : 242068963136*w = 2*121095935625*z+14) : False := by
  let k : ℤ := 14512516015*(w:ℤ)-14519884601*z
  have rel : 242068963136*k = 14*(z:ℤ)+14512516015*14 := by
    dsimp only [k]
    zify at eq
    linarith only [eq]
  zify at sz
  have nn : 0 ≤ (z:ℤ) := by positivity
  have lower : 1 ≤ k := by apply Int.add_one_le_iff.mpr (by linarith : (0:ℤ) < k)
  have upper : k ≤ 1 := by exact Int.lt_add_one_iff.mp (by linarith : k < 2)
  rw [le_antisymm upper lower] at rel
  have hz : z = 2778124209 := by zify;linarith only [rel]
  have calcS := sigma_list [(3,1),(7,1),(59,1),(2242231,1)]
    (by simp only [List.forall_mem_cons]; norm_num) (by decide)
  simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by norm_num : Nat.Prime 3),
    powerSum_eq_sigma (by norm_num : Nat.Prime 7),
    powerSum_eq_sigma (by norm_num : Nat.Prime 59),
    powerSum_eq_sigma (by norm_num : Nat.Prime 2242231)] at calcS
  have sw : sigma 1 2778124209 = 4305085440 := calcS
  rw [hz,sw] at sig
  rw [hz,← sig] at eq
  exact absurd eq (by decide)

set_option maxHeartbeats 1800000 in
private lemma scan_excludes {b g k m p c f e t E : ℕ}
    (gp : g.Prime) (gl : 23 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J b * (g^c*(k^f*(m^e*p^t))) < 10^21) (omit43 : b = 2 → g < 43) (ok : Verified) (em : E ∈ [2,14]) (ep : 0 < E)
    (eq : S b * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2 * J b * (g^c*(k^f*(m^e*p^t))) + E) : False := by
  have jp0 := pb b
  have small : b < 13 := by
    by_contra! h
    have lo := Nat.mul_le_mul (Nat.mul_le_mul_left 91875 (Nat.pow_le_pow_right (by decide : 0 < 7) h))
      (Nat.mul_le_mul (gl.trans (Nat.le_self_pow hc.ne' g))
        (Nat.mul_le_mul ((show 23 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k))
          (Nat.mul_le_mul ((show 23 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
            ((show 23 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))
    exact absurd (lo.trans_lt size) (by decide)
  have a := ok b (List.mem_range.mpr small) E em
  unfold branchTest at a
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a
  rcases a with q|⟨geo,a⟩
  · exact quick_ok q jp0 size eq
  have gu : g < 155 := by
    by_contra! hu
    exact too_small4 (by decide : 1 < 155) gp hu kp (by omega) mp (by omega) pp (by omega) geo ep eq
  have s1 : J b*g^c * (k^f*(m^e*p^t)) < 10^21 := by simpa only [mul_assoc] using size
  have n1 : J b*g^c * g^3 < 10^21 := by
    have h := Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k))
        (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h' : g^3 ≤ k^f*(m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using h
    exact (Nat.mul_le_mul_left _ h').trans_lt s1
  have eq1 : S b*sigma 1 (g^c) * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) =
      2*(J b*g^c) * (k^f*(m^e*p^t)) + E := by simpa only [mul_assoc] using eq
  have jp1 : 0 < J b*g^c := Nat.mul_pos jp0 (pow_pos gp.pos _)
  have a1 := scan_ok a gp (by omega) gl gu hc n1
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a1
  rcases a1 with ((t1|t1)|t1)|⟨geo1,t1⟩
  · have := omit43 t1.1
    omega
  · exact quick_ok t1 jp1 s1 eq1
  · exact too_large3 t1 kp mp pp eq1
  have ku : k < cap 3 (J b*g^c) (S b*sigma 1 (g^c)) := by
    by_contra! hu
    exact too_small3 (cap_gt _ _ _) kp hu mp (by omega) pp (by omega) geo1 ep eq1
  have s2 : J b*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using size
  have n2 : J b*g^c*k^f * k^2 < 10^21 := by
    have h := Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    rw [sq]
    exact (Nat.mul_le_mul_left _ h).trans_lt s2
  have eq2 : S b*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) =
      2*(J b*g^c*k^f) * (m^e*p^t) + E := by simpa only [mul_assoc] using eq
  have jp2 := Nat.mul_pos jp1 (pow_pos kp.pos f)
  have a2 := scan_ok t1 kp (by omega) kl ku hf n2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at a2
  rcases a2 with ((t2|t2)|t2)|⟨geo2,t2⟩
  · have sig : sigma 1 (m^e*p^t) = sigma 1 (m^e)*sigma 1 (p^t) :=
      isMultiplicative_sigma.map_mul_of_coprime
        ((((Nat.coprime_primes mp pp).mpr (by omega)).pow_left e).pow_right t)
    rcases t2 with t2|t2|t2|t2
    · rw [t2.1] at s2 eq2
      rw [t2.2.1,t2.2.2] at eq2
      exact exceptional0 s2 sig eq2
    · rw [t2.1] at s2 eq2
      rw [t2.2.1,t2.2.2] at eq2
      exact exceptional1 s2 sig eq2
    · rw [t2.1] at s2 eq2
      rw [t2.2.1,t2.2.2] at eq2
      exact exceptional2 s2 sig eq2
    · rw [t2.1] at s2 eq2
      rw [t2.2.1,t2.2.2] at eq2
      exact exceptional3 s2 sig eq2
  · exact quick_ok t2 jp2 s2 eq2
  · exact too_large t2 mp pp eq2
  have mu : m < cap 2 (J b*g^c*k^f) (S b*sigma 1 (g^c)*sigma 1 (k^f)) := by
    by_contra! hu
    exact too_small2 (cap_gt _ _ _) mp hu pp (by omega) geo2 ep eq2
  have s3 : J b*g^c*k^f*m^e * p^t < 10^21 := by simpa only [mul_assoc] using size
  have n3 : J b*g^c*k^f*m^e * m^1 < 10^21 := by
    rw [pow_one]
    exact (Nat.mul_le_mul_left _ ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))).trans_lt s3
  have a3 := scan_ok t2 mp (by omega) ml mu he n3
  have eq3 : S b*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e) * sigma 1 (p^t) =
      2*(J b*g^c*k^f*m^e) * p^t + E := by simpa only [mul_assoc] using eq
  simp only [Bool.or_eq_true,decide_eq_true_eq] at a3
  rcases a3 with a3|a3
  · exact quick_ok a3 (Nat.mul_pos jp2 (pow_pos mp.pos _)) s3 eq3
  · have h : p^t ≤ sigma 1 (p^t) := by
      rw [sigma_one_apply]
      have := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := p^t)
      omega
    have v := (Nat.mul_lt_mul_of_pos_right a3 (pow_pos pp.pos t)).trans_le
      (Nat.mul_le_mul_left _ h)
    rw [add_mul,eq3] at v
    exact (Nat.not_le.mpr (Nat.lt_of_add_lt_add_left v)) (Nat.le_mul_of_pos_right E (pow_pos pp.pos t))

set_option maxHeartbeats 1100000 in
private lemma certify {b g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 23 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J b * (g^c*(k^f*(m^e*p^t))) < 10^21)
    (hw : (J b * (g^c*(k^f*(m^e*p^t)))).Weird)
    (defic : ∀ d ∈ (J b * (g^c*(k^f*(m^e*p^t)))).properDivisors, d.Deficient)
    (omit43 : b = 2 → g < 43)
    (ok : Verified) : False := by
  let n := J b * (g^c*(k^f*(m^e*p^t)))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = S b * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) := sigma_total gp gl kp kl mp ml pp pl
  have cv := coverage (b:=b) gp gl hc kp kl hf mp ml he pp pl ht size defic
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ T b * (g^c*(k^f*(m^e*p^t))) := by
    unfold E
    rw [eq]
    exact excess_upper gp gl kp kl mp ml pp pl
  by_cases L : 18 ≤ E
  · apply cv E L bound
    rw [← eq,mul_assoc 2]
    change sigma 1 n = 2*n+E
    unfold E;omega
  have d12 : 4 ∣ sigma 1 n := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 4 ∣ 3124) (powerSum 7 (b+2))) _
  have oddJ : Odd (J b) := (by decide : Odd 91875).mul ((by decide : Odd 7).pow)
  have odd : Odd n := oddJ.mul (((gp.odd_of_ne_two (by omega)).pow).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul
    (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow))))
  have jb0 := jb b
  have member (v : ℕ) (dv : v ∣ J b) (lt : v < J b) : v ∈ n.properDivisors := by
    have pos : 0 < g^c*(k^f*(m^e*p^t)) := by
      have := gp.pos; have := kp.pos; have := mp.pos; have := pp.pos; positivity
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  by_cases h6 : E = 6
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,5},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h6]; decide
  by_cases h10 : E = 10
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,7},Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 7 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h10]; decide
  have em : E ∈ [2,14] := by
    obtain ⟨w,hw⟩ := odd
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold E
    omega
  exfalso
  apply scan_excludes gp gl hc kp kl hf mp ml he pp pl ht size omit43 ok em (by unfold E;omega)
  rw [← eq, mul_assoc 2]
  change sigma 1 n = 2*n+E
  unfold E;omega
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddSevenFourthPower

open OddSevenFourthPower

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R2_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have variable7 (w : ℕ × ℕ) (hw : 7 = w.1) (he : 2 ≤ w.2) : ∃ b, w = (7,b+2) := by
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le he
    exact ⟨b,Prod.ext hw.symm (hb.trans (add_comm _ _))⟩
  intro closes case43 xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(g,c),(k,f),(m,e),(p,t)] =>
    obtain ⟨gl,_,gp,_,hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    cases fixed _ h5.2.1 h5.2.2.2
    obtain ⟨b,rfl⟩ := variable7 _ h7.2.1 h7.2.2.1
    change 21 ≤ g at gl
    change g.Prime at gp
    have gx : 23 ≤ g := by
      by_contra! h
      interval_cases g <;> norm_num at gp
    by_cases ng : b = 2 ∧ 43 ≤ g
    · obtain ⟨rfl,hg⟩ := ng
      apply case43 [(3,1),(5,4),(7,4)] [(g,c),(k,f),(m,e),(p,t)] _ pair
      refine ⟨?_,⟨hg,?_,gp,?_,hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,trivial⟩,rfl⟩
      · exact .cons (by decide) (.cons (by decide) (.cons (by decide) .nil))
      · omega
      · exact gp.odd_of_ne_two (by omega)
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^1*(5^4*(7^(b+2)*(g^c*(k^f*(m^e*p^t))))) = J b * (g^c*(k^f*(m^e*p^t))) := by
      rw [fbase];simp only [mul_assoc]
    rw [pack]
    intro size weird defic
    exact certify gp gx hc kp kl hf mp ml he pp pl ht size weird defic (by intro hb;by_contra! h;exact ng ⟨hb,h⟩) checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hl
