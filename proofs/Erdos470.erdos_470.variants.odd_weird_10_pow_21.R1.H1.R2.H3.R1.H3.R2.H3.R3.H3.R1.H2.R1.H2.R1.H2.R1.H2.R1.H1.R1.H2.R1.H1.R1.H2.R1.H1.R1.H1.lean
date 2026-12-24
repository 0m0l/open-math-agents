import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

-- Credit: @para1lel
/-
# Five further primes above 23 after 3·5ᵃ·13ᵇ

When 5 occurs once, the abundancy index forces the remaining primes to be
29, 31, 37, 41 and 43. Each must occur at least twice, and 13 at least
three times. Their minimal product is abundant and its excess has a
ten-divisor decomposition, ruling out both equality and proper divisibility.

For a ≥ 2, use the first hypothesis at 29. The first new prime x must then
be 31, 37 or 41. Lift [52,790x] of proper-divisor sums of 975x through extra
powers. For fresh q adjoin q,3q,5q,13q,15q,25q to bridge the intervals.
If the last prime p is too large to lift, then it occurs only once and
Q = n/p has even deficiency. Hence the excess is at most 2Q − 2p and
adjoining just p and 3p suffices. Only 2 and 10 remain among small excesses.
Project the excess equation modulo successive prefix divisor sums, pruning
with upper bounds for the remaining geometric series.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddPowerFiveThirteen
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


private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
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
private abbrev J (a b : ℕ) := 975*(5^a*13^b)
private abbrev S (a b : ℕ) := 4*powerSum 5 (a+2)*powerSum 13 (b+1)
private lemma jb (a b : ℕ) : 975 ≤ J a b := Nat.le_mul_of_pos_right _ (by positivity)

private lemma pb (a b : ℕ) : 0 < J a b := lt_of_lt_of_le (by decide) (jb a b)

private lemma fbase (a b : ℕ) : J a b = 3^1*5^(a+2)*13^(b+1) := by unfold J;rw [pow_add,pow_add];ring

private lemma cover_last {m p T : ℕ} (hm : 25 < m) (h15 : 15 ∣ m) (h25 : 25 ∣ m) (h3 : 3 ∣ m) (h5 : 5 ∣ m)
    (h11 : 13 ∣ m) (hp : 31 ≤ p) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 52 T)
    (step : 4*p + 52 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 52 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 52+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 52 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    have fresh (v : ℕ) : v*p ∉ m.properDivisors := fun h =>
      hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
    have f1 := fresh 1
    have f3 := fresh 3
    have f5 := fresh 5
    have f11 := fresh 13
    have f15 := fresh 15
    have f25 := fresh 25
    have c1 := subsetSumIntervalInsert f1 hcov (by omega)
    have c3 := subsetSumIntervalInsert (v:=3*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c1 (by omega)
    have c5 := subsetSumIntervalInsert (v:=5*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c3 (by omega)
    have c11 := subsetSumIntervalInsert (v:=13*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c5 (by omega)
    have c15 := subsetSumIntervalInsert (v:=15*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c11 (by omega)
    have c25 := subsetSumIntervalInsert (v:=25*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c15 (by omega)
    have ins (v : ℕ) (dv : v ∣ m) (lt : v < m) : v*p ∈ (m*p).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp⟩
    obtain ⟨u,hu,hs⟩ := c25 x (by omega) (by omega)
    exact ⟨u, hu.trans (Finset.insert_subset (ins 25 h25 hm) (Finset.insert_subset (ins 15 h15 (by omega)) (Finset.insert_subset (ins 13 h11 (by omega)) (Finset.insert_subset (ins 5 h5 (by omega))
      (Finset.insert_subset (ins 3 h3 (by omega)) (Finset.insert_subset (ins 1 (one_dvd _) (by omega))
        (properDivisors_mono (dvd_mul_right m p) (Nat.mul_pos mp pp)))))))), hs⟩
  cases e with
  | zero => simpa using hcov
  | succ e =>
    rw [pow_succ', ← mul_assoc, ← mul_assoc]
    apply cover_mul_pow (Nat.mul_pos mp pp) pp
      (residues_mono (dvd_mul_right m p) (Nat.mul_pos mp pp) hres) first
    have := Nat.mul_le_mul_right p (show 120 ≤ T by omega)
    omega

private abbrev R (a b z x : ℕ) := 5^a*13^b*x^(z+1)

private lemma base_cov (a b z x : ℕ) (hx : x ∈ [31,37,41]) :
    Covered (975 * R a b z x).properDivisors 52 (790 * R a b z x) := by
  have start : Covered (975*x).properDivisors 52 (790*x) ∧ Residues (975*x) x 100 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · have h : Covered (30225:ℕ).properDivisors 52 25275 :=
        checkDivSet_sound (specs := [(3,1),(5,2),(13,1),(31,1)]) (prefLen := 12) (targetSum := 25327) (by decide +kernel)
      exact ⟨fun v vl vu => h v vl (vu.trans (by decide)),
        checkResidues_sound (ds:=[1,3,5,13,15,25,39,65]) (by decide +kernel)⟩
    · have h : Covered (36075:ℕ).properDivisors 52 29841 :=
        checkDivSet_sound (specs := [(3,1),(5,2),(13,1),(37,1)]) (prefLen := 12) (targetSum := 29893) (by decide +kernel)
      exact ⟨fun v vl vu => h v vl (vu.trans (by decide)),
        checkResidues_sound (ds:=[1,3,5,13,15,25,39,65]) (by decide +kernel)⟩
    · have h : Covered (39975:ℕ).properDivisors 52 32885 :=
        checkDivSet_sound (specs := [(3,1),(5,2),(13,1),(41,1)]) (prefLen := 12) (targetSum := 32937) (by decide +kernel)
      exact ⟨fun v vl vu => h v vl (vu.trans (by decide)),
        checkResidues_sound (ds:=[1,3,5,13,15,25,39,65]) (by decide +kernel)⟩
  have xl : 31 ≤ x ∧ x ≤ 41 := by simp at hx;omega
  have h975 : 0 < 975*x := by omega
  have r5 : Residues 975 5 48 := checkResidues_sound (ds:=[1,3,13]) (by decide +kernel)
  have r11 : Residues 975 13 90 := checkResidues_sound (ds:=[1,3,5,15,25]) (by decide +kernel)
  have c1 := cover_mul_pow h975 (by decide) (residues_mono (dvd_mul_right _ _) h975 r5) start.1 (by omega) a
  have pos := Nat.mul_pos h975 (show 0 < 5^a by positivity)
  have c2 := cover_mul_pow pos (by decide) (residues_mono (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) pos r11) c1
    (by have := Nat.le_mul_of_pos_right (790*x) (show 0 < 5^a by positivity);omega) b
  have pos2 := Nat.mul_pos pos (show 0 < 13^b by positivity)
  have step : x*52+100 ≤ 790*x*5^a*13^b+1 := by
    have := Nat.le_mul_of_pos_right (790*x) (show 0 < 5^a*13^b by positivity)
    rw [mul_assoc (790*x)];omega
  have c3 := cover_mul_pow pos2 (by omega) (residues_mono
    (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) pos2 start.2) c2 step z
  unfold R;rw [pow_succ]
  rw [show 975*(5^a*13^b*(x^z*x)) = 975*x*5^a*13^b*x^z by ring,
      show 790*(5^a*13^b*(x^z*x)) = 790*x*5^a*13^b*x^z by ring]
  exact c3

private lemma prefix_eq (a b z x : ℕ) : J a b * x^(z+1) = 975 * R a b z x := by
  unfold J R;ring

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
  (List.range' 33 (limit-33)).filter fun x => Nat.gcd x (Nat.factorial 32) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^13*p^d) && (List.range' 1 12).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def excludes (J S E : ℕ) : Bool := decide (2*J+E < S) || quick J S E

private lemma sigma_ge (p e : ℕ) (hp : p.Prime) : p^e ≤ sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f:=fun i => p^i) (fun _ _ => Nat.zero_le _) (by simp)

private lemma excludes_ok {J S E s z : ℕ} (test : excludes J S E = true)
    (pos : 0 < J) (bound : J*z < 10^21) (eq : S*s = 2*J*z+E) (zp : 0 < z) (ge : z ≤ s) : False := by
  rw [excludes, Bool.or_eq_true, decide_eq_true_eq] at test
  rcases test with large|q
  · have h := (Nat.mul_lt_mul_of_pos_right large zp).trans_le (Nat.mul_le_mul_left S ge)
    rw [add_mul,eq] at h
    exact (not_lt_of_ge (Nat.le_mul_of_pos_right E zp)) (Nat.lt_of_add_lt_add_left h)
  exact quick_ok q pos bound eq

private def limit (r J S : ℕ) := r+1+r*S/(2*J-S)

private lemma limit_gt {r : ℕ} (hr : 1 ≤ r) (J S : ℕ) : 1 < limit r J S := by
  exact (show 1 < r+1 by omega).trans_le (Nat.le_add_right _ _)

private def branchTest (x a b i E : ℕ) : Bool :=
  let n := J a b * x^i
  let s := S a b * powerSum x i
  decide (10^21 ≤ n*33^4) || quick n s E ||
    (scan n s (x+2) 3 170 fun z u l => excludes z u E ||
        (let c := limit 3 z u
         decide (u*c^3 ≤ 2*z*(c-1)^3) &&
          scan z u l 2 c fun w v l' => excludes w v E ||
            (let d := limit 2 w v
             decide (v*d^2 ≤ 2*w*(d-1)^2) &&
              scan w v l' 1 d fun h k lo => excludes h k E || decide (k*lo ≤ 2*h*(lo-1)))))

private abbrev Verified : Prop := ∀ x ∈ [31,37,41], ∀ a ∈ List.range 18, ∀ b ∈ List.range 12,
  ∀ i ∈ List.range' 1 11, ∀ E ∈ [2,10], branchTest x a b i E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 33 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 32) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-33, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 13 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 12 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)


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
  have hb := (bound_mul (sigma_bound m e v mp vl.le ml) (sigma_bound p t v pp vl.le pl))
  have hb' : (sigma 1 (m^e)*sigma 1 (p^t)) * (v-1)^2 ≤ (m^e*p^t) * v^2 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^2)] at hh
  have pos : 0 < v^2 * (v-1)^2 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

set_option maxHeartbeats 2000000 in
private lemma scan_excludes {a b x g k m p i c f e t E : ℕ}
    (xp : x.Prime) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (sz0 : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) (hx : x ∈ [31,37,41]) (gu : g < 170) (ok : Verified) (em : E ∈ [2,10])
    (eq0 : S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) = 2 * J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) + E) : False := by
  have xl : 31 ≤ x := by simp at hx;omega
  have ep : 0 < E := by simp at em; omega
  have jp0 := pb a b
  have L0 : 31 ≤ x^i := xl.trans (Nat.le_self_pow hi.ne' x)
  have L1 : 33 ≤ g^c := (show 33 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 33 ≤ k^f := (show 33 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 33 ≤ m^e := (show 33 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 33 ≤ p^t := (show 33 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have small := (Nat.mul_le_mul_left _ (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
  have va : a < 18 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 13^b by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have vb : b < 12 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 13) h).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have il : i ∈ List.range' 1 11 := by
    have vs : i < 12 := by
      by_contra! h
      have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul
        ((Nat.pow_le_pow_left xl 12).trans (Nat.pow_le_pow_right xp.pos h)) (Nat.mul_le_mul L1
          (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
      exact absurd no (by decide)
    rw [List.mem_range']; exact ⟨i-1,by omega,by omega⟩
  have sz1 : J a b*x^i * (g^c*(k^f*(m^e*p^t))) < 10^21 := by simpa only [mul_assoc] using sz0
  have n1 : J a b*x^i * 33^4 < 10^21 := by
    have low := (Nat.mul_le_mul ((show 33 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 33 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 33 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 33 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))
    have h : 33^4 ≤ (g^c*(k^f*(m^e*p^t))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz1
  have eq1 : S a b*sigma 1 (x^i) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2*(J a b*x^i) * (g^c*(k^f*(m^e*p^t))) + E := by
    simpa only [mul_assoc] using eq0
  have jp1 := Nat.mul_pos jp0 (pow_pos xp.pos i)
  have test1 := ok x hx a (List.mem_range.mpr va) b (List.mem_range.mpr vb) i il E em
  simp only [branchTest, ← powerSum_eq_sigma xp,Bool.or_eq_true,decide_eq_true_eq] at test1
  rcases test1 with (no|q)|test1
  · exact (not_le_of_gt n1) no
  · exact quick_ok q jp1 sz1 eq1
  have sz2 : J a b*x^i*g^c * (k^f*(m^e*p^t)) < 10^21 := by simpa only [mul_assoc] using sz0
  have n2 : J a b*x^i*g^c * g^3 < 10^21 := by
    have low := (Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))
    have h : g^3 ≤ (k^f*(m^e*p^t)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz2
  have eq2 : S a b*sigma 1 (x^i)*sigma 1 (g^c) * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(J a b*x^i*g^c) * (k^f*(m^e*p^t)) + E := by
    simpa only [mul_assoc] using eq0
  have jp2 := Nat.mul_pos jp1 (pow_pos gp.pos c)
  have test2 := scan_ok test1 gp (by omega) gl gu hc n2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test2
  rcases test2 with q|⟨geo2,test2⟩
  · have := kp.pos; have := mp.pos; have := pp.pos
    exact excludes_ok q jp2 sz2 eq2 (by positivity)
      (Nat.mul_le_mul (sigma_ge k f kp) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp)))
  have ku : k < limit 3 (J a b*x^i*g^c) (S a b*sigma 1 (x^i)*sigma 1 (g^c)) := by
    by_contra! h
    exact too_small3 (limit_gt (by decide : 1 ≤ 3) _ _) kp h mp (by omega) pp (by omega) geo2 ep eq2
  have sz3 : J a b*x^i*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using sz0
  have n3 : J a b*x^i*g^c*k^f * k^2 < 10^21 := by
    have low := (Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h : k^2 ≤ (m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz3
  have eq3 : S a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*(J a b*x^i*g^c*k^f) * (m^e*p^t) + E := by
    simpa only [mul_assoc] using eq0
  have jp3 := Nat.mul_pos jp2 (pow_pos kp.pos f)
  have test3 := scan_ok test2 kp (by omega) kl ku hf n3
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test3
  rcases test3 with q|⟨geo3,test3⟩
  · have := mp.pos; have := pp.pos
    exact excludes_ok q jp3 sz3 eq3 (by positivity) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp))
  have mu : m < limit 2 (J a b*x^i*g^c*k^f) (S a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)) := by
    by_contra! h
    exact too_small2 (limit_gt (by decide : 1 ≤ 2) _ _) mp h pp (by omega) geo3 ep eq3
  have sz4 : J a b*x^i*g^c*k^f*m^e * p^t < 10^21 := by simpa only [mul_assoc] using sz0
  have n4 : J a b*x^i*g^c*k^f*m^e * m^1 < 10^21 := by
    have low := ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    have h : m^1 ≤ p^t := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz4
  have eq4 : S a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e) * sigma 1 (p^t) = 2*(J a b*x^i*g^c*k^f*m^e) * p^t + E := by
    simpa only [mul_assoc] using eq0
  have jp4 := Nat.mul_pos jp3 (pow_pos mp.pos e)
  have test4 := scan_ok test3 mp (by omega) ml mu he n4
  simp only [Bool.or_eq_true,decide_eq_true_eq] at test4
  rcases test4 with q | bound
  · exact excludes_ok q jp4 sz4 eq4 (pow_pos pp.pos t) (sigma_ge p t pp)
  have hb := bound_mul bound (sigma_bound p t (m+2) pp (by omega) pl)
  rw [eq4, mul_comm (m+2-1)] at hb
  have pos : 0 < (m+2)*(m+2-1) := Nat.mul_pos (by omega) (by omega)
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hb

private lemma last_interval {Y p t E : ℕ} (yl : 31*33*35*31 ≤ Y)
    (pp : p.Prime) (ht : 0 < t) (large : 790*Y < 4*p+52)
    (sz : 975*Y*p^t < 10^21)
    (df : ∀ d ∈ (975*Y*p^t).properDivisors, d.Deficient)
    (balance : sigma 1 (975*Y*p^t) = 2*(975*Y*p^t)+E)
    (cp : p.Coprime (975*Y)) (d6 : 2 ∣ sigma 1 (975*Y))
    (cov : Covered (975*Y).properDivisors 52 (790*Y)) (el : 52 ≤ E) :
    ∃ u ⊆ (975*Y*p^t).properDivisors, ∑ d ∈ u, d = E := by
  have one : t = 1 := by
    by_contra! h
    have bound := (Nat.pow_le_pow_left (by omega : 7000000 ≤ p) 2).trans
      (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t))
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 975 yl) bound).trans_lt sz
    exact absurd this (by decide)
  have da := df (975*Y) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
    lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ pp.one_lt ht.ne')⟩)
  have ds : sigma 1 (975*Y) < 2*(975*Y) := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=975*Y)
    unfold Nat.Deficient at da
    omega
  have gap := Nat.mul_le_mul_right p (show sigma 1 (975*Y)+2 ≤ 2*(975*Y) by omega)
  subst t
  rw [pow_one, isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    show sigma 1 p = p+1 by simpa [powerSum] using powerSum_eq_sigma pp 1] at balance
  rw [add_mul,mul_assoc 2] at gap
  rw [mul_add,mul_one] at balance
  have pos : 0 < 975*Y*p := Nat.mul_pos (by omega) pp.pos
  have mono := properDivisors_mono (dvd_mul_right (975*Y) p) pos
  rw [pow_one]
  by_cases small : E ≤ 790*Y
  · obtain ⟨u,h,h'⟩ := cov E el small
    exact ⟨u,h.trans mono,h'⟩
  have fresh (v : ℕ) : v*p ∉ (975*Y).properDivisors := fun h =>
    pp.coprime_iff_not_dvd.mp cp (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
  have f1 := fresh 1
  have f3 := fresh 3
  have c1 := subsetSumIntervalInsert f1 cov (by omega)
  have ins (v : ℕ) (dv : v ∣ 975*Y) (lt : v < 975*Y) : v*p ∈ (975*Y*p).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp.pos⟩
  have sub := Finset.insert_subset (ins 1 (one_dvd _) (by omega)) mono
  by_cases next : E ≤ 790*Y+1*p
  · obtain ⟨u,h,h'⟩ := c1 E el (by omega)
    exact ⟨u,h.trans sub,h'⟩
  have c3 := subsetSumIntervalInsert (v:=3*p) (by simp only [Finset.mem_insert,not_or];exact ⟨by omega,f3⟩) c1 (by omega)
  obtain ⟨u,h,h'⟩ := c3 E el (by omega)
  exact ⟨u,h.trans (Finset.insert_subset (ins 3 (dvd_mul_of_dvd_left (by decide) _) (by omega)) sub),h'⟩

private lemma lift_interval {Y q j : ℕ} (yp : 1 ≤ Y) (qp : q.Prime) (ql : 33 ≤ q)
    (nd : q.Coprime (975*Y)) (cov : Covered (975*Y).properDivisors 52 (790*Y))
    (step : 4*q+52 ≤ 790*Y) :
    Covered (975*(Y*q^j)).properDivisors 52 (790*(Y*q^j)) := by
  rw [← mul_assoc,← mul_assoc]
  exact cover_last (by omega) (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (by decide) _) (by omega) (qp.coprime_iff_not_dvd.mp nd) cov step j

private lemma coprime_base {x q : ℕ} (a b z : ℕ) (xp : x.Prime) (qp : q.Prime) (ql : x+2 ≤ q) (lo : 31 ≤ x) :
    q.Coprime (975*R a b z x) := by
  have ok (d : ℕ) (hd : 0 < d) (u : d < q) : q.Coprime d :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt u (Nat.le_of_dvd hd h))
  have q5 := ok 5 (by decide) (by omega)
  have q11 := ok 13 (by decide) (by omega)
  have qx := ok x xp.pos (by omega)
  have r := ((ok 3 (by decide) (by omega)).mul_right (q5.pow_right 2)).mul_right q11
  exact r.mul_right (((q5.pow_right a).mul_right (q11.pow_right b)).mul_right (qx.pow_right (z+1)))

private lemma sigma_total {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) = S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,a+2),(13,b+1),(x,i),(g,c),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,xp,gp,kp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 13),
    powerSum_eq_sigma (by decide : Nat.Prime 5)] at eq
  have d : S a b = powerSum 3 1 * powerSum 5 (a+2) * powerSum 13 (b+1) := rfl
  rw [fbase,d]
  simpa only [mul_assoc] using eq

private lemma excess_upper {a b x g k m p z c f e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : 33 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) - 2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) ≤ 790 * R a b z x * (g^c*(k^f*(m^e*p^t))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+2) 5 (by decide) (by decide) (by decide))
      (sigma_bound 13 (b+1) 13 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x (z+1) 31 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 33 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 33 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 33 mp (by decide) (by omega)) (sigma_bound p t 33 pp (by decide) (by omega))))))
  unfold J S
  rw [powerSum_eq_sigma (by decide : Nat.Prime 13),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add 5 a 2, pow_add 13 b 1] at br
  rw [mul_comm (13^b) (13^1),mul_comm (5^a) (5^2)] at br
  norm_num at br
  rw [mul_comm _ 1509949440,mul_comm _ 2389630815] at br
  norm_num [R,mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 13] at br
  omega

private lemma too_large {a b x g k m p z c f e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : 170 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) ≤ 2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+2) 5 (by decide) (by decide) (by decide))
      (sigma_bound 13 (b+1) 13 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x (z+1) 31 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 170 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 170 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 170 mp (by decide) (by omega)) (sigma_bound p t 170 pp (by decide) (by omega))))))
  unfold J S
  rw [powerSum_eq_sigma (by decide : Nat.Prime 13),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add 5 a 2, pow_add 13 b 1] at br
  rw [mul_comm (13^b) (13^1),mul_comm (5^a) (5^2)] at br
  norm_num at br
  rw [mul_comm _ 1174652238240,mul_comm _ 1682948150000] at br
  norm_num [R,mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 13] at br
  omega

set_option maxHeartbeats 1600000 in
private lemma coverage {a b z x g k m p c f e t : ℕ}
    (xp : x.Prime) (hx : x ∈ [31,37,41]) (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (gu : g < 170) (E : ℕ) (df : ∀ d ∈ (J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient)
    (balance : sigma 1 (J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) =
      2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t)))) )+E)
    (el : 52 ≤ E) (eh : E ≤ 790*R a b z x*(g^c*(k^f*(m^e*p^t)))) :
    ∃ u ⊆ (J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, ∑ d ∈ u, d = E := by
  have xl : 31 ≤ x := by simp at hx;omega
  rw [← mul_assoc, prefix_eq] at size ⊢
  have rp : 31 ≤ R a b z x := (xl.trans (Nat.le_self_pow (Nat.succ_ne_zero _) x)).trans
    (Nat.le_mul_of_pos_left _ (by positivity))
  have bg : 33 ≤ g^c := (show 33 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have bk : 35 ≤ k^f := (show 35 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have bm : 31 ≤ m^e := (show 31 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have vg := Nat.mul_le_mul rp bg
  have vk := Nat.mul_le_mul vg bk
  have vm := Nat.mul_le_mul vk bm
  have ku : 4*k+52 ≤ 790*(R a b z x*g^c) := by
    by_contra! h
    have kg := (show 5700*33 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
    have mg := (show 5700*33 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
    have pg := (show 5700*33 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
    rw [← mul_assoc (975*R a b z x),mul_assoc 975] at size
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul_left 975 vg) (Nat.mul_le_mul kg (Nat.mul_le_mul mg pg))).trans_lt size) (by decide)
  have mu : 4*m+52 ≤ 790*(R a b z x*g^c*k^f) := by
    by_contra! h
    have mg := (show 5700*1023 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
    have pg := (show 5700*1023 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
    rw [← mul_assoc (975*R a b z x),← mul_assoc, mul_assoc 975, mul_assoc 975] at size
    exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul_left 975 vk) (Nat.mul_le_mul mg pg)).trans_lt size) (by decide)
  have c1 := lift_interval (j:=c) (by omega : 1 ≤ R a b z x) gp (by omega) (coprime_base a b z xp gp gl xl) (base_cov a b z x hx) (by omega)
  have c2 := lift_interval (j:=f) (by omega : 1 ≤ R a b z x*g^c) kp (by omega)
    (by rw [← mul_assoc]; exact (coprime_base a b z xp kp (by omega) xl).mul_right (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c)) c1 (by omega)
  have c3 := lift_interval (j:=e) (by omega : 1 ≤ R a b z x*g^c*k^f) mp (by omega)
    (by rw [← mul_assoc,← mul_assoc]; exact ((coprime_base a b z xp mp (by omega) xl).mul_right (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f)) c2 (by omega)
  have cp : p.Coprime (975*(R a b z x*g^c*k^f*m^e)) := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact (((coprime_base a b z xp pp (by omega) xl).mul_right (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  by_cases last : 4*p+52 ≤ 790*(R a b z x*g^c*k^f*m^e)
  · have c4 := lift_interval (j:=t) (by omega : 1 ≤ R a b z x*g^c*k^f*m^e) pp (by omega) cp c3 last
    simpa only [mul_assoc] using c4 E el (by simpa only [mul_assoc] using eh)
  let A := 975*(R a b z x*g^c*k^f*m^e)
  have ne : sigma 1 (p^t) ≠ 0 := (lt_of_lt_of_le (pow_pos pp.pos t) (sigma_ge p t pp)).ne'
  have eq : sigma 1 A * sigma 1 (p^t) =
      (S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))) * sigma 1 (p^t) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right t)]
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      xp xl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [A,mul_assoc] using h
  have d2 : 2 ∣ sigma 1 A := by
    rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ne) eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) _) _
  rw [← mul_assoc, prefix_eq] at df balance
  have res := last_interval vm pp ht (by omega) (by simpa only [mul_assoc] using size)
    (by simpa only [mul_assoc] using df) (by simpa only [mul_assoc] using balance) cp d2 c3 el
  simpa only [mul_assoc] using res

set_option maxHeartbeats 1200000 in
private lemma certify {a b z x g k m p c f e t : ℕ}
    (xp : x.Prime) (hx : x ∈ [31,37,41]) (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (hw : (J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))).Weird)
    (df : ∀ d ∈ (J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient) (ok : Verified) : False := by
  have xl : 31 ≤ x := by simp at hx;omega
  let n := J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := sigma_total xp xl gp gl kp kl mp ml pp pl
  have cut : g < 170 := by
    by_contra! h
    rw [eq] at ab
    exact not_le_of_gt ab (too_large xp xl gp h kp kl mp ml pp pl)
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ 790 * R a b z x * ((g^c*(k^f*(m^e*p^t)))) := by
    unfold E
    rw [eq]
    exact excess_upper xp xl gp (by omega) kp kl mp ml pp pl
  by_cases L : 52 ≤ E
  · exact coverage xp hx gp gl hc kp kl hf mp ml he pp pl ht size cut E df (by change sigma 1 n = 2*n+E; unfold E;omega) L bound
  have d4 : 4 ∣ sigma 1 n := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have oddJ : Odd (J a b) := (by decide : Odd 975).mul (((by decide : Odd 5).pow).mul ((by decide : Odd 13).pow))
  have odd : Odd n := oddJ.mul (((xp.odd_of_ne_two (by omega)).pow).mul (((gp.odd_of_ne_two (by omega)).pow).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul
    (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow)))))
  have jb0 := jb a b
  have member (v : ℕ) (dv : v ∣ J a b) (lt : v < J a b) : v ∈ n.properDivisors := by
    have pos : 0 < (x^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
      have := xp.pos;have := gp.pos; have := kp.pos; have := mp.pos; have := pp.pos; positivity
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  by_cases h6 : E = 6
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,5},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h6]; decide
  by_cases h14 : E = 14
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,13},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 13 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h14]; decide
  by_cases h18 : E = 18
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,15},Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 15 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h18]; decide
  by_cases h26 : E = 26
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,25},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 25 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h26]; decide
  by_cases h22 : E = 22
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,3,5,13},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.insert_subset (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))
          (Finset.singleton_subset_iff.mpr (member 13 (dvd_mul_of_dvd_left (by decide) _) (by omega))))),?_⟩
    rw [h22]; decide
  by_cases h30 : E = 30
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{5,25},(Finset.insert_subset (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.singleton_subset_iff.mpr (member 25 (dvd_mul_of_dvd_left (by decide) _) (by omega)))),?_⟩
    rw [h30]; decide
  by_cases h34 : E = 34
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,5,13,15},(Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.insert_subset (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.insert_subset (member 13 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.singleton_subset_iff.mpr (member 15 (dvd_mul_of_dvd_left (by decide) _) (by omega)))))),?_⟩
    rw [h34]; decide
  by_cases h38 : E = 38
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{13,25},(Finset.insert_subset (member 13 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.singleton_subset_iff.mpr (member 25 (dvd_mul_of_dvd_left (by decide) _) (by omega)))),?_⟩
    rw [h38]; decide
  by_cases h42 : E = 42
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,39},(Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.singleton_subset_iff.mpr (member 39 (dvd_mul_of_dvd_left (by decide) _) (by omega)))),?_⟩
    rw [h42]; decide
  by_cases h46 : E = 46
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,5,13,25},(Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.insert_subset (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.insert_subset (member 13 (dvd_mul_of_dvd_left (by decide) _) (by omega))
        (Finset.singleton_subset_iff.mpr (member 25 (dvd_mul_of_dvd_left (by decide) _) (by omega)))))),?_⟩
    rw [h46]; decide
  by_cases h50 : E = 50
  · have xm : x ∈ n.properDivisors := by
      have xn : x ∣ n := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left
        (dvd_pow_self _ (Nat.succ_ne_zero z)) _) _
      have pos : 0 < (x^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
        have := xp.pos;have := gp.pos;have := kp.pos;have := mp.pos;have := pp.pos;positivity
      have xu : x ≤ 41 := by simp at hx;omega
      exact Nat.mem_properDivisors.mpr ⟨xn,lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right _ pos)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl
    · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
      refine ⟨{31,1,5,13},Finset.insert_subset xm (Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
          (Finset.insert_subset (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))
          (Finset.singleton_subset_iff.mpr (member 13 (dvd_mul_of_dvd_left (by decide) _) (by omega))))),?_⟩
      rw [h50]; decide
    · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
      refine ⟨{37,13},Finset.insert_subset xm (Finset.singleton_subset_iff.mpr (member 13 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
      rw [h50]; decide
    · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
      refine ⟨{41,1,3,5},Finset.insert_subset xm (Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
          (Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
          (Finset.singleton_subset_iff.mpr (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))))),?_⟩
      rw [h50]; decide
  have em : E ∈ [2,10] := by
    obtain ⟨w,hw⟩ := odd
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold E
    omega
  exfalso
  apply scan_excludes xp (Nat.succ_pos z) gp gl hc kp kl hf mp ml he pp pl ht size hx cut ok em
  rw [← eq, mul_assoc 2]
  change sigma 1 n = 2*n+E
  unfold E;omega

private lemma incompatible {s n a b : ℕ} (ab : 2*n < s) (h : s*a ≤ n*b)
    (ha : 0 < a) (hb : b ≤ 2*a) : False := by
  have lt := Nat.mul_lt_mul_of_pos_right ab ha
  have le := h.trans (Nat.mul_le_mul_left n hb)
  rw [← mul_assoc, mul_comm n 2] at le
  exact (not_le_of_gt lt) le

private lemma cap {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 31 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p)
    (ab : 2*(J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) <
      sigma 1 (J a b * (x^i*(g^c*(k^f*(m^e*p^t)))))) : x ∈ [31,37,41] := by
  by_cases h : x < 43
  · interval_cases x <;> first | decide | exact absurd xp (by decide)
  rw [sigma_total xp xl gp gl kp kl mp ml pp pl, fbase] at ab
  unfold S at ab
  rw [← powerSum_eq_sigma (by decide : Nat.Prime 5), ← powerSum_eq_sigma (by decide : Nat.Prime 13)] at ab
  have log : 47 ≤ g := by
    by_contra! h
    have small : 45 ≤ g := by omega
    interval_cases g <;> exact absurd gp (by decide)
  have lok : 53 ≤ k := by
    by_contra! h
    have small : 49 ≤ k := by omega
    interval_cases k <;> exact absurd kp (by decide)
  have lom : 59 ≤ m := by
    by_contra! h
    have small : 55 ≤ m := by omega
    interval_cases m <;> exact absurd mp (by decide)
  have h1 : 4*3 ≤ 3^1*4 := by decide
  have h2 := bound_mul (bound_mul h1 (sigma_bound 5 (a+2) 5 (by decide) (by decide) (by decide)))
    (sigma_bound 13 (b+1) 13 (by decide) (by decide) (by decide))
  exfalso
  exact incompatible ab (bound_mul h2
    (bound_mul (sigma_bound x i 43 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 47 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 53 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 59 mp (by decide) (by omega)) (sigma_bound p t 61 pp (by decide) (by omega))))))) (by decide) (by decide)

private lemma rare_no {n : ℕ} (dv : 113331013387402552755 ∣ n)
    (hw : n.Weird) (df : ∀ d ∈ n.properDivisors, d.Deficient) : False := by
  have val : sigma 1 (113331013387402552755 : ℕ) = 226717785620157293280 := by
    let l : List (ℕ × ℕ) := [(3,1),(5,1),(13,3),(29,2),(31,2),(37,2),(41,2),(43,2)]
    have eq := sigma_list l (by simp only [l,List.forall_mem_cons]; decide)
      (by simp only [l,List.pairwise_cons,List.forall_mem_cons];decide)
    simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
      powerSum_eq_sigma (by decide : Nat.Prime 3),
      powerSum_eq_sigma (by decide : Nat.Prime 5),
      powerSum_eq_sigma (by decide : Nat.Prime 13),
      powerSum_eq_sigma (by decide : Nat.Prime 29),
      powerSum_eq_sigma (by decide : Nat.Prime 31),
      powerSum_eq_sigma (by decide : Nat.Prime 37),
      powerSum_eq_sigma (by decide : Nat.Prime 41),
      powerSum_eq_sigma (by decide : Nat.Prime 43)] at eq
    exact eq
  have pos := hw.1.pos
  rcases (Nat.le_of_dvd pos dv).eq_or_lt with h|h
  · subst n
    apply hw.2
    apply pp_of_sum hw.1
    rw [val]
    refine ⟨{51584439411653415,4086209244182533,87362036502715,833750100833,903229795,6486285,31265,899,29,1}, ?_, by decide +kernel⟩
    intro d hd
    simp only [Finset.mem_insert,Finset.mem_singleton] at hd
    rw [Nat.mem_properDivisors]
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have d := df _ (Nat.mem_properDivisors.mpr ⟨dv,h⟩)
  have eq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=113331013387402552755)
  rw [sigma_one_apply] at val
  unfold Nat.Deficient at d
  omega

set_option maxHeartbeats 4000000 in
private lemma single_five {b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 29 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (hw : (3^1*(5^1*(13^(b+1)*(x^i*(g^c*(k^f*(m^e*p^t))))))).Weird)
    (df : ∀ d ∈ (3^1*(5^1*(13^(b+1)*(x^i*(g^c*(k^f*(m^e*p^t))))))).properDivisors, d.Deficient) : False := by
  let n := 3^1*(5^1*(13^(b+1)*(x^i*(g^c*(k^f*(m^e*p^t))))))
  have ab : 2*n < sigma 1 n := by
    have ha : n.Abundant := hw.1
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  let l : List (ℕ × ℕ) := [(3,1),(5,1),(13,b+1),(x,i),(g,c),(k,f),(m,e),(p,t)]
  have h := sigma_list l (by simp only [l,List.forall_mem_cons];exact ⟨by decide,by decide,by decide,xp,gp,kp,mp,pp,by simp⟩)
    (by simp only [l,List.pairwise_cons,List.forall_mem_cons];simp;omega)
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h
  unfold n at ab
  rw [h] at ab
  have l3 : sigma 1 (3^1) * 3 ≤ 3^1*4 := by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)];decide
  have l5 : sigma 1 (5^1) * 5 ≤ 5^1*6 := by rw [powerSum_eq_sigma (by decide : Nat.Prime 5)];decide
  have l13 := sigma_bound 13 (b+1) 13 (by decide) (by decide) (by decide)
  have lowk : 37 ≤ k := by
    by_contra! h
    have small : 33 ≤ k := by omega
    interval_cases k <;> exact absurd kp (by decide)
  have lowm : 41 ≤ m := by
    by_contra! h
    have small : 39 ≤ m := by omega
    interval_cases m <;> exact absurd mp (by decide)
  have lx := sigma_bound x i 29 xp (by decide) (by omega)
  have lg := sigma_bound g c 31 gp (by decide) (by omega)
  have lk := sigma_bound k f 37 kp (by decide) (by omega)
  have lm := sigma_bound m e 41 mp (by decide) (by omega)
  have lp := sigma_bound p t 43 pp (by decide) (by omega)
  have ps : p < 47 := by
    by_contra! h
    exact incompatible ab (bound_mul l3 (bound_mul l5 (bound_mul l13 (bound_mul lx (bound_mul lg (bound_mul lk (bound_mul lm (sigma_bound p t 47 pp (by decide) h)))))))) (by decide) (by decide)
  have pe : p = 43 := by
    have lo : 43 ≤ p := by omega
    interval_cases p <;> first | rfl | exact absurd pp (by decide)
  have me : m = 41 := by omega
  have ke : k = 37 := by
    have u : k ≤ 39 := by omega
    interval_cases k <;> first | rfl | exact absurd kp (by decide)
  have ge : g = 31 := by
    have lo : 31 ≤ g := by omega
    have u : g ≤ 35 := by omega
    interval_cases g <;> first | rfl | exact absurd gp (by decide)
  have xe : x = 29 := by omega
  subst x g k m p
  have u13 : 3 ≤ (b+1) := by
    by_contra! h
    have short : sigma 1 (13^(b+1)) * 169 ≤ 13^(b+1) * 183 := by
      rw [powerSum_eq_sigma (by decide : Nat.Prime 13)]
      have lo : b ≤ 1 := by omega
      interval_cases b <;> decide
    exact incompatible ab (bound_mul l3 (bound_mul l5 (bound_mul short (bound_mul lx (bound_mul lg (bound_mul lk (bound_mul lm lp))))))) (by decide) (by decide)
  have ux : 2 ≤ i := by
    by_contra! h
    have short : sigma 1 (29^i) * 29 ≤ 29^i * 30 := by
      rw [powerSum_eq_sigma (by decide : Nat.Prime 29)]
      rw [show i = 1 by omega];decide
    exact incompatible ab (bound_mul l3 (bound_mul l5 (bound_mul l13 (bound_mul short (bound_mul lg (bound_mul lk (bound_mul lm lp))))))) (by decide) (by decide)
  have ug : 2 ≤ c := by
    by_contra! h
    have short : sigma 1 (31^c) * 31 ≤ 31^c * 32 := by
      rw [powerSum_eq_sigma (by decide : Nat.Prime 31)]
      rw [show c = 1 by omega];decide
    exact incompatible ab (bound_mul l3 (bound_mul l5 (bound_mul l13 (bound_mul lx (bound_mul short (bound_mul lk (bound_mul lm lp))))))) (by decide) (by decide)
  have uk : 2 ≤ f := by
    by_contra! h
    have short : sigma 1 (37^f) * 37 ≤ 37^f * 38 := by
      rw [powerSum_eq_sigma (by decide : Nat.Prime 37)]
      rw [show f = 1 by omega];decide
    exact incompatible ab (bound_mul l3 (bound_mul l5 (bound_mul l13 (bound_mul lx (bound_mul lg (bound_mul short (bound_mul lm lp))))))) (by decide) (by decide)
  have um : 2 ≤ e := by
    by_contra! h
    have short : sigma 1 (41^e) * 41 ≤ 41^e * 42 := by
      rw [powerSum_eq_sigma (by decide : Nat.Prime 41)]
      rw [show e = 1 by omega];decide
    exact incompatible ab (bound_mul l3 (bound_mul l5 (bound_mul l13 (bound_mul lx (bound_mul lg (bound_mul lk (bound_mul short lp))))))) (by decide) (by decide)
  have up : 2 ≤ t := by
    by_contra! h
    have short : sigma 1 (43^t) * 43 ≤ 43^t * 44 := by
      rw [powerSum_eq_sigma (by decide : Nat.Prime 43)]
      rw [show t = 1 by omega];decide
    exact incompatible ab (bound_mul l3 (bound_mul l5 (bound_mul l13 (bound_mul lx (bound_mul lg (bound_mul lk (bound_mul lm short))))))) (by decide) (by decide)
  exact rare_no (Nat.mul_dvd_mul (dvd_refl (3^1 : ℕ)) (Nat.mul_dvd_mul (dvd_refl (5^1 : ℕ)) (Nat.mul_dvd_mul (pow_dvd_pow 13 u13) (Nat.mul_dvd_mul (pow_dvd_pow 29 ux) (Nat.mul_dvd_mul (pow_dvd_pow 31 ug) (Nat.mul_dvd_mul (pow_dvd_pow 37 uk) (Nat.mul_dvd_mul (pow_dvd_pow 41 um) (pow_dvd_pow 43 up)))))))) hw df

private lemma abundant_lt {n : ℕ} (h : n.Abundant) : 2*n < sigma 1 n := by
  have eq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=n)
  rw [sigma_one_apply,eq,two_mul]
  exact Nat.add_lt_add_right h _

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddPowerFiveThirteen

open OddPowerFiveThirteen

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have variablePower (w : ℕ × ℕ) (p l : ℕ) (hw : p = w.1) (he : l ≤ w.2) : ∃ a, w = (p,a+l) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
    exact ⟨a,Prod.ext hw.symm (ha.trans (add_comm _ _))⟩
  intro closes pre xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(x,i),(g,c),(k,f),(m,e),(p,t)] =>
    obtain ⟨xl,xg,xp,xo,hi,gl,gg,gp,go',hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := variablePower _ 5 1 h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := variablePower _ 13 1 h7.2.1 h7.2.2.1
    change x.Prime at xp
    change x+2 ≤ g at gl
    change g+2 ≤ k at kl
    change k+2 ≤ m at ml
    change m+2 ≤ p at pl
    have x29 : 29 ≤ x := by
      by_contra! h
      change 25 ≤ x at xl
      interval_cases x <;> exact absurd xp (by decide)
    cases a with
    | zero =>
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      intro _ weird defic
      exact single_five xp x29 hi gp gl hc kp kl hf mp ml he pp pl ht weird defic
    | succ a =>
      by_cases w : x = 29
      · subst x
        exact pre.1 [(3,1),(5,a+2),(13,b+1),(29,i)] [(g,c),(k,f),(m,e),(p,t)]
          ⟨.cons ⟨by decide,rfl,le_rfl,fun _ => rfl⟩
            (.cons ⟨by change Nat.Prime 5;decide,rfl,by change 2 ≤ a+2;omega,by simp⟩
              (.cons ⟨by change Nat.Prime 13;decide,rfl,by change 1 ≤ b+1;omega,by simp⟩
                (.cons ⟨xp,rfl,hi,by simp⟩ .nil))),
           ⟨gl,gg,gp,go',hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,trivial⟩,rfl⟩ pair
      have x31 : 31 ≤ x := by
        by_contra! h
        have x30 : x = 30 := by omega
        subst x;exact absurd xp (by decide)
      obtain ⟨z,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one]
      have pack : 3^1*(5^(a+2)*(13^(b+1)*(x^(z+1)*(g^c*(k^f*(m^e*p^t)))))) =
          J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
        rw [fbase];simp only [mul_assoc]
      rw [show a.succ + 1 = a + 2 by rfl, show z.succ = z + 1 by rfl, pack]
      intro size weird defic
      have hx := cap (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t) xp x31 gp gl kp kl mp ml pp pl
        (abundant_lt weird.1)
      exact certify xp hx gp gl hc kp kl hf mp ml he pp pl ht size weird defic checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | [_,_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl

