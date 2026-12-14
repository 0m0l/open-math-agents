import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1

-- Credit: @para1lel
/-
# Three further primes after 3·5ᵃ·11ᵇ·13ⁱ·79ᶜ

Lift the interval [11,10096] of subset sums of proper divisors of 10725.
Insert q, 3q, 5q, 11q to bridge the transition to multiples of q whenever 3q+11 is within the old interval.
For the last prime p, failure of this inequality forces exponent one on
both p and 11. Thus if n=Qp, the deficiency 2Q−σ(Q) is a positive multiple
of 6. The excess σ(Q)−(2Q−σ(Q))p already lies in the earlier interval.

Only 2 and 10 require exclusion for small excesses. For a prefix of product
J and divisor sum S, use the progression S ∣ 2Jz+E for the remaining product
z together with Jz < 10²¹. Extend the prefix using geometric bounds on the
next primes. With one prime p left and 2J−S>E, the divisor-sum bounds
S−E ≤ (2J−S)p ≤ 2J leave at most two prime candidates.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddThreeAfterSeventyNine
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
private abbrev J (a b : ℕ) := 825*(5^a*11^b)
private abbrev S (a b : ℕ) := 4*powerSum 5 (a+2)*powerSum 11 (b+1)
private lemma jb (a b : ℕ) : 825 ≤ J a b := Nat.le_mul_of_pos_right _ (by positivity)

private lemma pb (a b : ℕ) : 0 < J a b := lt_of_lt_of_le (by decide) (jb a b)

private lemma fbase (a b : ℕ) : J a b = 3^1*5^(a+2)*11^(b+1) := by unfold J;rw [pow_add,pow_add];ring

private lemma cover_last {m p T : ℕ} (hm : 11 < m) (h3 : 3 ∣ m) (h5 : 5 ∣ m)
    (h11 : 11 ∣ m) (hp : 17 ≤ p) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 11 T)
    (step : 3*p + 11 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 11 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 11+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 11 (T*p) := by
    apply cover_mul mp pp hres hcov
    intro x hx high
    have fresh (v : ℕ) : v*p ∉ m.properDivisors := fun h =>
      hnd (dvd_trans (dvd_mul_left p v) (Nat.mem_properDivisors.mp h).1)
    have f1 := fresh 1
    have f3 := fresh 3
    have f5 := fresh 5
    have f11 := fresh 11
    have c1 := subsetSumIntervalInsert f1 hcov (by omega)
    have c3 := subsetSumIntervalInsert (v:=3*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c1 (by omega)
    have c5 := subsetSumIntervalInsert (v:=5*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c3 (by omega)
    have c11 := subsetSumIntervalInsert (v:=11*p) (by simp only [Finset.mem_insert,not_or];repeat' first | constructor | assumption | omega) c5 (by omega)
    have ins (v : ℕ) (dv : v ∣ m) (lt : v < m) : v*p ∈ (m*p).properDivisors :=
      Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right dv p,Nat.mul_lt_mul_of_pos_right lt pp⟩
    obtain ⟨u,hu,hs⟩ := c11 x (by omega) (by omega)
    exact ⟨u, hu.trans (Finset.insert_subset (ins 11 h11 hm) (Finset.insert_subset (ins 5 h5 (by omega))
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

private abbrev R (a b z : ℕ) := 5^a*11^b*13^z

private lemma base_cov (a b z : ℕ) : Covered (10725 * R a b z).properDivisors 11 (10096 * R a b z) := by
  have base : Covered (10725:ℕ).properDivisors 11 10096 :=
    checkDivSet_sound (specs := [(3,1),(5,2),(11,1),(13,1)]) (prefLen := 9) (targetSum := 10107) (by decide +kernel)
  have r5 : Residues 10725 5 48 := checkResidues_sound (ds:=[1,3,11,33]) (by decide +kernel)
  have r11 : Residues 10725 11 90 := checkResidues_sound (ds:=[1,3,5,15,25]) (by decide +kernel)
  have r13 : Residues 10725 13 90 := checkResidues_sound (ds:=[1,3,5,11,15,25]) (by decide +kernel)
  have c1 := cover_mul_pow (by decide) (by decide) r5 base (by decide) a
  have h : 0 < 5^a := by positivity
  have pos : 0 < 10725*5^a := by positivity
  have c2 := cover_mul_pow pos (by decide) (residues_mono (dvd_mul_right _ _) pos r11) c1 (by omega) b
  have v := Nat.mul_pos h (show 0 < 11^b by positivity)
  have pos2 := Nat.mul_pos pos (show 0 < 11^b by positivity)
  have step : 13*11+90 ≤ 10096*5^a*11^b+1 := by rw [mul_assoc];omega
  have c3 := cover_mul_pow pos2 (by decide) (residues_mono
    (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) pos2 r13) c2 step z
  simpa only [R,mul_assoc] using c3

private lemma prefix_eq (a b z : ℕ) : J a b * 13^(z+1) = 10725 * R a b z := by
  unfold J R; rw [pow_succ]; ring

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
  (List.range' 79 (limit-79)).filter fun x => Nat.gcd x (Nat.factorial 50) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^6*p^d) && (List.range' 1 5).all fun e =>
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

private def lastTest (J S E : ℕ) : Bool :=
  let d := 2*J-S
  let u := 2*J/d
  decide (E < d) && [u-1,u].all fun p =>
    decide (10^21 ≤ J*p^11) && (List.range' 1 10).all fun t =>
      decide (S*powerSum p t ≠ 2*J*p^t+E)

set_option maxHeartbeats 1400000 in
private lemma last_ok {J S E p t : ℕ} (test : lastTest J S E = true)
    (pp : p.Prime) (ht : 0 < t) (ep : 0 < E)
    (sz : J*p^t < 10^21) (eq : S*sigma 1 (p^t) = 2*J*p^t+E) : False := by
  let d := 2*J-S
  let u := 2*J/d
  unfold lastTest at test
  dsimp only at test
  rw [Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨gap,test⟩ := test
  have de : E < d := gap
  have dp : 0 < d := by omega
  have sdef : d+S = 2*J := Nat.sub_add_cancel (by omega)
  have ph := pp.one_lt
  have hi : p ≤ u := by
    apply (Nat.le_div_iff_mul_le dp).mpr
    by_contra! h
    have small : S*p ≤ 2*J*(p-1) := by
      rw [Nat.mul_sub,Nat.mul_one]
      rw [mul_comm p,show d*p = 2*J*p-S*p by unfold d;rw [Nat.sub_mul]] at h
      omega
    have hh := bound_mul small (sigma_bound p t p pp pp.pos le_rfl)
    rw [eq,mul_comm (p-1)] at hh
    have pos : 0 < p*(p-1) := Nat.mul_pos pp.pos (by omega)
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh
  have lo : S ≤ d*p+E := by
    obtain ⟨x,rfl⟩ : ∃ x, t=x+1 := ⟨t-1,by omega⟩
    have h3 : p^(x+1) + p^x ≤ sigma 1 (p^(x+1)) := by
      rw [sigma_one_apply_prime_pow pp,Finset.sum_range_succ]
      rw [add_comm]
      exact Nat.add_le_add_right (Finset.single_le_sum (f:=fun i => p^i)
        (fun _ _ => Nat.zero_le _) (by simp)) _
    have h4 := Nat.mul_le_mul_left S h3
    rw [eq,mul_add,← sdef,add_mul,pow_succ] at h4
    have a := Nat.le_mul_of_pos_right E (pow_pos pp.pos x)
    by_contra! lt
    have h5 := Nat.mul_lt_mul_of_pos_right lt (pow_pos pp.pos x)
    rw [add_mul,mul_assoc d,mul_comm p] at h5
    omega
  have pl : u < p+2 := by
    apply (Nat.div_lt_iff_lt_mul dp).mpr
    rw [mul_comm (p+2), mul_add]
    omega
  have mem : p ∈ [u-1,u] := by simp only [List.mem_cons,List.not_mem_nil,or_false];omega
  have ok := List.all_eq_true.mp test p mem
  rw [Bool.and_eq_true,decide_eq_true_eq] at ok
  have tu : t < 11 := by
    by_contra! h
    exact (not_le_of_gt sz) (ok.1.trans (Nat.mul_le_mul_left J (Nat.pow_le_pow_right pp.pos h)))
  have tm : t ∈ List.range' 1 10 := List.mem_range'.mpr ⟨t-1,by omega,by omega⟩
  have bad := of_decide_eq_true (List.all_eq_true.mp ok.2 t tm)
  rw [powerSum_eq_sigma pp] at eq
  exact bad eq


private def branchTest (a b i E : ℕ) : Bool :=
  let n := J a b * 13^i
  let s := S a b * powerSum 13 i
  decide (10^21 ≤ n*79^4) || quick n s E ||
    (scan n s 79 3 80 fun z u l => excludes z u E ||
        (decide (u*2850^3 ≤ 2*z*2849^3) &&
          scan z u l 2 2850 fun w v l' => excludes w v E ||
            (decide (v*1700^2 ≤ 2*w*1699^2) &&
              scan w v l' 1 1700 fun h k _ => excludes h k E || lastTest h k E)))

private abbrev Verified : Prop := ∀ a ∈ List.range 14, ∀ b ∈ List.range 10,
  ∀ i ∈ List.range' 1 9, ∀ E ∈ [2,10], branchTest a b i E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 79 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 50) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-79, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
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
    (gp : g.Prime) (gl : 79 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (sz0 : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) (hx : x = 13) (gu : g < 80) (ok : Verified) (em : E ∈ [2,10])
    (eq0 : S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) = 2 * J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) + E) : False := by
  subst x
  have ep : 0 < E := by simp at em; omega
  have jp0 := pb a b
  have L0 : 13 ≤ (13:ℕ)^i := (show 13 ≤ (13:ℕ) by omega).trans (Nat.le_self_pow hi.ne' 13)
  have L1 : 79 ≤ g^c := (show 79 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 79 ≤ k^f := (show 79 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 79 ≤ m^e := (show 79 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 79 ≤ p^t := (show 79 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have small := (Nat.mul_le_mul_left _ (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
  have va : a < 14 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 11^b by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have vb : b < 10 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 11) h).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have il : i ∈ List.range' 1 9 := by
    have vs : i < 10 := by
      by_contra! h
      have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<13) h) (Nat.mul_le_mul L1
          (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
      exact absurd no (by decide)
    rw [List.mem_range']; exact ⟨i-1,by omega,by omega⟩
  have sz1 : J a b*13^i * (g^c*(k^f*(m^e*p^t))) < 10^21 := by simpa only [mul_assoc] using sz0
  have n1 : J a b*13^i * 79^4 < 10^21 := by
    have low := (Nat.mul_le_mul ((show 79 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 79 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 79 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 79 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))
    have h : 79^4 ≤ (g^c*(k^f*(m^e*p^t))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz1
  have eq1 : S a b*sigma 1 (13^i) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2*(J a b*13^i) * (g^c*(k^f*(m^e*p^t))) + E := by
    simpa only [mul_assoc] using eq0
  have jp1 := Nat.mul_pos jp0 (pow_pos xp.pos i)
  have test1 := ok a (List.mem_range.mpr va) b (List.mem_range.mpr vb) i il E em
  simp only [branchTest, ← powerSum_eq_sigma xp,Bool.or_eq_true,decide_eq_true_eq] at test1
  rcases test1 with (no|q)|test1
  · exact (not_le_of_gt n1) no
  · exact quick_ok q jp1 sz1 eq1
  have sz2 : J a b*13^i*g^c * (k^f*(m^e*p^t)) < 10^21 := by simpa only [mul_assoc] using sz0
  have n2 : J a b*13^i*g^c * g^3 < 10^21 := by
    have low := (Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))
    have h : g^3 ≤ (k^f*(m^e*p^t)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz2
  have eq2 : S a b*sigma 1 (13^i)*sigma 1 (g^c) * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(J a b*13^i*g^c) * (k^f*(m^e*p^t)) + E := by
    simpa only [mul_assoc] using eq0
  have jp2 := Nat.mul_pos jp1 (pow_pos gp.pos c)
  have test2 := scan_ok test1 gp (by omega) gl gu hc n2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test2
  rcases test2 with q|⟨geo2,test2⟩
  · have := kp.pos; have := mp.pos; have := pp.pos
    exact excludes_ok q jp2 sz2 eq2 (by positivity)
      (Nat.mul_le_mul (sigma_ge k f kp) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp)))
  have ku : k < 2850 := by
    by_contra! h
    exact too_small3 (v:=2850) (by decide) kp h mp (by omega) pp (by omega) geo2 ep eq2
  have sz3 : J a b*13^i*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using sz0
  have n3 : J a b*13^i*g^c*k^f * k^2 < 10^21 := by
    have low := (Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h : k^2 ≤ (m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz3
  have eq3 : S a b*sigma 1 (13^i)*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*(J a b*13^i*g^c*k^f) * (m^e*p^t) + E := by
    simpa only [mul_assoc] using eq0
  have jp3 := Nat.mul_pos jp2 (pow_pos kp.pos f)
  have test3 := scan_ok test2 kp (by omega) kl ku hf n3
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test3
  rcases test3 with q|⟨geo3,test3⟩
  · have := mp.pos; have := pp.pos
    exact excludes_ok q jp3 sz3 eq3 (by positivity) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp))
  have mu : m < 1700 := by
    by_contra! h
    exact too_small2 (v:=1700) (by decide) mp h pp (by omega) geo3 ep eq3
  have sz4 : J a b*13^i*g^c*k^f*m^e * p^t < 10^21 := by simpa only [mul_assoc] using sz0
  have n4 : J a b*13^i*g^c*k^f*m^e * m^1 < 10^21 := by
    have low := ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    have h : m^1 ≤ p^t := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz4
  have eq4 : S a b*sigma 1 (13^i)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e) * sigma 1 (p^t) = 2*(J a b*13^i*g^c*k^f*m^e) * p^t + E := by
    simpa only [mul_assoc] using eq0
  have jp4 := Nat.mul_pos jp3 (pow_pos mp.pos e)
  have test4 := scan_ok test3 mp (by omega) ml mu he n4
  rw [Bool.or_eq_true] at test4
  rcases test4 with q | last
  · exact excludes_ok q jp4 sz4 eq4 (pow_pos pp.pos t) (sigma_ge p t pp)
  exact last_ok last pp ht ep sz4 eq4

private lemma last_interval {Y p t E : ℕ} (yl : 79*79*79 ≤ Y)
    (pp : p.Prime) (ht : 0 < t) (large : 10096*Y < 3*p+11)
    (sz : 10725*Y*p^t < 10^21)
    (df : ∀ d ∈ (10725*Y*p^t).properDivisors, d.Deficient)
    (balance : sigma 1 (10725*Y*p^t) = 2*(10725*Y*p^t)+E)
    (cp : p.Coprime (10725*Y)) (d6 : 6 ∣ sigma 1 (10725*Y))
    (cov : Covered (10725*Y).properDivisors 11 (10096*Y)) (el : 11 ≤ E) :
    ∃ u ⊆ (10725*Y*p^t).properDivisors, ∑ d ∈ u, d = E := by
  have one : t = 1 := by
    by_contra! h
    have bound := (Nat.pow_le_pow_left (by omega : 100000000 ≤ p) 2).trans
      (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t))
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 10725 yl) bound).trans_lt sz
    exact absurd this (by decide)
  have da := df (10725*Y) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
    lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ pp.one_lt ht.ne')⟩)
  have ds : sigma 1 (10725*Y) < 2*(10725*Y) := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=10725*Y)
    unfold Nat.Deficient at da
    omega
  have gap := Nat.mul_le_mul_right p (show sigma 1 (10725*Y)+6 ≤ 2*(10725*Y) by omega)
  subst t
  rw [pow_one, isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    show sigma 1 p = p+1 by simpa [powerSum] using powerSum_eq_sigma pp 1] at balance
  rw [add_mul,mul_assoc 2] at gap
  rw [mul_add,mul_one] at balance
  have pos : 0 < 10725*Y*p := Nat.mul_pos (by omega) pp.pos
  have mono := properDivisors_mono (dvd_mul_right (10725*Y) p) pos
  rw [pow_one]
  obtain ⟨u,h,h'⟩ := cov E el (by omega)
  exact ⟨u,h.trans mono,h'⟩

private lemma lift_interval {Y q j : ℕ} (yp : 1 ≤ Y) (qp : q.Prime) (ql : 79 ≤ q)
    (nd : q.Coprime (10725*Y)) (cov : Covered (10725*Y).properDivisors 11 (10096*Y))
    (step : 3*q+11 ≤ 10096*Y) :
    Covered (10725*(Y*q^j)).properDivisors 11 (10096*(Y*q^j)) := by
  rw [← mul_assoc,← mul_assoc]
  exact cover_last (by omega) (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (by decide) _) (by omega) (qp.coprime_iff_not_dvd.mp nd) cov step j

private lemma coprime_base {q : ℕ} (a b z : ℕ) (qp : q.Prime) (ql : 79 ≤ q) :
    q.Coprime (10725*R a b z) := by
  have ok (d : ℕ) (hd : 0 < d) (u : d < q) : q.Coprime d :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt u (Nat.le_of_dvd hd h))
  have q5 := ok 5 (by decide) (by omega)
  have q11 := ok 11 (by decide) (by omega)
  have q13 := ok 13 (by decide) (by omega)
  have r := (((ok 3 (by decide) (by omega)).mul_right (q5.pow_right 2)).mul_right q11).mul_right q13
  exact r.mul_right (((q5.pow_right a).mul_right (q11.pow_right b)).mul_right (q13.pow_right z))

private lemma sigma_total {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : x = 13)
    (gp : g.Prime) (gl : 79 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) = S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,a+2),(11,b+1),(x,i),(g,c),(k,f),(m,e),(p,t)]
  have pr : ∀ w ∈ l, w.1.Prime := by
    simp only [l, List.forall_mem_cons]
    exact ⟨by decide,by decide,by decide,xp,gp,kp,mp,pp,by simp⟩
  have pw : l.Pairwise (fun w z => w.1 < z.1) := by
    simp only [l, List.pairwise_cons, List.forall_mem_cons]
    simp; omega
  have eq := sigma_list l pr pw
  simp only [l,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
    powerSum_eq_sigma (by decide : Nat.Prime 3),powerSum_eq_sigma (by decide : Nat.Prime 11),
    powerSum_eq_sigma (by decide : Nat.Prime 5)] at eq
  have d : S a b = powerSum 3 1 * powerSum 5 (a+2) * powerSum 11 (b+1) := rfl
  rw [fbase,d]
  simpa only [mul_assoc] using eq

private lemma excess_upper {a b x g k m p z c f e t : ℕ}
    (xp : x.Prime) (xl : x = 13)
    (gp : g.Prime) (gl : 50 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) - 2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) ≤ 10096 * R a b z * (g^c*(k^f*(m^e*p^t))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+2) 5 (by decide) (by decide) (by decide))
      (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x (z+1) 13 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 50 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 50 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 50 mp (by decide) (by omega)) (sigma_bound p t 50 pp (by decide) (by omega))))))
  subst x
  unfold J S
  rw [powerSum_eq_sigma (by decide : Nat.Prime 11),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add 5 a 2, pow_add 11 b 1] at br
  rw [mul_comm (11^b) (11^1),mul_comm (5^a) (5^2)] at br
  norm_num at br
  rw [mul_comm _ 2767104480,mul_comm _ 4468750000] at br
  rw [pow_succ 13 z, mul_comm (13^z) 13] at br ⊢
  norm_num [R,mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 11] at br
  rw [mul_left_comm (11^b) 13, mul_left_comm (5^a) 13] at br ⊢
  omega

set_option maxHeartbeats 1200000 in
private lemma coverage {a b z g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 79 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (gu : g < 80) (E : ℕ) (df : ∀ d ∈ (J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient)
    (balance : sigma 1 (J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t))))) =
      2*(J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t)))) )+E)
    (el : 11 ≤ E) (eh : E ≤ 10096*R a b z*(g^c*(k^f*(m^e*p^t)))) :
    ∃ u ⊆ (J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, ∑ d ∈ u, d = E := by
  rw [← mul_assoc, prefix_eq] at size ⊢
  have rp : 1 ≤ R a b z := show 0 < 5^a*11^b*13^z by positivity
  have bg : 79 ≤ g^c := gl.trans (Nat.le_self_pow hc.ne' g)
  have bk : 79 ≤ k^f := (show 79 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have bm : 79 ≤ m^e := (show 79 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have ku : k < 110000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (Nat.mul_le_mul_left 10725 rp) (Nat.mul_le_mul bg (Nat.mul_le_mul
      (h.trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 110000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))
        ((show 110000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))).trans_lt size
    exact absurd no (by decide)
  have mu : m < 4000000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (Nat.mul_le_mul_left 10725 rp) (Nat.mul_le_mul bg (Nat.mul_le_mul bk
      (Nat.mul_le_mul (h.trans (Nat.le_self_pow he.ne' m))
        ((show 4000000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))).trans_lt size
    exact absurd no (by decide)
  have vg := Nat.mul_le_mul rp bg
  have vk := Nat.mul_le_mul vg bk
  have vm := Nat.mul_le_mul vk bm
  have c1 := lift_interval (j:=c) rp gp gl (coprime_base a b z gp gl) (base_cov a b z) (by omega)
  have c2 := lift_interval (j:=f) (by omega : 1 ≤ R a b z*g^c) kp (by omega)
    (by rw [← mul_assoc]; exact (coprime_base a b z kp (by omega)).mul_right (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c)) c1 (by omega)
  have c3 := lift_interval (j:=e) (by omega : 1 ≤ R a b z*g^c*k^f) mp (by omega)
    (by rw [← mul_assoc,← mul_assoc]; exact ((coprime_base a b z mp (by omega)).mul_right (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f)) c2 (by omega)
  have cp : p.Coprime (10725*(R a b z*g^c*k^f*m^e)) := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact (((coprime_base a b z pp (by omega)).mul_right (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  by_cases last : 3*p+11 ≤ 10096*(R a b z*g^c*k^f*m^e)
  · have c4 := lift_interval (j:=t) (by omega : 1 ≤ R a b z*g^c*k^f*m^e) pp (by omega) cp c3 last
    simpa only [mul_assoc] using c4 E el (by simpa only [mul_assoc] using eh)
  have bz : b = 0 := by
    by_contra! nz
    have r : 11 ≤ R a b z := ((Nat.le_self_pow nz 11).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity))) |>.trans (Nat.le_mul_of_pos_right _ (show 0 < 13^z by positivity))
    have large := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r bg) bk) bm
    have pu : p < 17500000000 := by
      by_contra! h
      have no := (Nat.mul_le_mul (Nat.mul_le_mul_left 10725 r) (Nat.mul_le_mul bg (Nat.mul_le_mul bk
        (Nat.mul_le_mul bm (h.trans (Nat.le_self_pow ht.ne' p)))))).trans_lt size
      exact absurd no (by decide)
    omega
  let A := 10725*(R a b z*g^c*k^f*m^e)
  have ne : sigma 1 (p^t) ≠ 0 := (lt_of_lt_of_le (pow_pos pp.pos t) (sigma_ge p t pp)).ne'
  have eq : sigma 1 A * sigma 1 (p^t) =
      (S a b * (sigma 1 (13^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))) * sigma 1 (p^t) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right t)]
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      (by decide : Nat.Prime 13) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [A,mul_assoc] using h
  have d6 : 6 ∣ sigma 1 A := by
    rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ne) eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [bz];decide) _) _
  rw [← mul_assoc, prefix_eq] at df balance
  have res := last_interval vm pp ht (by omega) (by simpa only [mul_assoc] using size)
    (by simpa only [mul_assoc] using df) (by simpa only [mul_assoc] using balance) cp d6 c3 el
  simpa only [mul_assoc] using res

set_option maxHeartbeats 1200000 in
private lemma certify {a b z g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 79 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (hw : (J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t))))).Weird)
    (cut : g < 80) (df : ∀ d ∈ (J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient) (ok : Verified) : False := by
  have xp : Nat.Prime 13 := by decide
  let n := J a b * (13^(z+1)*(g^c*(k^f*(m^e*p^t))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = S a b * (sigma 1 (13^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := sigma_total xp rfl gp gl kp kl mp ml pp pl
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ 10096 * R a b z * ((g^c*(k^f*(m^e*p^t)))) := by
    unfold E
    rw [eq]
    exact excess_upper xp rfl gp (by omega) kp kl mp ml pp pl
  by_cases L : 11 ≤ E
  · exact coverage gp gl hc kp kl hf mp ml he pp pl ht size cut E df (by change sigma 1 n = 2*n+E; unfold E;omega) L bound
  have d4 : 4 ∣ sigma 1 n := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have oddJ : Odd (J a b) := (by decide : Odd 825).mul (((by decide : Odd 5).pow).mul ((by decide : Odd 11).pow))
  have odd : Odd n := oddJ.mul (((xp.odd_of_ne_two (by omega)).pow).mul (((gp.odd_of_ne_two (by omega)).pow).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul
    (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow)))))
  have jb0 := jb a b
  have member (v : ℕ) (dv : v ∣ J a b) (lt : v < J a b) : v ∈ n.properDivisors := by
    have pos : 0 < (13^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
      have := xp.pos;have := gp.pos; have := kp.pos; have := mp.pos; have := pp.pos; positivity
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  by_cases h6 : E = 6
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,5},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h6]; decide
  have em : E ∈ [2,10] := by
    obtain ⟨w,hw⟩ := odd
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold E
    omega
  exfalso
  apply scan_excludes xp (Nat.succ_pos z) gp gl hc kp kl hf mp ml he pp pl ht size rfl cut ok em
  rw [← eq, mul_assoc 2]
  change sigma 1 n = 2*n+E
  unfold E;omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddThreeAfterSeventyNine

open OddThreeAfterSeventyNine

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have variablePower (w : ℕ × ℕ) (p l : ℕ) (hw : p = w.1) (he : l ≤ w.2) : ∃ a, w = (p,a+l) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
    exact ⟨a,Prod.ext hw.symm (ha.trans (add_comm _ _))⟩
  intro closes xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(k,f),(m,e),(p,t)] =>
    obtain ⟨kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs with | cons hx hs =>
    cases hs with | cons hg hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := variablePower _ 5 2 h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := variablePower _ 11 1 h7.2.1 h7.2.2.1
    obtain ⟨z,rfl⟩ := variablePower _ 13 1 hx.2.1 hx.2.2.1
    obtain ⟨c,rfl⟩ := variablePower _ 79 1 hg.2.1 hg.2.2.1
    have gp : Nat.Prime 79 := hg.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^1*(5^(a+2)*(11^(b+1)*(13^(z+1)*(79^(c+1)*(k^f*(m^e*p^t)))))) =
        J a b * (13^(z+1)*(79^(c+1)*(k^f*(m^e*p^t)))) := by
      rw [fbase];simp only [mul_assoc]
    rw [pack]
    intro size weird defic
    exact certify gp le_rfl (Nat.succ_pos c) kp kl hf mp ml he pp pl ht size weird (by decide) defic checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ => simp at hl

