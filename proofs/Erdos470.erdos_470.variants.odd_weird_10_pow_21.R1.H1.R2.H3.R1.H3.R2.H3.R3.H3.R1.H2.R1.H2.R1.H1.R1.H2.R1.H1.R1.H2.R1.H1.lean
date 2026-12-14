import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Credit: @para1lel
/-
# Lowering the cutoff after 3·5ᵃ·11ᵇ·17ⁱ to 19

For a prefix 2805Y we realize [14,2365Y] by subset sums of proper divisors.
Adjoin a fresh prime q by inserting q, 3q, 5q and 11q, then using residue
classes. If the interval is too short for the second or third fresh prime,
size forces Y < 166 or Y < 8370 respectively. In those ranges a deficient
prefix has deficit at least 30. The geometric bound then rules out abundance.
If the last prime p is too large for this argument, show that 6 divides
σ(n/p). Its deficit makes the excess fit in the preceding interval.

Among excesses below 14 only 2 and 10 need checking. They imply a ≥ 2,
so we can assume the first fresh prime is below 39 by the given hypothesis.
Project σ(n) = 2n + E modulo successive prefix divisor sums. For a very
small positive deficit with three factors left, AM–GM gives a lower bound
on their product contradicting n < 10²¹.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddSeventeenCutoff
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
private abbrev J (a b : ℕ) := 165*(5^a*11^b)
private abbrev S (a b : ℕ) := 4*powerSum 5 (a+1)*powerSum 11 (b+1)
private lemma jb (a b : ℕ) : 165 ≤ J a b := Nat.le_mul_of_pos_right _ (by positivity)

private lemma pb (a b : ℕ) : 0 < J a b := lt_of_lt_of_le (by decide) (jb a b)

private lemma fbase (a b : ℕ) : J a b = 3^1*5^(a+1)*11^(b+1) := by unfold J;rw [pow_add,pow_add];ring

private lemma cover_last {m p T : ℕ} (hm : 11 < m) (h3 : 3 ∣ m) (h5 : 5 ∣ m)
    (h11 : 11 ∣ m) (hp : 17 ≤ p) (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 14 T)
    (step : 2*p + 14 ≤ T) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 14 (T * p ^ e) := by
  have mp : 0 < m := by omega
  have pp : 0 < p := by omega
  have hres := residues_of_cover pp hnd (by omega : 14+p-1 ≤ T) hcov
  have first : Covered (m*p).properDivisors 14 (T*p) := by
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

private abbrev R (a b z : ℕ) := 5^a*11^b*17^z

private lemma base_cov (a b z : ℕ) : Covered (2805 * R a b z).properDivisors 14 (2365 * R a b z) := by
  have base : Covered (2805:ℕ).properDivisors 14 2365 :=
    checkDivSet_sound (specs := [(3,1),(5,1),(11,1),(17,1)]) (prefLen := 10) (targetSum := 2379) (by decide +kernel)
  have r5 : Residues 2805 5 48 := checkResidues_sound (ds:=[1,3,11,33]) (by decide +kernel)
  have r11 : Residues 2805 11 90 := checkResidues_sound (ds:=[1,3,5,15]) (by decide +kernel)
  have r13 : Residues 2805 17 90 := checkResidues_sound (ds:=[1,3,5,11,15]) (by decide +kernel)
  have c1 := cover_mul_pow (by decide) (by decide) r5 base (by decide) a
  have h : 0 < 5^a := by positivity
  have pos : 0 < 2805*5^a := by positivity
  have c2 := cover_mul_pow pos (by decide) (residues_mono (dvd_mul_right _ _) pos r11) c1 (by omega) b
  have v := Nat.mul_pos h (show 0 < 11^b by positivity)
  have pos2 := Nat.mul_pos pos (show 0 < 11^b by positivity)
  have step : 17*14+90 ≤ 2365*5^a*11^b+1 := by rw [mul_assoc];omega
  have c3 := cover_mul_pow pos2 (by decide) (residues_mono
    (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)) pos2 r13) c2 step z
  simpa only [R,mul_assoc] using c3

private lemma prefix_eq (a b z : ℕ) : J a b * 17^(z+1) = 2805 * R a b z := by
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
  (List.range' 19 (limit-19)).filter fun x => Nat.gcd x (Nat.factorial 18) == 1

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

private lemma sigma_gt (p e : ℕ) (hp : p.Prime) (he : 0 < e) : p^e+1 ≤ sigma 1 (p^e) := by
  rw [sigma_one_apply_prime_pow hp]
  have hs : ({e,0} : Finset ℕ) ⊆ Finset.range (e+1) := by simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff,Finset.mem_range];omega
  have h := Finset.sum_le_sum_of_subset (f:=fun i => p^i) hs
  simpa [he.ne'] using h

private lemma tight_prefix {J S E x y z u v w : ℕ}
    (low : 2900*(2*J+E) ≤ 2901*S) (cap : 10^21 ≤ J*8700^3)
    (hx : x+1 ≤ u) (hy : y+1 ≤ v) (hz : z+1 ≤ w)
    (pos : 0 < x*(y*z)) (bound : J*(x*(y*z)) < 10^21)
    (eq : S*(u*(v*w)) = 2*J*(x*(y*z))+E) : False := by
  let d := x*(y*z)
  let A := x*y+y*z+z*x
  have h1 : d+A+1 ≤ u*(v*w) := by
    apply le_trans _ (Nat.mul_le_mul hx (Nat.mul_le_mul hy hz))
    unfold d A; nlinarith
  have h2 := (Nat.mul_le_mul_left S h1).trans eq.le
  have h3 := Nat.mul_le_mul_right d low
  have h4 : E ≤ E*d := Nat.le_mul_of_pos_right _ pos
  have sa : 0 < S := by
    have : 0 < J := Nat.pos_of_ne_zero (by intro h;rw [h] at cap;norm_num at cap)
    omega
  rw [mul_add,mul_add] at h2
  have h5 : 2900*A < d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=S)
    rw [mul_left_comm]
    change S*d+S*A+S*1 ≤ 2*J*d+E at h2
    simp only [mul_assoc,mul_add,add_mul] at h3
    rw [mul_assoc 2 J d] at h2
    omega
  have h := triple_geom (x*y) (y*z) (z*x)
  rw [show 27*(x*y)*(y*z)*(z*x) = 27*d^2 by unfold d; ring] at h
  have cmp : 8700^3*d^2 ≤ (2900*A)^3 := by
    rw [mul_pow 2900 A 3]
    exact (show 8700^3*d^2 = 2900^3*(27*d^2) by ring).le.trans (Nat.mul_le_mul_left _ h)
  have lt := lt_of_le_of_lt cmp (Nat.pow_lt_pow_left h5 (by decide : (3:ℕ) ≠ 0))
  rw [show d^3 = d*d^2 by ring] at lt
  exact (not_le_of_gt bound) (cap.trans (Nat.mul_le_mul_left _ (Nat.lt_of_mul_lt_mul_right lt).le))

private def branchTest (a b i E : ℕ) : Bool :=
  let n := J a b * 17^i
  let s := S a b * powerSum 17 i
  decide (10^21 ≤ n*19^4) || quick n s E ||
    (scan n s 19 3 39 fun z u l => excludes z u E ||
        (decide (2900*(2*z+E) ≤ 2901*u) && decide (10^21 ≤ z*8700^3)) ||
        (decide (u*400^3 ≤ 2*z*399^3) &&
          scan z u l 2 400 fun w v l' => excludes w v E ||
            (decide (v*2400^2 ≤ 2*w*2399^2) &&
              scan w v l' 1 2400 fun h k _ => excludes h k E)))

private abbrev Verified : Prop := ∀ a ∈ List.range 18, ∀ b ∈ List.range 12,
  ∀ i ∈ List.range' 1 11, ∀ E ∈ [2,10], branchTest a b i E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 19 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 18) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-19, by omega, by omega⟩,cop⟩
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
    (gp : g.Prime) (gl : 19 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (sz0 : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) (hx : x = 17) (gu : g < 39) (ok : Verified) (em : E ∈ [2,10])
    (eq0 : S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) = 2 * J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) + E) : False := by
  subst x
  have ep : 0 < E := by simp at em; omega
  have jp0 := pb a b
  have L0 : 17 ≤ (17:ℕ)^i := (show 17 ≤ (17:ℕ) by omega).trans (Nat.le_self_pow hi.ne' 17)
  have L1 : 19 ≤ g^c := (show 19 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 19 ≤ k^f := (show 19 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 19 ≤ m^e := (show 19 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 19 ≤ p^t := (show 19 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have small := (Nat.mul_le_mul_left _ (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
  have va : a < 18 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 11^b by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have vb : b < 12 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 11) h).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have il : i ∈ List.range' 1 11 := by
    have vs : i < 12 := by
      by_contra! h
      have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul
        (Nat.pow_le_pow_right (by decide : 0<17) h) (Nat.mul_le_mul L1
          (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
      exact absurd no (by decide)
    rw [List.mem_range']; exact ⟨i-1,by omega,by omega⟩
  have sz1 : J a b*17^i * (g^c*(k^f*(m^e*p^t))) < 10^21 := by simpa only [mul_assoc] using sz0
  have n1 : J a b*17^i * 19^4 < 10^21 := by
    have low := (Nat.mul_le_mul ((show 19 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 19 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 19 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 19 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))
    have h : 19^4 ≤ (g^c*(k^f*(m^e*p^t))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz1
  have eq1 : S a b*sigma 1 (17^i) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2*(J a b*17^i) * (g^c*(k^f*(m^e*p^t))) + E := by
    simpa only [mul_assoc] using eq0
  have jp1 := Nat.mul_pos jp0 (pow_pos xp.pos i)
  have test1 := ok a (List.mem_range.mpr va) b (List.mem_range.mpr vb) i il E em
  simp only [branchTest, ← powerSum_eq_sigma xp,Bool.or_eq_true,decide_eq_true_eq] at test1
  rcases test1 with (no|q)|test1
  · exact (not_le_of_gt n1) no
  · exact quick_ok q jp1 sz1 eq1
  have sz2 : J a b*17^i*g^c * (k^f*(m^e*p^t)) < 10^21 := by simpa only [mul_assoc] using sz0
  have n2 : J a b*17^i*g^c * g^3 < 10^21 := by
    have low := (Nat.mul_le_mul ((show g ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show g ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show g ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))
    have h : g^3 ≤ (k^f*(m^e*p^t)) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz2
  have eq2 : S a b*sigma 1 (17^i)*sigma 1 (g^c) * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(J a b*17^i*g^c) * (k^f*(m^e*p^t)) + E := by
    simpa only [mul_assoc] using eq0
  have jp2 := Nat.mul_pos jp1 (pow_pos gp.pos c)
  have test2 := scan_ok test1 gp (by omega) gl gu hc n2
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test2
  rcases test2 with (q|⟨low,cap⟩)|⟨geo2,test2⟩
  · have := kp.pos; have := mp.pos; have := pp.pos
    exact excludes_ok q jp2 sz2 eq2 (by positivity)
      (Nat.mul_le_mul (sigma_ge k f kp) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp)))
  · have := kp.pos;have := mp.pos;have := pp.pos
    exact tight_prefix low cap (sigma_gt k f kp hf) (sigma_gt m e mp he) (sigma_gt p t pp ht) (by positivity) sz2 eq2
  have ku : k < 400 := by
    by_contra! h
    exact too_small3 (v:=400) (by decide) kp h mp (by omega) pp (by omega) geo2 ep eq2
  have sz3 : J a b*17^i*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using sz0
  have n3 : J a b*17^i*g^c*k^f * k^2 < 10^21 := by
    have low := (Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h : k^2 ≤ (m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz3
  have eq3 : S a b*sigma 1 (17^i)*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*(J a b*17^i*g^c*k^f) * (m^e*p^t) + E := by
    simpa only [mul_assoc] using eq0
  have jp3 := Nat.mul_pos jp2 (pow_pos kp.pos f)
  have test3 := scan_ok test2 kp (by omega) kl ku hf n3
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test3
  rcases test3 with q|⟨geo3,test3⟩
  · have := mp.pos; have := pp.pos
    exact excludes_ok q jp3 sz3 eq3 (by positivity) (Nat.mul_le_mul (sigma_ge m e mp) (sigma_ge p t pp))
  have mu : m < 2400 := by
    by_contra! h
    exact too_small2 (v:=2400) (by decide) mp h pp (by omega) geo3 ep eq3
  have sz4 : J a b*17^i*g^c*k^f*m^e * p^t < 10^21 := by simpa only [mul_assoc] using sz0
  have n4 : J a b*17^i*g^c*k^f*m^e * m^1 < 10^21 := by
    have low := ((show m ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))
    have h : m^1 ≤ p^t := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz4
  have eq4 : S a b*sigma 1 (17^i)*sigma 1 (g^c)*sigma 1 (k^f)*sigma 1 (m^e) * sigma 1 (p^t) = 2*(J a b*17^i*g^c*k^f*m^e) * p^t + E := by
    simpa only [mul_assoc] using eq0
  have jp4 := Nat.mul_pos jp3 (pow_pos mp.pos e)
  have test4 := scan_ok test3 mp (by omega) ml mu he n4
  exact excludes_ok test4 jp4 sz4 eq4 (pow_pos pp.pos t) (sigma_ge p t pp)

private lemma last_interval {Y p t E : ℕ} (yl : 19*21*23 ≤ Y)
    (pp : p.Prime) (ht : 0 < t) (large : 2365*Y < 2*p+14)
    (sz : 2805*Y*p^t < 10^21)
    (df : ∀ d ∈ (2805*Y*p^t).properDivisors, d.Deficient)
    (balance : sigma 1 (2805*Y*p^t) = 2*(2805*Y*p^t)+E)
    (cp : p.Coprime (2805*Y)) (d6 : 6 ∣ sigma 1 (2805*Y))
    (cov : Covered (2805*Y).properDivisors 14 (2365*Y)) (el : 14 ≤ E) :
    ∃ u ⊆ (2805*Y*p^t).properDivisors, ∑ d ∈ u, d = E := by
  have one : t = 1 := by
    by_contra! h
    have bound := (Nat.pow_le_pow_left (by omega : 7000000 ≤ p) 2).trans
      (Nat.pow_le_pow_right pp.pos (by omega : 2 ≤ t))
    have := (Nat.mul_le_mul (Nat.mul_le_mul_left 2805 yl) bound).trans_lt sz
    exact absurd this (by decide)
  have da := df (2805*Y) (Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _,
    lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ pp.one_lt ht.ne')⟩)
  have ds : sigma 1 (2805*Y) < 2*(2805*Y) := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=2805*Y)
    unfold Nat.Deficient at da
    omega
  have gap := Nat.mul_le_mul_right p (show sigma 1 (2805*Y)+6 ≤ 2*(2805*Y) by omega)
  subst t
  rw [pow_one, isMultiplicative_sigma.map_mul_of_coprime cp.symm,
    show sigma 1 p = p+1 by simpa [powerSum] using powerSum_eq_sigma pp 1] at balance
  rw [add_mul,mul_assoc 2] at gap
  rw [mul_add,mul_one] at balance
  have pos : 0 < 2805*Y*p := Nat.mul_pos (by omega) pp.pos
  have mono := properDivisors_mono (dvd_mul_right (2805*Y) p) pos
  rw [pow_one]
  obtain ⟨u,h,h'⟩ := cov E el (by omega)
  exact ⟨u,h.trans mono,h'⟩

private lemma lift_interval {Y q j : ℕ} (yp : 1 ≤ Y) (qp : q.Prime) (ql : 19 ≤ q)
    (nd : q.Coprime (2805*Y)) (cov : Covered (2805*Y).properDivisors 14 (2365*Y))
    (step : 2*q+14 ≤ 2365*Y) :
    Covered (2805*(Y*q^j)).properDivisors 14 (2365*(Y*q^j)) := by
  rw [← mul_assoc,← mul_assoc]
  exact cover_last (by omega) (dvd_mul_of_dvd_left (by decide) _) (dvd_mul_of_dvd_left (by decide) _)
    (dvd_mul_of_dvd_left (by decide) _) (by omega) (qp.coprime_iff_not_dvd.mp nd) cov step j

private lemma coprime_base {q : ℕ} (a b z : ℕ) (qp : q.Prime) (ql : 19 ≤ q) :
    q.Coprime (2805*R a b z) := by
  have ok (d : ℕ) (hd : 0 < d) (u : d < q) : q.Coprime d :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt u (Nat.le_of_dvd hd h))
  have q5 := ok 5 (by decide) (by omega)
  have q11 := ok 11 (by decide) (by omega)
  have q13 := ok 17 (by decide) (by omega)
  have r := (((ok 3 (by decide) (by omega)).mul_right (q5.pow_right 1)).mul_right q11).mul_right q13
  exact r.mul_right (((q5.pow_right a).mul_right (q11.pow_right b)).mul_right (q13.pow_right z))

private lemma sigma_total {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : x = 17)
    (gp : g.Prime) (gl : 19 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) = S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := by
  let l : List (ℕ × ℕ) := [(3,1),(5,a+1),(11,b+1),(x,i),(g,c),(k,f),(m,e),(p,t)]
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
  have d : S a b = powerSum 3 1 * powerSum 5 (a+1) * powerSum 11 (b+1) := rfl
  rw [fbase,d]
  simpa only [mul_assoc] using eq

private lemma excess_upper {a b x g k m p z c f e t : ℕ}
    (xp : x.Prime) (xl : x = 17)
    (gp : g.Prime) (gl : 19 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) - 2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) ≤ 2365 * R a b z * (g^c*(k^f*(m^e*p^t))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by decide))
      (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x (z+1) 17 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 19 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 19 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 19 mp (by decide) (by omega)) (sigma_bound p t 19 pp (by decide) (by omega))))))
  subst x
  unfold J S
  rw [powerSum_eq_sigma (by decide : Nat.Prime 11),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add 5 a 1, pow_add 11 b 1] at br
  rw [mul_comm (11^b) (11^1),mul_comm (5^a) (5^1)] at br
  norm_num at br
  rw [mul_comm _ 67184640,mul_comm _ 121850135] at br
  rw [pow_succ 17 z, mul_comm (17^z) 17] at br ⊢
  norm_num [R,mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 11] at br
  rw [mul_left_comm (11^b) 17, mul_left_comm (5^a) 17] at br ⊢
  omega

private lemma too_large {a b x g k m p z c f e t : ℕ}
    (xp : x.Prime) (xl : x = 17)
    (gp : g.Prime) (gl : 170 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) ≤ 2*(J a b * (x^(z+1)*(g^c*(k^f*(m^e*p^t))))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+1) 5 (by decide) (by decide) (by decide))
      (sigma_bound 11 (b+1) 11 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x (z+1) 17 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 170 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 170 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 170 mp (by decide) (by omega)) (sigma_bound p t 170 pp (by decide) (by omega))))))
  subst x
  unfold J S
  rw [powerSum_eq_sigma (by decide : Nat.Prime 11),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add 5 a 1, pow_add 11 b 1] at br
  rw [mul_comm (11^b) (11^1),mul_comm (5^a) (5^1)] at br
  norm_num at br
  rw [mul_comm _ 522067661440,mul_comm _ 780921350000] at br
  rw [pow_succ 17 z, mul_comm (17^z) 17] at br ⊢
  norm_num [R,mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 11] at br
  rw [mul_left_comm (11^b) 17, mul_left_comm (5^a) 17] at br ⊢
  omega

private def smallTest (a b z g c : ℕ) : Bool :=
  let y := R a b z*g^c
  let s := S a b * powerSum 17 (z+1) * powerSum g c
  (decide (166 ≤ y) || decide (5610*y ≤ s) || decide (s+30 ≤ 5610*y)) &&
  (decide (8370 ≤ y*(g+2)) || (candidates 443).all fun k =>
    decide (k < g+2) || decide (8370 ≤ y*k) || decide (5610*(y*k) ≤ s*powerSum k 1) ||
      decide (s*powerSum k 1 + 30 ≤ 5610*(y*k)))

private abbrev SmallVerified : Prop := ∀ a ∈ List.range 2, ∀ b ∈ List.range 2, ∀ z ∈ List.range 2,
  ∀ g ∈ candidates 170, ∀ c ∈ [1,2], smallTest a b z g c = true

private theorem small_checked : SmallVerified := by decide +kernel

private lemma member_prime {p l : ℕ} (pp : p.Prime) (lo : 19 ≤ p) (hi : p < l) : p ∈ candidates l := by
  have cop : p.Coprime (Nat.factorial 18) := by
    rw [pp.coprime_iff_not_dvd, pp.dvd_factorial];omega
  rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
  exact ⟨⟨p-19,by omega,by omega⟩,cop⟩

private lemma small_ok {a b z g c : ℕ} (gp : g.Prime) (gl : 19 ≤ g) (gu : g < 170)
    (hc : 0 < c) (lo : R a b z*g^c < 399) (rr : R a b z < 25) : smallTest a b z g c = true := by
  have r : 1 ≤ R a b z := show 0 < 5^a*11^b*17^z by positivity
  have a1 : 5^a ≤ R a b z := (Nat.le_mul_of_pos_right _ (show 0 < 11^b by positivity)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 17^z by positivity))
  have b1 : 11^b ≤ R a b z := (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity)).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 17^z by positivity))
  have z1 : 17^z ≤ R a b z := Nat.le_mul_of_pos_left _ (show 0 < 5^a*11^b by positivity)
  have aa : a < 2 := by by_contra! h;exact (not_le_of_gt rr) ((Nat.pow_le_pow_right (by decide : 0 < 5) h).trans a1)
  have bb : b < 2 := by by_contra! h;exact (not_le_of_gt rr) ((show 25 ≤ 11^2 by decide).trans ((Nat.pow_le_pow_right (by decide : 0 < 11) h).trans b1))
  have zz : z < 2 := by by_contra! h;exact (not_le_of_gt rr) ((show 25 ≤ 17^2 by decide).trans ((Nat.pow_le_pow_right (by decide : 0 < 17) h).trans z1))
  have cc : c < 3 := by
    by_contra! h
    have gg := (Nat.pow_le_pow_left gl 3).trans (Nat.pow_le_pow_right gp.pos h)
    exact absurd ((Nat.mul_le_mul r gg).trans_lt lo) (by decide)
  exact small_checked a (List.mem_range.mpr aa) b (List.mem_range.mpr bb) z (List.mem_range.mpr zz)
    g (member_prime gp gl gu) c (by simp;omega)

private lemma strict_prefix {n d : ℕ} (hd : d ∣ n) (lt : d < n)
    (df : ∀ d ∈ n.properDivisors, d.Deficient) : sigma 1 d < 2*d := by
  have hh := df d (Nat.mem_properDivisors.mpr ⟨hd,lt⟩)
  rw [sigma_one_apply]
  have eq := Nat.sum_divisors_eq_sum_properDivisors_add_self (n:=d)
  unfold Nat.Deficient at hh;omega

private lemma gap_three {y s : ℕ} (yp : 0 < y) (gap : s+30 ≤ 5610*y) :
    s*(780*y)^3 ≤ 2*(2805*y)*(780*y-1)^3 := by
  have up := Nat.mul_le_mul_right ((780*y)^3) gap
  generalize hv : 780*y-1 = v
  have hv' : 780*y = v+1 := by omega
  rw [hv'] at up ⊢
  have eq := congrArg (fun t : ℕ => t*(v+1)^3) hv'
  have eq' := congrArg (fun t : ℕ => t*v^3) hv'
  nlinarith only [up,eq,eq',Nat.zero_le (v^3),Nat.zero_le (v^2),Nat.zero_le v]

private lemma gap_two {y s : ℕ} (yp : 0 < y) (gap : s+30 ≤ 5610*y) :
    s*(780*y)^2 ≤ 2*(2805*y)*(780*y-1)^2 := by
  have up := Nat.mul_le_mul_right ((780*y)^2) gap
  generalize hv : 780*y-1 = v
  have hv' : 780*y = v+1 := by omega
  rw [hv'] at up ⊢
  have eq := congrArg (fun t : ℕ => t*(v+1)^2) hv'
  have eq' := congrArg (fun t : ℕ => t*v^2) hv'
  nlinarith only [up,eq,eq',Nat.zero_le (v^2),Nat.zero_le v]

private lemma lift_k {a b z g k m p c f e t E : ℕ}
    (gp : g.Prime) (gl : 19 ≤ g) (gu : g < 170) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : 2805*(R a b z*g^c)*(k^f*(m^e*p^t)) < 10^21)
    (df : ∀ d ∈ (2805*(R a b z*g^c)*(k^f*(m^e*p^t))).properDivisors, d.Deficient)
    (ep : 0 < E) (balance : sigma 1 (2805*(R a b z*g^c)*(k^f*(m^e*p^t))) = 2*(2805*(R a b z*g^c)*(k^f*(m^e*p^t)))+E) :
    3*k+14 ≤ 2365*(R a b z*g^c) := by
  let y := R a b z*g^c
  let s := S a b * powerSum 17 (z+1) * powerSum g c
  have rp : 1 ≤ R a b z := show 0 < 5^a*11^b*17^z by positivity
  have bg := gl.trans (Nat.le_self_pow hc.ne' g)
  have bk := (show 21 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have yp : 0 < y := Nat.mul_pos rp (pow_pos gp.pos c)
  by_contra! hl
  change 2365*y < 3*k+14 at hl
  have big : 780*y ≤ k := by omega
  have yt : y < 166 := by
    by_contra! h
    have huge := (Nat.mul_le_mul (Nat.mul_le_mul_left 2805 h) (Nat.mul_le_mul ((show 780*166 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 780*166 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 780*166 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))).trans_lt size
    exact absurd huge (by decide)
  have lo : R a b z*g^c < 399 := by exact yt.trans (by decide)
  have rr : R a b z < 25 := by have := (Nat.mul_le_mul_left (R a b z) bg).trans_lt lo;omega
  have test := small_ok gp gl gu hc lo rr
  simp only [smallTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  have sig : sigma 1 (2805*y) = s := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=0) (e:=0) (t:=0)
      (by decide : Nat.Prime 17) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [y,s,pow_zero,isMultiplicative_sigma.map_one,mul_one,mul_assoc,
      powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 17)] using h
  have less : s < 5610*y := by
    have more : 1 < k^f*(m^e*p^t) := by
      have l1 := one_lt_pow₀ mp.one_lt he.ne'
      have l2 := one_lt_pow₀ pp.one_lt ht.ne'
      exact one_lt_mul_of_lt_of_le (one_lt_pow₀ kp.one_lt hf.ne') (one_lt_mul_of_lt_of_le l1 l2.le).le
    have ds := strict_prefix (dvd_mul_right (2805*y) _) (lt_mul_of_one_lt_right (by omega) more) df
    rw [sig] at ds;omega
  have gap : s+30 ≤ 5610*y := by
    change s < 5610*(R a b z*g^c) at less
    exact test.1.resolve_left (by unfold s at less;unfold y at yt;omega)
  have eq : s * (sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))) = 2*(2805*y) * (k^f*(m^e*p^t)) + E := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      (by decide : Nat.Prime 17) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc,prefix_eq] at h
    rw [← mul_assoc 2] at balance
    simp only [mul_assoc] at balance h
    rw [h] at balance
    simpa only [y,s,mul_assoc,powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 17)] using balance
  exact too_small3 (v:=780*y) (by omega) kp big mp (by omega) pp (by omega) (gap_three yp gap) ep eq

private lemma lift_m {a b z g k m p c f e t E : ℕ}
    (gp : g.Prime) (gl : 19 ≤ g) (gu : g < 170) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : 2805*(R a b z*g^c*k^f)*(m^e*p^t) < 10^21)
    (df : ∀ d ∈ (2805*(R a b z*g^c*k^f)*(m^e*p^t)).properDivisors, d.Deficient)
    (ep : 0 < E) (balance : sigma 1 (2805*(R a b z*g^c*k^f)*(m^e*p^t)) = 2*(2805*(R a b z*g^c*k^f)*(m^e*p^t))+E) :
    3*m+14 ≤ 2365*(R a b z*g^c*k^f) := by
  let y := R a b z*g^c*k^f
  let s := S a b * powerSum 17 (z+1) * powerSum g c * powerSum k f
  have rp : 1 ≤ R a b z := show 0 < 5^a*11^b*17^z by positivity
  have bg := gl.trans (Nat.le_self_pow hc.ne' g)
  have bk := (show 21 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have yp : 0 < y := Nat.mul_pos (Nat.mul_pos rp (pow_pos gp.pos c)) (pow_pos kp.pos f)
  by_contra! hl
  change 2365*y < 3*m+14 at hl
  have big : 780*y ≤ m := by omega
  have yt : y < 8370 := by
    by_contra! h
    have huge := (Nat.mul_le_mul (Nat.mul_le_mul_left 2805 h) (Nat.mul_le_mul ((show 780*8370 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 780*8370 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))).trans_lt size
    exact absurd huge (by decide)
  have lo : R a b z*g^c < 399 := by have := (Nat.mul_le_mul_left (R a b z*g^c) bk).trans_lt yt;omega
  have rr : R a b z < 25 := by have := (Nat.mul_le_mul_left (R a b z) bg).trans_lt lo;omega
  have test := small_ok gp gl gu hc lo rr
  simp only [smallTest,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at test
  have sig : sigma 1 (2805*y) = s := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=0) (t:=0)
      (by decide : Nat.Prime 17) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [y,s,pow_zero,isMultiplicative_sigma.map_one,mul_one,mul_assoc,
      powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 17)] using h
  have less : s < 5610*y := by
    have more : 1 < m^e*p^t := by
      have l1 := one_lt_pow₀ mp.one_lt he.ne'
      have l2 := one_lt_pow₀ pp.one_lt ht.ne'
      exact one_lt_mul_of_lt_of_le l1 l2.le
    have ds := strict_prefix (dvd_mul_right (2805*y) _) (lt_mul_of_one_lt_right (by omega) more) df
    rw [sig] at ds;omega
  have gap : s+30 ≤ 5610*y := by
    have hf1 : f = 1 := by
      by_contra! h
      have kk := (Nat.pow_le_pow_left (by omega : 21 ≤ k) 2).trans (Nat.pow_le_pow_right kp.pos (by omega : 2 ≤ f))
      exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul rp bg) kk).trans_lt yt) (by decide)
    subst f
    have ku : k < 443 := by
      have l := (Nat.mul_le_mul_right (k^1) (Nat.mul_le_mul rp bg)).trans_lt yt
      rw [pow_one] at l;omega
    have small : R a b z*g^c*k < 8370 := by simpa only [pow_one,y] using yt
    have nk := (Nat.mul_le_mul_left (R a b z*g^c) kl).trans_lt small
    have good := List.all_eq_true.mp (test.2.resolve_left (not_le_of_gt nk)) k (member_prime kp (by omega) ku)
    simp only [Bool.or_eq_true,decide_eq_true_eq] at good
    simp only [y,s,pow_one] at less ⊢
    exact good.resolve_left (by omega)
  have eq : s * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*(2805*y) * (m^e*p^t) + E := by
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      (by decide : Nat.Prime 17) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc,prefix_eq] at h
    rw [← mul_assoc 2] at balance
    simp only [mul_assoc] at balance h
    rw [h] at balance
    simpa only [y,s,mul_assoc,powerSum_eq_sigma gp,powerSum_eq_sigma kp,powerSum_eq_sigma (by decide : Nat.Prime 17)] using balance
  exact too_small2 (v:=780*y) (by omega) mp big pp (by omega) (gap_two yp gap) ep eq


set_option maxHeartbeats 1600000 in
private lemma coverage {a b z g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 19 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (gu : g < 170) (E : ℕ) (df : ∀ d ∈ (J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient)
    (balance : sigma 1 (J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t))))) =
      2*(J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t)))) )+E)
    (el : 14 ≤ E) (eh : E ≤ 2365*R a b z*(g^c*(k^f*(m^e*p^t)))) :
    ∃ u ⊆ (J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, ∑ d ∈ u, d = E := by
  rw [← mul_assoc, prefix_eq] at size ⊢
  have rp : 1 ≤ R a b z := show 0 < 5^a*11^b*17^z by positivity
  have bg : 19 ≤ g^c := gl.trans (Nat.le_self_pow hc.ne' g)
  have bk : 21 ≤ k^f := (show 21 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have bm : 23 ≤ m^e := (show 23 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have ku := lift_k (a:=a) (b:=b) (z:=z) (c:=c) (f:=f) (e:=e) (t:=t) (E:=E)
    gp gl gu hc kp kl hf mp ml he pp pl ht (by simpa only [mul_assoc] using size)
    (by rw [← mul_assoc,prefix_eq] at df;simpa only [mul_assoc] using df) (by omega)
    (by rw [← mul_assoc,prefix_eq] at balance;simpa only [mul_assoc] using balance)
  have mu := lift_m (a:=a) (b:=b) (z:=z) (c:=c) (f:=f) (e:=e) (t:=t) (E:=E)
    gp gl gu hc kp kl hf mp ml he pp pl ht (by simpa only [mul_assoc] using size)
    (by rw [← mul_assoc,prefix_eq] at df;simpa only [mul_assoc] using df) (by omega)
    (by rw [← mul_assoc,prefix_eq] at balance;simpa only [mul_assoc] using balance)
  have vg := Nat.mul_le_mul rp bg
  have vk := Nat.mul_le_mul vg bk
  have vm := Nat.mul_le_mul vk bm
  have c1 := lift_interval (j:=c) rp gp gl (coprime_base a b z gp gl) (base_cov a b z) (by omega)
  have c2 := lift_interval (j:=f) (by omega : 1 ≤ R a b z*g^c) kp (by omega)
    (by rw [← mul_assoc]; exact (coprime_base a b z kp (by omega)).mul_right (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c)) c1 (by omega)
  have c3 := lift_interval (j:=e) (by omega : 1 ≤ R a b z*g^c*k^f) mp (by omega)
    (by rw [← mul_assoc,← mul_assoc]; exact ((coprime_base a b z mp (by omega)).mul_right (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f)) c2 (by omega)
  have cp : p.Coprime (2805*(R a b z*g^c*k^f*m^e)) := by
    rw [← mul_assoc,← mul_assoc,← mul_assoc]
    exact (((coprime_base a b z pp (by omega)).mul_right (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e)
  by_cases last : 2*p+14 ≤ 2365*(R a b z*g^c*k^f*m^e)
  · have c4 := lift_interval (j:=t) (by omega : 1 ≤ R a b z*g^c*k^f*m^e) pp (by omega) cp c3 last
    simpa only [mul_assoc] using c4 E el (by simpa only [mul_assoc] using eh)
  have small : R a b z*g^c*k^f*m^e < 17500000 := by
    by_contra! h
    have large : 1175*17500000 ≤ p := by omega
    have no := (Nat.mul_le_mul (Nat.mul_le_mul_left 2805 h)
      (large.trans (Nat.le_self_pow ht.ne' p))).trans_lt (show 2805*(R a b z*g^c*k^f*m^e)*p^t < 10^21 by simpa only [mul_assoc] using size)
    exact absurd no (by decide)
  let A := 2805*(R a b z*g^c*k^f*m^e)
  have ne : sigma 1 (p^t) ≠ 0 := (lt_of_lt_of_le (pow_pos pp.pos t) (sigma_ge p t pp)).ne'
  have eq : sigma 1 A * sigma 1 (p^t) =
      (S a b * (sigma 1 (17^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*sigma 1 (m^e))))) * sigma 1 (p^t) := by
    rw [← isMultiplicative_sigma.map_mul_of_coprime (cp.symm.pow_right t)]
    have h := sigma_total (a:=a) (b:=b) (i:=z+1) (c:=c) (f:=f) (e:=e) (t:=t)
      (by decide : Nat.Prime 17) rfl gp gl kp kl mp ml pp pl
    rw [← mul_assoc, prefix_eq] at h
    simpa only [A,mul_assoc] using h
  have d6 : 6 ∣ sigma 1 A := by
    rw [Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ne) eq]
    by_cases az : a = 0
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [az];decide) _) _) _
    by_cases bz : b = 0
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [bz];decide) _) _
    by_cases zz : z = 0
    · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (by rw [zz,powerSum_eq_sigma (by decide : Nat.Prime 17)];decide) _) _
    have r : 935 ≤ R a b z := Nat.mul_le_mul (Nat.mul_le_mul
      (Nat.le_self_pow az 5) (Nat.le_self_pow bz 11)) (Nat.le_self_pow zz 17)
    have ksmall : k < 31 := by
      by_contra! big
      have no := (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r bg)
        (big.trans (Nat.le_self_pow hf.ne' k))) ((show 33 ≤ m by omega).trans (Nat.le_self_pow he.ne' m))).trans_lt small
      exact absurd no (by decide)
    have f1 : f = 1 := by
      by_contra! h
      have kk := (Nat.pow_le_pow_left (by omega : 21 ≤ k) 2).trans (Nat.pow_le_pow_right kp.pos (by omega : 2 ≤ f))
      exact absurd ((Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul r bg) kk) bm).trans_lt small) (by decide)
    have d : 6 ∣ sigma 1 (k^f) := by
      have kl' : 21 ≤ k := by omega
      rw [f1, powerSum_eq_sigma kp]
      interval_cases k <;> first | decide | exact absurd kp (by decide)
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left d _) _) _) _
  rw [← mul_assoc, prefix_eq] at df balance
  have res := last_interval vm pp ht (by omega) (by simpa only [mul_assoc] using size)
    (by simpa only [mul_assoc] using df) (by simpa only [mul_assoc] using balance) cp d6 c3 el
  simpa only [mul_assoc] using res

set_option maxHeartbeats 1200000 in
private lemma certify {a b z g k m p c f e t : ℕ}
    (gp : g.Prime) (gl : 19 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (hw : (J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t))))).Weird)
    (df : ∀ d ∈ (J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t))))).properDivisors, d.Deficient) (miss : 0 < a → g < 39) (ok : Verified) : False := by
  have xp : Nat.Prime 17 := by decide
  let n := J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = S a b * (sigma 1 (17^(z+1))*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := sigma_total xp rfl gp gl kp kl mp ml pp pl
  have cut : g < 170 := by
    by_contra! h
    rw [eq] at ab
    exact not_le_of_gt ab (too_large xp rfl gp h kp kl mp ml pp pl)
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ 2365 * R a b z * ((g^c*(k^f*(m^e*p^t)))) := by
    unfold E
    rw [eq]
    exact excess_upper xp rfl gp (by omega) kp kl mp ml pp pl
  by_cases L : 14 ≤ E
  · exact coverage gp gl hc kp kl hf mp ml he pp pl ht size cut E df (by change sigma 1 n = 2*n+E; unfold E;omega) L bound
  have d4 : 4 ∣ sigma 1 n := by
    rw [eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  have oddJ : Odd (J a b) := (by decide : Odd 165).mul (((by decide : Odd 5).pow).mul ((by decide : Odd 11).pow))
  have odd : Odd n := oddJ.mul (((xp.odd_of_ne_two (by omega)).pow).mul (((gp.odd_of_ne_two (by omega)).pow).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul
    (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow)))))
  have jb0 := jb a b
  have member (v : ℕ) (dv : v ∣ J a b) (lt : v < J a b) : v ∈ n.properDivisors := by
    have pos : 0 < (17^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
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
  have az : 0 < a := by
    by_contra! h
    have a0 : a = 0 := by omega
    have d3 : 3 ∣ sigma 1 n := by
      rw [eq];exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (by rw [a0];decide) _) _) _
    have n3 : 3 ∣ n := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide : 3 ∣ 165) _) _
    have e3 : 3 ∣ E := Nat.dvd_sub d3 (dvd_mul_of_dvd_right n3 _)
    simp at em;omega
  apply scan_excludes xp (Nat.succ_pos z) gp gl hc kp kl hf mp ml he pp pl ht size rfl (miss az) ok em
  rw [← eq, mul_assoc 2]
  change sigma 1 n = 2*n+E
  unfold E;omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddSeventeenCutoff

open OddSeventeenCutoff

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have variablePower (w : ℕ × ℕ) (p l : ℕ) (hw : p = w.1) (he : l ≤ w.2) : ∃ a, w = (p,a+l) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
    exact ⟨a,Prod.ext hw.symm (ha.trans (add_comm _ _))⟩
  intro closes prior xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(g,c),(k,f),(m,e),(p,t)] =>
    obtain ⟨gl,gt,gp,go,hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs with | cons hx hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := variablePower _ 5 1 h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := variablePower _ 11 1 h7.2.1 h7.2.2.1
    obtain ⟨z,rfl⟩ := variablePower _ 17 1 hx.2.1 hx.2.2.1
    intro n size weird defic
    have miss : 0 < a → g < 39 := by
      intro aa
      by_contra! gg
      refine prior [(3,1),(5,a+1),(11,b+1),(17,z+1)] [(g,c),(k,f),(m,e),(p,t)] ?_ pair size weird defic
      refine ⟨.cons h3 (.cons ?_ (.cons h7 (.cons hx .nil))), ?_, rfl⟩
      · exact ⟨h5.1,rfl,by change 2 ≤ a+1; omega,by simp⟩
      · exact ⟨gg,gt,gp,go,hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,trivial⟩
    simp only [n,List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one] at size weird defic
    have pack : 3^1*(5^(a+1)*(11^(b+1)*(17^(z+1)*(g^c*(k^f*(m^e*p^t)))))) =
        J a b * (17^(z+1)*(g^c*(k^f*(m^e*p^t)))) := by
      rw [fbase];simp only [mul_assoc]
    rw [pack] at size weird defic
    exact certify gp gl hc kp kl hf mp ml he pp pl ht size weird defic miss checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ => simp at hl

