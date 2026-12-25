import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1

-- Credit: @para1lel
/-
# Five primes from 295 after 3²·5ᵃ·11ᵇ, a ≥ 3 and b ≥ 2

This directly proves the slot for which @AndrewRegnier proposed a
further split in https://github.com/lefttosolve2/open-math-agents/pull/290980.

Proper divisors of 136125 have subset sums throughout [23,133576].
Lift this interval by residues modulo 5 and 11 and then through the
five fresh prime powers, using size bounds for the successive lifts.
The geometric upper bound on σ shows this covers every excess ≥ 23.

Two disjoint pairs of the new primes each have a member to exponent
one. This gives 4 ∣ σ(n), so the excess is 2 modulo 4. Direct sums
cover 6, 10, 14 and 18. To exclude 2 and 22, extend the known prefix
J by up to three more primes. At each stage apply σ(J) ∣ 2Jz+E and
Jz < 10²¹ to the unknown tail z. Abundancy bounds the next prime.

The interval and sigma lemmas below are adapted from OMA.Erdos470S15T2:
https://github.com/lefttosolve2/open-math-agents/blob/f011eb41c82c7c2ed1fba6e7105375ad6babd1ee/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean
-/



namespace OddFiveAfter295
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
private abbrev J (a b : ℕ) := 136125*(5^a*11^b)
private abbrev S (a b : ℕ) := 13*powerSum 5 (a+3)*powerSum 11 (b+2)
private abbrev T (a b : ℕ) := 133576*(5^a*11^b)

private lemma covered_base (a b : ℕ) : Covered (J a b).properDivisors 23 (T a b) := by
  have base : Covered (136125:ℕ).properDivisors 23 133576 :=
    checkDivSet_sound (specs := [(3,2),(5,3),(11,2)]) (prefLen := 9) (targetSum := 133599) (by decide +kernel)
  have res : Residues 136125 11 90 := checkResidues_sound (ds:=[1,3,5,15,25]) (by decide +kernel)
  have res5 : Residues 136125 5 32 := checkResidues_sound (ds:=[1,3,9]) (by decide +kernel)
  have c := cover_mul_pow (by decide) (by decide) res5 base (by decide) a
  have pos : 0 < 136125*5^a := by positivity
  have step : 11*23+90 ≤ 133576*5^a+1 := by
    have h : 0 < 5^a := by positivity
    omega
  unfold J T
  rw [← mul_assoc,← mul_assoc]
  exact cover_mul_pow pos (by decide) (residues_mono (dvd_mul_right _ _) pos res) c step b

private lemma jb (a b : ℕ) : 136125 ≤ J a b := Nat.le_mul_of_pos_right _ (by positivity)

private lemma pb (a b : ℕ) : 0 < J a b := lt_of_lt_of_le (by decide) (jb a b)

private lemma fbase (a b : ℕ) : J a b = 3^2*5^(a+3)*11^(b+2) := by unfold J;rw [pow_add,pow_add];ring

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
  (List.range' 295 (limit-295)).filter fun x => Nat.gcd x (Nat.factorial 50) == 1

private def scan (J S low d limit : ℕ) (good : ℕ → ℕ → ℕ → Bool) : Bool :=
  (candidates limit).all fun p =>
    decide (p < low) || decide (10^21 ≤ J*p*p^d) ||
      (decide (10^21 ≤ J*p^3*p^d) && (List.range' 1 2).all fun e =>
        let n := J*p^e
        decide (10^21 ≤ n*p^d) || good n (S*powerSum p e) (p+2))

private def cap (d j a : ℕ) : ℕ := 2 + 2*d*j/(2*j-a)

private def branchTest (a b E : ℕ) : Bool :=
  quick (J a b) (S a b) E ||
    (decide (S a b * 655^5 ≤ 2*(J a b)*654^5) &&
    scan (J a b) (S a b) 295 4 655 fun n s lo =>
      quick n s E || (decide (s * 900^4 ≤ 2*n*899^4) &&
      scan n s lo 3 900 fun w t v =>
        quick w t E || (decide (t * cap 3 w t ^ 3 ≤ 2*w*(cap 3 w t - 1)^3) &&
          scan w t v 2 (cap 3 w t) fun z u _ => quick z u E)))

private abbrev Verified : Prop := ∀ a ∈ List.range 6, ∀ b ∈ List.range 4,
  ∀ E ∈ [2,22], branchTest a b E = true

private lemma scan_ok {J S low d limit p e : ℕ} {good : ℕ → ℕ → ℕ → Bool}
    (test : scan J S low d limit good = true) (hp : p.Prime) (bound : 295 ≤ p) (lo : low ≤ p) (ub : p < limit)
    (he : 0 < e) (sz : J*p^e*p^d < 10^21) :
    good (J*p^e) (S*sigma 1 (p^e)) (p+2) = true := by
  unfold scan at test
  have pu := Nat.le_self_pow he.ne' p
  have cop : p.Coprime (Nat.factorial 50) := by
    rw [hp.coprime_iff_not_dvd,hp.dvd_factorial]
    omega
  have mem : p ∈ candidates limit := by
    rw [candidates,List.mem_filter,List.mem_range',beq_iff_eq]
    exact ⟨⟨p-295, by omega, by omega⟩,cop⟩
  have t := List.all_eq_true.mp test p mem
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at t
  rcases t with (h|h)|⟨big,hs⟩
  · omega
  · exact absurd (h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J pu))) (not_le_of_gt sz)
  have es : e < 3 := by
    by_contra! h
    exact (not_le_of_gt sz) (big.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left J
      (Nat.pow_le_pow_right hp.pos h))))
  have em : e ∈ List.range' 1 2 := by
    rw [List.mem_range'];exact ⟨e-1,by omega,by omega⟩
  have step := List.all_eq_true.mp hs e em
  simp only [Bool.or_eq_true,decide_eq_true_eq] at step
  rw [powerSum_eq_sigma hp]
  exact step.resolve_left (not_le_of_gt sz)


private lemma too_small5 {J S E v x i g k m p c f e t : ℕ} (vl : 1 < v)
    (xp : x.Prime) (xl : v ≤ x) (gp : g.Prime) (gl : v ≤ g) (kp : k.Prime) (kl : v ≤ k) (mp : m.Prime) (ml : v ≤ m) (pp : p.Prime) (pl : v ≤ p)
    (test : S * v^5 ≤ 2 * J * (v - 1)^5) (ep : 0 < E)
    (eq : S * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) = 2*J * (x^i*(g^c*(k^f*(m^e*p^t)))) + E) : False := by
  have hb := bound_mul (sigma_bound x i v xp vl.le xl) (bound_mul (sigma_bound g c v gp vl.le gl)
      (bound_mul (sigma_bound k f v kp vl.le kl)
      (bound_mul (sigma_bound m e v mp vl.le ml)
      (sigma_bound p t v pp vl.le pl))))
  have hb' : (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) * (v-1)^5 ≤ (x^i*(g^c*(k^f*(m^e*p^t)))) * v^5 := by
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using hb
  have hh := bound_mul test hb'
  rw [eq, mul_comm ((v-1)^5)] at hh
  have pos : 0 < v^5 * (v-1)^5 := by
    have : 0 < v-1 := by omega
    positivity
  exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right (Nat.lt_add_of_pos_right ep) pos)) hh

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

private lemma cap_gt (d n a : ℕ) : 1 < cap d n a := lt_of_lt_of_le (by decide : 1 < 2) (Nat.le_add_right 2 _)

private lemma sigma_total {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 295 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    sigma 1 (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) = S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := by
  let l : List (ℕ × ℕ) := [(3,2),(5,a+3),(11,b+2),(x,i),(g,c),(k,f),(m,e),(p,t)]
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
  have d : S a b = powerSum 3 2 * powerSum 5 (a+3) * powerSum 11 (b+2) := rfl
  rw [fbase,d]
  simpa only [mul_assoc] using eq

private lemma excess_upper {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 295 ≤ x)
    (gp : g.Prime) (gl : x+2 ≤ g)
    (kp : k.Prime) (kl : g+2 ≤ k)
    (mp : m.Prime) (ml : k+2 ≤ m)
    (pp : p.Prime) (pl : m+2 ≤ p) :
    S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) - 2*(J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) ≤ T a b * (x^i*(g^c*(k^f*(m^e*p^t)))) := by
  have br := bound_mul (bound_mul (sigma_bound 5 (a+3) 5 (by decide) (by decide) (by decide))
      (sigma_bound 11 (b+2) 11 (by decide) (by decide) (by decide)))
    (bound_mul (sigma_bound x i 50 xp (by decide) (by omega)) (bound_mul (sigma_bound g c 50 gp (by decide) (by omega)) (bound_mul (sigma_bound k f 50 kp (by decide) (by omega)) (bound_mul (sigma_bound m e 50 mp (by decide) (by omega)) (sigma_bound p t 50 pp (by decide) (by omega))))))
  unfold J S T
  rw [powerSum_eq_sigma (by decide : Nat.Prime 11),powerSum_eq_sigma (by decide : Nat.Prime 5)] at br
  rw [pow_add, pow_add] at br
  rw [mul_comm (11^b) (11^2),mul_comm (5^a) (5^3)] at br
  norm_num at br
  rw [mul_comm _ 11299009960,mul_comm _ 17187500000] at br
  norm_num [mul_assoc] at br ⊢
  rw [mul_left_comm (5^a) 121] at br
  omega

private lemma not_in_base (a b q : ℕ) (qp : q.Prime) (lq : 295 ≤ q) : q.Coprime (J a b) := by
  rw [fbase]
  have ok (p : ℕ) (a : 0 < p) (b : p < q) : q.Coprime p :=
    qp.coprime_iff_not_dvd.mpr (fun h => not_le_of_gt b (Nat.le_of_dvd a h))
  exact (((ok 3 (by decide) (by omega)).pow_right 2).mul_right
    ((ok 5 (by decide) (by omega)).pow_right (a+3))).mul_right ((ok 11 (by decide) (by omega)).pow_right (b+2))

set_option maxHeartbeats 1100000 in
private lemma coverage {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 295 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) :
    Covered (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))).properDivisors 23 (T a b * (x^i*(g^c*(k^f*(m^e*p^t))))) := by
  have L0 : 295 ≤ x^i := (show 295 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 295 ≤ g^c := (show 295 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 295 ≤ k^f := (show 295 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 295 ≤ m^e := (show 295 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 295 ≤ p^t := (show 295 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have ub0 : x < 2000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul ((show 2000 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)) (Nat.mul_le_mul ((show 2000 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 2000 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 2000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 2000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have ub1 : g < 3000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul L0 (Nat.mul_le_mul ((show 3000 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show 3000 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 3000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 3000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have ub2 : k < 10000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul ((show 10000 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show 10000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 10000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have ub3 : m < 100000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul ((show 100000 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show 100000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have ub4 : p < 1000000 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 ((show 1000000 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p))))))).trans_lt size
    exact absurd no (by decide)
  have P0 := pb a b
  have C0 := covered_base a b
  have V0 : 0 < 5^a*11^b := by positivity
  have D0 := (not_in_base a b x xp (by omega))
  have C1 := cover_mul_fresh_pow P0 xp.pos (by decide : 1 ≤ 23)
    (xp.coprime_iff_not_dvd.mp D0) C0 (by unfold T;omega) i
  have P1 := Nat.mul_pos P0 (pow_pos xp.pos i)
  have V1 := Nat.mul_le_mul V0 L0
  have D1 := ((not_in_base a b g gp (by omega)).mul_right
    (((Nat.coprime_primes gp xp).mpr (by omega)).pow_right i))
  have C2 := cover_mul_fresh_pow P1 gp.pos (by decide : 1 ≤ 23)
    (gp.coprime_iff_not_dvd.mp D1) C1 (by unfold T; simp only [mul_assoc] at V1 ⊢;omega) c
  have P2 := Nat.mul_pos P1 (pow_pos gp.pos c)
  have V2 := Nat.mul_le_mul V1 L1
  have D2 := (((not_in_base a b k kp (by omega)).mul_right
    (((Nat.coprime_primes kp xp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes kp gp).mpr (by omega)).pow_right c))
  have C3 := cover_mul_fresh_pow P2 kp.pos (by decide : 1 ≤ 23)
    (kp.coprime_iff_not_dvd.mp D2) C2 (by unfold T; simp only [mul_assoc] at V2 ⊢;omega) f
  have P3 := Nat.mul_pos P2 (pow_pos kp.pos f)
  have V3 := Nat.mul_le_mul V2 L2
  have D3 := ((((not_in_base a b m mp (by omega)).mul_right
    (((Nat.coprime_primes mp xp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes mp gp).mpr (by omega)).pow_right c)).mul_right
    (((Nat.coprime_primes mp kp).mpr (by omega)).pow_right f))
  have C4 := cover_mul_fresh_pow P3 mp.pos (by decide : 1 ≤ 23)
    (mp.coprime_iff_not_dvd.mp D3) C3 (by unfold T; simp only [mul_assoc] at V3 ⊢;omega) e
  have P4 := Nat.mul_pos P3 (pow_pos mp.pos e)
  have V4 := Nat.mul_le_mul V3 L3
  have D4 := (((((not_in_base a b p pp (by omega)).mul_right
    (((Nat.coprime_primes pp xp).mpr (by omega)).pow_right i)).mul_right
    (((Nat.coprime_primes pp gp).mpr (by omega)).pow_right c)).mul_right
    (((Nat.coprime_primes pp kp).mpr (by omega)).pow_right f)).mul_right
    (((Nat.coprime_primes pp mp).mpr (by omega)).pow_right e))
  have C5 := cover_mul_fresh_pow P4 pp.pos (by decide : 1 ≤ 23)
    (pp.coprime_iff_not_dvd.mp D4) C4 (by unfold T; simp only [mul_assoc] at V4 ⊢;omega) t
  simpa only [mul_assoc] using C5

private lemma sigma_even (p t : ℕ) (pp : Nat.Prime p) (pl : 295 ≤ p) (et : t = 1) :
    2 ∣ sigma 1 (p^t) := by
  subst t
  rw [powerSum_eq_sigma pp]
  obtain ⟨k,hk⟩ := pp.odd_of_ne_two (by omega)
  simp [powerSum]
  omega

private lemma sigma_four {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 295 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) : 4 ∣ sigma 1 (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))) := by
  have L0 : 295 ≤ x^i := (show 295 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 295 ≤ g^c := (show 295 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 295 ≤ k^f := (show 295 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 295 ≤ m^e := (show 295 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 295 ≤ p^t := (show 295 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have pair0 : i = 1 ∨ c = 1 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : 295 ≤ x) 2).trans (Nat.pow_le_pow_right xp.pos (by omega : 2 ≤ i))) (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : 295 ≤ g) 2).trans (Nat.pow_le_pow_right gp.pos (by omega : 2 ≤ c))) (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt size
    exact absurd no (by decide)
  have pair2 : f = 1 ∨ e = 1 := by
    by_contra! h
    have no := (Nat.mul_le_mul (jb a b) (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : 295 ≤ k) 2).trans (Nat.pow_le_pow_right kp.pos (by omega : 2 ≤ f))) (Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega : 295 ≤ m) 2).trans (Nat.pow_le_pow_right mp.pos (by omega : 2 ≤ e))) L4))))).trans_lt size
    exact absurd no (by decide)
  have dx : 2 ∣ sigma 1 (x^i)*sigma 1 (g^c) := by
    rcases pair0 with h|h
    · exact dvd_mul_of_dvd_left (sigma_even _ _ xp xl h) _
    · exact dvd_mul_of_dvd_right (sigma_even _ _ gp (by omega) h) _
  have dk : 2 ∣ sigma 1 (k^f)*sigma 1 (m^e) := by
    rcases pair2 with h|h
    · exact dvd_mul_of_dvd_left (sigma_even _ _ kp (by omega) h) _
    · exact dvd_mul_of_dvd_right (sigma_even _ _ mp (by omega) h) _
  rw [sigma_total xp xl gp gl kp kl mp ml pp pl]
  apply dvd_mul_of_dvd_right
  simpa only [mul_assoc] using (dvd_mul_of_dvd_left (Nat.mul_dvd_mul dx dk) (sigma 1 (p^t)))

set_option maxHeartbeats 2000000 in
private lemma scan_excludes {a b x g k m p i c f e t E : ℕ}
    (xp : x.Prime) (xl : 295 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (sz0 : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21) (ok : Verified) (em : E ∈ [2,22]) (ep : 0 < E)
    (eq0 : S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) = 2 * J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) + E) : False := by
  have jp0 := pb a b
  have L0 : 295 ≤ x^i := (show 295 ≤ x by omega).trans (Nat.le_self_pow hi.ne' x)
  have L1 : 295 ≤ g^c := (show 295 ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)
  have L2 : 295 ≤ k^f := (show 295 ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)
  have L3 : 295 ≤ m^e := (show 295 ≤ m by omega).trans (Nat.le_self_pow he.ne' m)
  have L4 : 295 ≤ p^t := (show 295 ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)
  have small := (Nat.mul_le_mul_left _ (Nat.mul_le_mul L0 (Nat.mul_le_mul L1 (Nat.mul_le_mul L2 (Nat.mul_le_mul L3 L4))))).trans_lt sz0
  have va : a < 6 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 5) h).trans
      (Nat.le_mul_of_pos_right _ (show 0 < 11^b by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have vb : b < 4 := by
    by_contra! h
    have lo := (Nat.pow_le_pow_right (by decide : 0 < 11) h).trans
      (Nat.le_mul_of_pos_left _ (show 0 < 5^a by positivity))
    exact absurd ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ lo)).trans_lt small) (by decide)
  have test0 := ok a (List.mem_range.mpr va) b (List.mem_range.mpr vb) E em
  unfold branchTest at test0
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test0
  rcases test0 with q|⟨geo0,test0⟩
  · exact quick_ok q jp0 sz0 eq0
  have xu : x < 655 := by
    by_contra! h
    exact too_small5 (v:=655) (by decide) xp h gp (by omega) kp (by omega) mp (by omega) pp (by omega) geo0 ep eq0
  have sz1 : J a b*x^i * (g^c*(k^f*(m^e*p^t))) < 10^21 := by simpa only [mul_assoc] using sz0
  have n1 : J a b*x^i * x^4 < 10^21 := by
    have low := (Nat.mul_le_mul ((show x ≤ g by omega).trans (Nat.le_self_pow hc.ne' g)) (Nat.mul_le_mul ((show x ≤ k by omega).trans (Nat.le_self_pow hf.ne' k)) (Nat.mul_le_mul ((show x ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show x ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))))
    have h : x^4 ≤ (g^c*(k^f*(m^e*p^t))) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz1
  have eq1 : S a b*sigma 1 (x^i) * (sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t)))) = 2*(J a b*x^i) * (g^c*(k^f*(m^e*p^t))) + E := by
    simpa only [mul_assoc] using eq0
  have jp1 := Nat.mul_pos jp0 (pow_pos xp.pos i)
  have test1 := scan_ok test0 xp (by omega) xl xu hi n1
  simp only [Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at test1
  rcases test1 with q|⟨geo1,test1⟩
  · exact quick_ok q jp1 sz1 eq1
  have gu : g < 900 := by
    by_contra! h
    exact too_small4 (v:=900) (by decide) gp h kp (by omega) mp (by omega) pp (by omega) geo1 ep eq1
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
  · exact quick_ok q jp2 sz2 eq2
  have ku : k < cap 3 (J a b*x^i*g^c) (S a b*sigma 1 (x^i)*sigma 1 (g^c)) := by
    by_contra! h
    exact too_small3 (v:=cap 3 (J a b*x^i*g^c) (S a b*sigma 1 (x^i)*sigma 1 (g^c))) (cap_gt _ _ _) kp h mp (by omega) pp (by omega) geo2 ep eq2
  have sz3 : J a b*x^i*g^c*k^f * (m^e*p^t) < 10^21 := by simpa only [mul_assoc] using sz0
  have n3 : J a b*x^i*g^c*k^f * k^2 < 10^21 := by
    have low := (Nat.mul_le_mul ((show k ≤ m by omega).trans (Nat.le_self_pow he.ne' m)) ((show k ≤ p by omega).trans (Nat.le_self_pow ht.ne' p)))
    have h : k^2 ≤ (m^e*p^t) := by simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using low
    exact (Nat.mul_le_mul_left _ h).trans_lt sz3
  have eq3 : S a b*sigma 1 (x^i)*sigma 1 (g^c)*sigma 1 (k^f) * (sigma 1 (m^e)*sigma 1 (p^t)) = 2*(J a b*x^i*g^c*k^f) * (m^e*p^t) + E := by
    simpa only [mul_assoc] using eq0
  have jp3 := Nat.mul_pos jp2 (pow_pos kp.pos f)
  have test3 := scan_ok test2 kp (by omega) kl ku hf n3
  exact quick_ok test3 jp3 sz3 eq3

set_option maxHeartbeats 900000 in
private lemma certify {a b x g k m p i c f e t : ℕ}
    (xp : x.Prime) (xl : 295 ≤ x) (hi : 0 < i)
    (gp : g.Prime) (gl : x+2 ≤ g) (hc : 0 < c)
    (kp : k.Prime) (kl : g+2 ≤ k) (hf : 0 < f)
    (mp : m.Prime) (ml : k+2 ≤ m) (he : 0 < e)
    (pp : p.Prime) (pl : m+2 ≤ p) (ht : 0 < t)
    (size : J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) < 10^21)
    (hw : (J a b * (x^i*(g^c*(k^f*(m^e*p^t))))).Weird)
    (ok : Verified) : False := by
  let n := J a b * (x^i*(g^c*(k^f*(m^e*p^t))))
  have ha : n.Abundant := hw.1
  have ab : 2*n < sigma 1 n := by
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    rw [sigma_one_apply]
    unfold Nat.Abundant at ha
    omega
  have eq : sigma 1 n = S a b * (sigma 1 (x^i)*(sigma 1 (g^c)*(sigma 1 (k^f)*(sigma 1 (m^e)*sigma 1 (p^t))))) := sigma_total xp xl gp gl kp kl mp ml pp pl
  have cv := coverage xp xl hi gp gl hc kp kl hf mp ml he pp pl ht size
  apply hw.2
  apply pp_of_sum ha
  let E := sigma 1 n - 2*n
  have bound : E ≤ T a b * (x^i*(g^c*(k^f*(m^e*p^t)))) := by
    unfold E
    rw [eq]
    exact excess_upper xp xl gp gl kp kl mp ml pp pl
  by_cases L : 23 ≤ E
  · exact cv E L bound
  have d4 : 4 ∣ sigma 1 n := sigma_four xp xl hi gp gl hc kp kl hf mp ml he pp pl ht size
  have oddJ : Odd (J a b) := (by decide : Odd 136125).mul (((by decide : Odd 5).pow).mul ((by decide : Odd 11).pow))
  have odd : Odd n := oddJ.mul (((xp.odd_of_ne_two (by omega)).pow).mul (((gp.odd_of_ne_two (by omega)).pow).mul
    (((kp.odd_of_ne_two (by omega)).pow).mul
    (((mp.odd_of_ne_two (by omega)).pow).mul ((pp.odd_of_ne_two (by omega)).pow)))))
  have jb0 := jb a b
  have member (v : ℕ) (dv : v ∣ J a b) (lt : v < J a b) : v ∈ n.properDivisors := by
    have pos : 0 < (x^i*(g^c*(k^f*(m^e*p^t)))) := by
      have := xp.pos;have := gp.pos; have := kp.pos; have := mp.pos; have := pp.pos; positivity
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left dv _,lt.trans_le (Nat.le_mul_of_pos_right _ pos)⟩
  by_cases h6 : E = 6
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,5},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 5 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h6]; decide
  by_cases h10 : E = 10
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{1,9},Finset.insert_subset (member 1 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 9 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h10]; decide
  by_cases h14 : E = 14
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,11},Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 11 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h14]; decide
  by_cases h18 : E = 18
  · change ∃ u ⊆ n.properDivisors, ∑ d ∈ u, d = E
    refine ⟨{3,15},Finset.insert_subset (member 3 (dvd_mul_of_dvd_left (by decide) _) (by omega))
      (Finset.singleton_subset_iff.mpr (member 15 (dvd_mul_of_dvd_left (by decide) _) (by omega))),?_⟩
    rw [h18]; decide
  have em : E ∈ [2,22] := by
    obtain ⟨w,hw⟩ := odd
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    unfold E
    omega
  exfalso
  apply scan_excludes xp xl hi gp gl hc kp kl hf mp ml he pp pl ht size ok em (by unfold E;omega)
  rw [← eq, mul_assoc 2]
  change sigma 1 n = 2*n+E
  unfold E;omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private lemma checked : Verified := by decide +kernel

end OddFiveAfter295

open OddFiveAfter295

set_option maxHeartbeats 2100000 in
theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  unfold OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2
  have fixed (w : ℕ × ℕ) {p e : ℕ} (hw : p = w.1) (he : (true : Bool) = true → e = w.2) : w = (p,e) :=
    Prod.ext hw.symm (he rfl).symm
  have variablePower (w : ℕ × ℕ) (p l : ℕ) (hw : p = w.1) (he : l ≤ w.2) : ∃ a, w = (p,a+l) := by
    obtain ⟨a,ha⟩ := Nat.exists_eq_add_of_le he
    exact ⟨a,Prod.ext hw.symm (ha.trans (add_comm _ _))⟩
  intro closes xs ys hs pair
  rcases hs with ⟨hs,ht,hl⟩
  match ys with
  | [(x,i),(g,c),(k,f),(m,e),(p,t)] =>
    obtain ⟨xl,_,xp,_,hi,gl,_,gp,_,hc,kl,kg,kp,ko,hf,ml,mg,mp,mo,he,pl,pg,pp,po,ht,_⟩ := ht
    cases hs with | cons h3 hs =>
    cases hs with | cons h5 hs =>
    cases hs with | cons h7 hs =>
    cases hs
    cases fixed _ h3.2.1 h3.2.2.2
    obtain ⟨a,rfl⟩ := variablePower _ 5 3 h5.2.1 h5.2.2.1
    obtain ⟨b,rfl⟩ := variablePower _ 11 2 h7.2.1 h7.2.2.1
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    have pack : 3^2*(5^(a+3)*(11^(b+2)*(x^i*(g^c*(k^f*(m^e*p^t)))))) = J a b * (x^i*(g^c*(k^f*(m^e*p^t)))) := by
      rw [fbase];simp only [mul_assoc]
    rw [pack]
    intro size weird _
    exact certify xp xl hi gp gl hc kp kl hf mp ml he pp pl ht size weird checked
  | [] => cases hl
  | [_] => cases hl
  | [_,_] => cases hl
  | [_,_,_] => cases hl
  | [_,_,_,_] => cases hl
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hl

