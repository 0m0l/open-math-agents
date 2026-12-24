import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1
import Mathlib

namespace OMA.Erdos470Wave2T5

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

private lemma cover_mul_fresh_pow {m p T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors 12 T)
    (hstep : p * (12 + 1) + 12 ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors 12 (T * p ^ e) := by
  have hT : 12 + p - 1 ≤ T := by omega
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

private lemma not_dvd_prime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ e := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma not_dvd_mul_iff {p a b : ℕ} (hp : p.Prime) :
    ¬ p ∣ a * b ↔ ¬ p ∣ a ∧ ¬ p ∣ b := by
  rw [hp.dvd_mul, not_or]

private lemma baseCover : Covered (5265 : ℕ).properDivisors 12 4887 := by
  have h : checkDivSet [(3, 4), (5, 1), (13, 1)] 5265 7 12 4899 = true := by decide
  exact checkDivSet_sound h

private lemma baseResidues13 : Residues 5265 13 24 :=
  checkResidues_sound (ds := [1, 3, 5, 9, 15]) (by decide)

private lemma sigma_3_4 : sigma 1 (3 ^ 4) = 121 := by
  rw [sigma_one_apply_prime_pow (by decide)]; decide

private lemma sigma_5_1 : sigma 1 (5 ^ 1) = 6 := by
  rw [sigma_one_apply_prime_pow (by decide)]; decide

private lemma pow_le_of_step {m q k M B : ℕ} (hprod : m * q ^ k < 10 ^ 21)
    (hm : M ≤ m) (hbig : 10 ^ 21 ≤ M * (B + 1) ^ k) : q ≤ B := by
  by_contra h
  have hge : B + 1 ≤ q := by omega
  have h1 : M * (B + 1) ^ k ≤ m * q ^ k := Nat.mul_le_mul hm (Nat.pow_le_pow_left hge k)
  omega

private lemma tail_cover_T5
    {n e13 q1 f1 q2 f2 q3 f3 q4 f4 q5 f5 q6 f6 q7 f7 : ℕ}
    (hq1_lo : 63 ≤ q1) (hq1p : q1.Prime) (hf1 : 0 < f1)
    (hq2_lo : q1 + 2 ≤ q2) (hq2p : q2.Prime) (hf2 : 0 < f2)
    (hq3_lo : q2 + 2 ≤ q3) (hq3p : q3.Prime) (hf3 : 0 < f3)
    (hq4_lo : q3 + 2 ≤ q4) (hq4p : q4.Prime) (hf4 : 0 < f4)
    (hq5_lo : q4 + 2 ≤ q5) (hq5p : q5.Prime) (hf5 : 0 < f5)
    (hq6_lo : q5 + 2 ≤ q6) (hq6p : q6.Prime) (hf6 : 0 < f6)
    (hq7_lo : q6 + 2 ≤ q7) (hq7p : q7.Prime) (hf7 : 0 < f7)
    (hn_B0K7 : n = 5265 * (13 ^ (e13 - 1) * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7))
    (hlt : n < 10 ^ 21) :
    Covered n.properDivisors 12
      (4887 * (13 ^ (e13 - 1) * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7)) := by
  let K0 : ℕ := 13 ^ (e13 - 1)
  let m0 : ℕ := 5265 * K0
  let m1 : ℕ := m0 * q1 ^ f1
  let m2 : ℕ := m1 * q2 ^ f2
  let m3 : ℕ := m2 * q3 ^ f3
  let m4 : ℕ := m3 * q4 ^ f4
  let m5 : ℕ := m4 * q5 ^ f5
  let m6 : ℕ := m5 * q6 ^ f6
  let m7 : ℕ := m6 * q7 ^ f7
  have hm7_eq : n = m7 := by rw [hn_B0K7]; dsimp [m7, m6, m5, m4, m3, m2, m1, m0, K0]; ring
  have hK0_pos : 0 < K0 := Nat.pow_pos (by decide)
  have hm0_pos : 0 < m0 := Nat.mul_pos (by decide) hK0_pos
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (Nat.pow_pos hq1p.pos)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hq4p.pos)
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (Nat.pow_pos hq5p.pos)
  have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos (Nat.pow_pos hq6p.pos)
  have hnd_B0 : ∀ {q : ℕ}, q.Prime → 63 ≤ q → ¬ q ∣ 5265 := by
    intro q hqp hq63
    rw [show (5265 : ℕ) = 3 ^ 4 * 5 ^ 1 * 13 ^ 1 by decide,
      not_dvd_mul_iff hqp, not_dvd_mul_iff hqp]
    exact ⟨⟨not_dvd_prime_pow_of_ne hqp (by decide) (by omega),
      not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
      not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩
  have hnd_m0 : ∀ {q : ℕ}, q.Prime → 63 ≤ q → ¬ q ∣ m0 := by
    intro q hqp hq63
    dsimp [m0, K0]
    rw [not_dvd_mul_iff hqp]
    exact ⟨hnd_B0 hqp hq63, not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩
  have hq1_le_pow : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
  have hq2_le_pow : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
  have hq3_le_pow : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
  have hq4_le_pow : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
  have hq5_le_pow : q5 ≤ q5 ^ f5 := Nat.le_self_pow (by omega) q5
  have hq6_le_pow : q6 ≤ q6 ^ f6 := Nat.le_self_pow (by omega) q6
  have hq7_le_pow : q7 ≤ q7 ^ f7 := Nat.le_self_pow (by omega) q7
  have hm0_ge : 5265 ≤ m0 := Nat.le_mul_of_pos_right 5265 hK0_pos
  have hm1_ge : 5265 * 63 ≤ m1 := Nat.mul_le_mul hm0_ge ((by omega : 63 ≤ q1).trans hq1_le_pow)
  have hm2_ge : 5265 * 63 * 65 ≤ m2 := Nat.mul_le_mul hm1_ge ((by omega : 65 ≤ q2).trans hq2_le_pow)
  have hm3_ge : 5265 * 63 * 65 * 67 ≤ m3 := Nat.mul_le_mul hm2_ge ((by omega : 67 ≤ q3).trans hq3_le_pow)
  have hm4_ge : 5265 * 63 * 65 * 67 * 69 ≤ m4 := Nat.mul_le_mul hm3_ge ((by omega : 69 ≤ q4).trans hq4_le_pow)
  have hm5_ge : 5265 * 63 * 65 * 67 * 69 * 71 ≤ m5 := Nat.mul_le_mul hm4_ge ((by omega : 71 ≤ q5).trans hq5_le_pow)
  have hm6_ge : 5265 * 63 * 65 * 67 * 69 * 71 * 73 ≤ m6 := Nat.mul_le_mul hm5_ge ((by omega : 73 ≤ q6).trans hq6_le_pow)
  have hq1_le : q1 ≤ 294 := pow_le_of_step (by
    have h1 : q1 ^ 7 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1_le_pow
        ((by omega : q1 ≤ q2).trans hq2_le_pow)) ((by omega : q1 ≤ q3).trans hq3_le_pow))
        ((by omega : q1 ≤ q4).trans hq4_le_pow)) ((by omega : q1 ≤ q5).trans hq5_le_pow))
        ((by omega : q1 ≤ q6).trans hq6_le_pow)) ((by omega : q1 ≤ q7).trans hq7_le_pow)
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact (by simpa only [m7, m6, m5, m4, m3, m2, m1, mul_assoc] using Nat.mul_le_mul_left m0 h1 : m0 * q1 ^ 7 ≤ m7).trans_lt (hm7_eq ▸ hlt)) hm0_ge (by decide)
  have hq2_le : q2 ≤ 380 := pow_le_of_step (by
    have h1 : q2 ^ 6 ≤ q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq2_le_pow
        ((by omega : q2 ≤ q3).trans hq3_le_pow)) ((by omega : q2 ≤ q4).trans hq4_le_pow))
        ((by omega : q2 ≤ q5).trans hq5_le_pow)) ((by omega : q2 ≤ q6).trans hq6_le_pow))
        ((by omega : q2 ≤ q7).trans hq7_le_pow)
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact (by simpa only [m7, m6, m5, m4, m3, m2, mul_assoc] using Nat.mul_le_mul_left m1 h1 : m1 * q2 ^ 6 ≤ m7).trans_lt (hm7_eq ▸ hlt)) hm1_ge (by decide)
  have hq3_le : q3 ≤ 541 := pow_le_of_step (by
    have h1 : q3 ^ 5 ≤ q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq3_le_pow
        ((by omega : q3 ≤ q4).trans hq4_le_pow)) ((by omega : q3 ≤ q5).trans hq5_le_pow))
        ((by omega : q3 ≤ q6).trans hq6_le_pow)) ((by omega : q3 ≤ q7).trans hq7_le_pow)
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact (by simpa only [m7, m6, m5, m4, m3, mul_assoc] using Nat.mul_le_mul_left m2 h1 : m2 * q3 ^ 5 ≤ m7).trans_lt (hm7_eq ▸ hlt)) hm2_ge (by decide)
  have hq4_le : q4 ≤ 912 := pow_le_of_step (by
    have h1 : q4 ^ 4 ≤ q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq4_le_pow
        ((by omega : q4 ≤ q5).trans hq5_le_pow)) ((by omega : q4 ≤ q6).trans hq6_le_pow))
        ((by omega : q4 ≤ q7).trans hq7_le_pow)
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact (by simpa only [m7, m6, m5, m4, mul_assoc] using Nat.mul_le_mul_left m3 h1 : m3 * q4 ^ 4 ≤ m7).trans_lt (hm7_eq ▸ hlt)) hm3_ge (by decide)
  have hq5_le : q5 ≤ 2156 := pow_le_of_step (by
    have h1 : q5 ^ 3 ≤ q5 ^ f5 * q6 ^ f6 * q7 ^ f7 := by
      have := Nat.mul_le_mul (Nat.mul_le_mul hq5_le_pow
        ((by omega : q5 ≤ q6).trans hq6_le_pow)) ((by omega : q5 ≤ q7).trans hq7_le_pow)
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact (by simpa only [m7, m6, m5, mul_assoc] using Nat.mul_le_mul_left m4 h1 : m4 * q5 ^ 3 ≤ m7).trans_lt (hm7_eq ▸ hlt)) hm4_ge (by decide)
  have hq6_le : q6 ≤ 11887 := pow_le_of_step (by
    have h1 : q6 ^ 2 ≤ q6 ^ f6 * q7 ^ f7 := by
      have := Nat.mul_le_mul hq6_le_pow ((by omega : q6 ≤ q7).trans hq7_le_pow)
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc] using this
    exact (by simpa only [m7, m6, mul_assoc] using Nat.mul_le_mul_left m5 h1 : m5 * q6 ^ 2 ≤ m7).trans_lt (hm7_eq ▸ hlt)) hm5_ge (by decide)
  have hq7_le : q7 ≤ 1935720 := pow_le_of_step (by
    rw [pow_one]
    exact (Nat.mul_le_mul_left m6 hq7_le_pow).trans_lt (by change m7 < 10 ^ 21; rw [← hm7_eq]; exact hlt)) hm6_ge (by decide)
  have hT0 : 4887 ≤ 4887 * K0 := Nat.le_mul_of_pos_right 4887 hK0_pos
  have hT1 : 4887 * 63 ≤ 4887 * K0 * q1 ^ f1 := Nat.mul_le_mul hT0 ((by omega : 63 ≤ q1).trans hq1_le_pow)
  have hT2 : 4887 * 63 * 65 ≤ 4887 * K0 * q1 ^ f1 * q2 ^ f2 := Nat.mul_le_mul hT1 ((by omega : 65 ≤ q2).trans hq2_le_pow)
  have hT3 : 4887 * 63 * 65 * 67 ≤ 4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := Nat.mul_le_mul hT2 ((by omega : 67 ≤ q3).trans hq3_le_pow)
  have hT4 : 4887 * 63 * 65 * 67 * 69 ≤ 4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := Nat.mul_le_mul hT3 ((by omega : 69 ≤ q4).trans hq4_le_pow)
  have hT5 : 4887 * 63 * 65 * 67 * 69 * 71 ≤ 4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := Nat.mul_le_mul hT4 ((by omega : 71 ≤ q5).trans hq5_le_pow)
  have hT6 : 4887 * 63 * 65 * 67 * 69 * 71 * 73 ≤ 4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul hT5 ((by omega : 73 ≤ q6).trans hq6_le_pow)
  have hcov0 : Covered m0.properDivisors 12 (4887 * K0) :=
    cover_mul_pow (by decide) (by decide) baseResidues13 baseCover (by decide) (e13 - 1)
  have hcov1 : Covered m1.properDivisors 12 (4887 * K0 * q1 ^ f1) :=
    cover_mul_fresh_pow hm0_pos hq1p.pos (hnd_m0 hq1p hq1_lo) hcov0 (by omega) f1
  have hcov2 : Covered m2.properDivisors 12 (4887 * K0 * q1 ^ f1 * q2 ^ f2) := by
    have hnd2 : ¬ q2 ∣ m1 := by
      dsimp [m1]; rw [not_dvd_mul_iff hq2p]
      exact ⟨hnd_m0 hq2p (by omega), not_dvd_prime_pow_of_ne hq2p hq1p (by omega)⟩
    exact cover_mul_fresh_pow hm1_pos hq2p.pos hnd2 hcov1 (by omega) f2
  have hcov3 : Covered m3.properDivisors 12 (4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
    have hnd3 : ¬ q3 ∣ m2 := by
      dsimp [m2, m1]; rw [not_dvd_mul_iff hq3p, not_dvd_mul_iff hq3p]
      exact ⟨⟨hnd_m0 hq3p (by omega), not_dvd_prime_pow_of_ne hq3p hq1p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq3p hq2p (by omega)⟩
    exact cover_mul_fresh_pow hm2_pos hq3p.pos hnd3 hcov2 (by omega) f3
  have hcov4 : Covered m4.properDivisors 12 (4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
    have hnd4 : ¬ q4 ∣ m3 := by
      dsimp [m3, m2, m1]
      rw [not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p]
      exact ⟨⟨⟨hnd_m0 hq4p (by omega), not_dvd_prime_pow_of_ne hq4p hq1p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq4p hq2p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq4p hq3p (by omega)⟩
    exact cover_mul_fresh_pow hm3_pos hq4p.pos hnd4 hcov3 (by omega) f4
  have hcov5 : Covered m5.properDivisors 12 (4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
    have hnd5 : ¬ q5 ∣ m4 := by
      dsimp [m4, m3, m2, m1]
      rw [not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p]
      exact ⟨⟨⟨⟨hnd_m0 hq5p (by omega), not_dvd_prime_pow_of_ne hq5p hq1p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq5p hq2p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq5p hq3p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq5p hq4p (by omega)⟩
    exact cover_mul_fresh_pow hm4_pos hq5p.pos hnd5 hcov4 (by omega) f5
  have hcov6 : Covered m6.properDivisors 12 (4887 * K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) := by
    have hnd6 : ¬ q6 ∣ m5 := by
      dsimp [m5, m4, m3, m2, m1]
      rw [not_dvd_mul_iff hq6p, not_dvd_mul_iff hq6p, not_dvd_mul_iff hq6p,
        not_dvd_mul_iff hq6p, not_dvd_mul_iff hq6p]
      exact ⟨⟨⟨⟨⟨hnd_m0 hq6p (by omega), not_dvd_prime_pow_of_ne hq6p hq1p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq6p hq2p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq6p hq3p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq6p hq4p (by omega)⟩,
        not_dvd_prime_pow_of_ne hq6p hq5p (by omega)⟩
    exact cover_mul_fresh_pow hm5_pos hq6p.pos hnd6 hcov5 (by omega) f6
  have hnd7 : ¬ q7 ∣ m6 := by
    dsimp [m6, m5, m4, m3, m2, m1]
    rw [not_dvd_mul_iff hq7p, not_dvd_mul_iff hq7p, not_dvd_mul_iff hq7p,
      not_dvd_mul_iff hq7p, not_dvd_mul_iff hq7p, not_dvd_mul_iff hq7p]
    exact ⟨⟨⟨⟨⟨⟨hnd_m0 hq7p (by omega), not_dvd_prime_pow_of_ne hq7p hq1p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq7p hq2p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq7p hq3p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq7p hq4p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq7p hq5p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq7p hq6p (by omega)⟩
  rw [hm7_eq]
  simpa only [K0, mul_assoc] using
    cover_mul_fresh_pow hm6_pos hq7p.pos hnd7 hcov6 (by omega) f7

private lemma excess_le_T5
    {n K7 e13 q1 f1 q2 f2 q3 f3 q4 f4 q5 f5 q6 f6 q7 f7 : ℕ}
    (hq1_lo : 63 ≤ q1) (hq1p : q1.Prime)
    (hq2_lo : q1 + 2 ≤ q2) (hq2p : q2.Prime)
    (hq3_lo : q2 + 2 ≤ q3) (hq3p : q3.Prime)
    (hq4_lo : q3 + 2 ≤ q4) (hq4p : q4.Prime)
    (hq5_lo : q4 + 2 ≤ q5) (hq5p : q5.Prime)
    (hq6_lo : q5 + 2 ≤ q6) (hq6p : q6.Prime)
    (hq7_lo : q6 + 2 ≤ q7) (hq7p : q7.Prime)
    (hn_eq : n = 3 ^ 4 * 5 ^ 1 * 13 ^ e13 *
      (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7))
    (hsig_eq : sigma 1 n = sigma 1 (3 ^ 4) * sigma 1 (5 ^ 1) * sigma 1 (13 ^ e13) *
      (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) *
        sigma 1 (q5 ^ f5) * sigma 1 (q6 ^ f6) * sigma 1 (q7 ^ f7)))
    (hn_B0K7 : n = 5265 * K7) :
    sigma 1 n - 2 * n ≤ 4887 * K7 := by
  have hb3 : sigma 1 (3 ^ 4) * 81 ≤ 3 ^ 4 * 121 := by rw [sigma_3_4]; decide
  have hb5 : sigma 1 (5 ^ 1) * 5 ≤ 5 ^ 1 * 6 := by rw [sigma_5_1]; decide
  have hb13 : sigma 1 (13 ^ e13) * 12 ≤ 13 ^ e13 * 13 :=
    sigma_bound 13 e13 13 (by decide) (by decide) (by decide)
  have hbq1 : sigma 1 (q1 ^ f1) * 62 ≤ q1 ^ f1 * 63 :=
    sigma_bound q1 f1 63 hq1p (by decide) (by omega)
  have hbq2 : sigma 1 (q2 ^ f2) * 64 ≤ q2 ^ f2 * 65 :=
    sigma_bound q2 f2 65 hq2p (by decide) (by omega)
  have hbq3 : sigma 1 (q3 ^ f3) * 66 ≤ q3 ^ f3 * 67 :=
    sigma_bound q3 f3 67 hq3p (by decide) (by omega)
  have hbq4 : sigma 1 (q4 ^ f4) * 68 ≤ q4 ^ f4 * 69 :=
    sigma_bound q4 f4 69 hq4p (by decide) (by omega)
  have hbq5 : sigma 1 (q5 ^ f5) * 70 ≤ q5 ^ f5 * 71 :=
    sigma_bound q5 f5 71 hq5p (by decide) (by omega)
  have hbq6 : sigma 1 (q6 ^ f6) * 72 ≤ q6 ^ f6 * 73 :=
    sigma_bound q6 f6 73 hq6p (by decide) (by omega)
  have hbq7 : sigma 1 (q7 ^ f7) * 74 ≤ q7 ^ f7 * 75 :=
    sigma_bound q7 f7 75 hq7p (by decide) (by omega)
  have hball := bound_mul (bound_mul (bound_mul hb3 hb5) hb13)
    (bound_mul (bound_mul (bound_mul (bound_mul (bound_mul (bound_mul hbq1 hbq2) hbq3) hbq4) hbq5) hbq6) hbq7)
  rw [← hsig_eq, ← hn_eq] at hball
  have hprod1 : (81 * 5 * 12 * (62 * 64 * 66 * 68 * 70 * 72 * 74) : ℕ) = 32279220397670400 := by decide
  have hprod2 : (121 * 6 * 13 * (63 * 65 * 67 * 69 * 71 * 73 * 75) : ℕ) = 69454476903561750 := by decide
  rw [hprod1, hprod2] at hball
  have hcoeff : 5265 * 69454476903561750 ≤ (2 * 5265 + 4887) * 32279220397670400 := by decide
  have hsig_le : sigma 1 n * 32279220397670400 ≤ (2 * 5265 + 4887) * K7 * 32279220397670400 := by
    calc sigma 1 n * 32279220397670400
        ≤ n * 69454476903561750 := hball
      _ = 5265 * 69454476903561750 * K7 := by rw [hn_B0K7]; ring
      _ ≤ (2 * 5265 + 4887) * 32279220397670400 * K7 := Nat.mul_le_mul_right K7 hcoeff
      _ = (2 * 5265 + 4887) * K7 * 32279220397670400 := by ring
  have h1 : sigma 1 n ≤ (2 * 5265 + 4887) * K7 := Nat.le_of_mul_le_mul_right hsig_le (by decide)
  have h2 : (2 * 5265 + 4887) * K7 = 2 * n + 4887 * K7 := by rw [hn_B0K7]; ring
  omega

theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird _hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, _⟩
    rcases x0 with ⟨p3, e3⟩; rcases x1 with ⟨p5, e5⟩; rcases x2 with ⟨p13, e13⟩
    have hp3 : p3 = 3 := h0.2.1.symm
    have he3 : e3 = 4 := (h0.2.2.2 rfl).symm
    have hp5 : p5 = 5 := h1.2.1.symm
    have he5 : e5 = 1 := (h1.2.2.2 rfl).symm
    have hp13 : p13 = 13 := h2.2.1.symm
    have he13 : 1 ≤ e13 := h2.2.2.1
    subst hp3; subst he3; subst hp5; subst he5; subst hp13
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | ⟨y6, _ | ⟨y7, _ | _⟩⟩⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩; rcases y3 with ⟨q3, f3⟩
      rcases y4 with ⟨q4, f4⟩; rcases y5 with ⟨q5, f5⟩; rcases y6 with ⟨q6, f6⟩
      rcases y7 with ⟨q7, f7⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨hq1_lo, _, hq1p, _, hf1,
        hq2_lo, _, hq2p, _, hf2,
        hq3_lo, _, hq3p, _, hf3,
        hq4_lo, _, hq4p, _, hf4,
        hq5_lo, _, hq5p, _, hf5,
        hq6_lo, _, hq6p, _, hf6,
        hq7_lo, _, hq7p, _, hf7, _⟩
      have hn_eq : n = 3 ^ 4 * 5 ^ 1 * 13 ^ e13 *
          (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      let K7 : ℕ := 13 ^ (e13 - 1) * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7
      have hn_B0K7 : n = 5265 * K7 := by
        rw [hn_eq]; dsimp only [K7]
        have h13pow : 13 ^ 1 * 13 ^ (e13 - 1) = 13 ^ e13 := by
          rw [← pow_add, show 1 + (e13 - 1) = e13 by omega]
        calc 3 ^ 4 * 5 ^ 1 * 13 ^ e13 *
              (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7)
            = 3 ^ 4 * 5 ^ 1 * (13 ^ 1 * 13 ^ (e13 - 1)) *
              (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by rw [h13pow]
          _ = 5265 * (13 ^ (e13 - 1) * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 * q7 ^ f7) := by ring
      have hcov7 : Covered n.properDivisors 12 (4887 * K7) :=
        tail_cover_T5 hq1_lo hq1p hf1 hq2_lo hq2p hf2 hq3_lo hq3p hf3 hq4_lo hq4p hf4
          hq5_lo hq5p hf5 hq6_lo hq6p hf6 hq7_lo hq7p hf7 hn_B0K7 hlt
      have hsig_eq : sigma 1 n =
          sigma 1 (3 ^ 4) * sigma 1 (5 ^ 1) * sigma 1 (13 ^ e13) *
          (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) *
            sigma 1 (q5 ^ f5) * sigma 1 (q6 ^ f6) * sigma 1 (q7 ^ f7)) := by
        dsimp only [n]
        rw [sigma_list _ hprimes hpw]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      have hE_upper : sigma 1 n - 2 * n ≤ 4887 * K7 :=
        excess_le_T5 hq1_lo hq1p hq2_lo hq2p hq3_lo hq3p hq4_lo hq4p hq5_lo hq5p
          hq6_lo hq6p hq7_lo hq7p hn_eq hsig_eq hn_B0K7
      have h6_sig : 6 ∣ sigma 1 n := by
        rw [hsig_eq, sigma_5_1]
        refine ⟨sigma 1 (3 ^ 4) * sigma 1 (13 ^ e13) *
          (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) *
            sigma 1 (q5 ^ f5) * sigma 1 (q6 ^ f6) * sigma 1 (q7 ^ f7)), ?_⟩
        ring
      have h6_2n : 6 ∣ 2 * n := by
        rw [hn_B0K7]; exact ⟨1755 * K7, by ring⟩
      have habund : 2 * n < sigma 1 n := by
        simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hweird.1
      have hE_cases : sigma 1 n - 2 * n = 6 ∨ 12 ≤ sigma 1 n - 2 * n := by
        rcases h6_sig with ⟨a, ha⟩
        rcases h6_2n with ⟨b, hb⟩
        omega
      have hpp : n.Pseudoperfect := by
        apply pp_of_sum hweird.1
        rcases hE_cases with hE6 | hE12
        · refine ⟨{1, 5}, ?_, by simp [hE6]⟩
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          have hK7_pos : 0 < K7 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
              (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos hq1p.pos)) (Nat.pow_pos hq2p.pos))
              (Nat.pow_pos hq3p.pos)) (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos))
              (Nat.pow_pos hq6p.pos)) (Nat.pow_pos hq7p.pos)
          have hn_gt5 : 5 < n := by rw [hn_B0K7]; omega
          rcases hd with rfl | rfl
          · exact Nat.mem_properDivisors.mpr ⟨one_dvd n, by omega⟩
          · refine Nat.mem_properDivisors.mpr ⟨?_, hn_gt5⟩
            rw [hn_B0K7]; exact ⟨1053 * K7, by ring⟩
        · exact hcov7 (sigma 1 n - 2 * n) hE12 hE_upper
      exact hweird.2 hpp
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470Wave2T5

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 :=
  OMA.Erdos470Wave2T5.solve
