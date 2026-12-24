import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @huurou
-- Subset-sum interval and divisor-product techniques adapted from @chenyangsu,
-- https://github.com/lefttosolve2/open-math-agents/pull/274490.
-- Exponent-list divisibility adapted from @huurou,
-- https://github.com/lefttosolve2/open-math-agents/pull/324729.

-- Four-variable AM-GM, congruences and interval coverage also adapted from @huurou,
-- https://github.com/lefttosolve2/open-math-agents/pull/326432.
namespace OMA.Erdos470Even113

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

private lemma odd_pow_of_odd {a e : ℕ} (ha : Odd a) : Odd (a ^ e) := by
  induction e with
  | zero => exact ⟨0, by simp⟩
  | succ e ih => rw [pow_succ]; exact ih.mul ha

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma dvd_excess {d n s : ℕ} (hdn : d ∣ n) (hds : d ∣ s) (h2n : 2 * n ≤ s) :
    d ∣ s - 2 * n := by
  rcases hdn with ⟨a, rfl⟩
  rcases hds with ⟨b, rfl⟩
  refine ⟨b - 2 * a, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  have : d * (2 * a) = 2 * (d * a) := by ring
  rw [this]

private lemma step_bound_of_pow {B T C X q rem mp lim : ℕ}
    (hX : mp ≤ X) (hmp : 1 ≤ mp) (hCT : C ≤ T) (hrem : 1 ≤ rem)
    (hsize : B * X * q ^ rem ≤ lim)
    (hcmp : lim * (C + 1) ^ rem < B * mp * ((T - C) * mp) ^ rem) :
    q * (C + 1) + C ≤ T * X + 2 := by
  by_contra! hgt
  have h1 : (T - C) * X < q * (C + 1) := by
    have hCX : C ≤ C * X := Nat.le_mul_of_pos_right C (by omega)
    have hTX : (T - C) * X + C * X = T * X := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hCT]
    omega
  have h2 : (T - C) * mp < q * (C + 1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left (T - C) hX) h1
  have h3 : ((T - C) * mp) ^ rem < (q * (C + 1)) ^ rem :=
    Nat.pow_lt_pow_left h2 (by omega)
  have h4 : B * mp * ((T - C) * mp) ^ rem ≤ B * X * (q * (C + 1)) ^ rem :=
    Nat.mul_le_mul (Nat.mul_le_mul_left B hX) (le_of_lt h3)
  rw [mul_pow q (C + 1)] at h4
  have h5 : B * X * (q ^ rem * (C + 1) ^ rem) ≤ lim * (C + 1) ^ rem := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hsize
  linarith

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


private def pp (l : List (ℕ × ℕ)) : ℕ := (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod
private lemma pp_cons (p e : ℕ) (l : List (ℕ × ℕ)) : pp ((p, e) :: l) = p ^ e * pp l := by
  simp [pp]
private lemma pp_dvd_pp {xs ys : List (ℕ × ℕ)}
    (h : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2 ≤ y.2) xs ys) :
    pp xs ∣ pp ys := by
  induction h with
  | nil => simp [pp]
  | @cons x y xs ys hxy htail ih =>
    rcases x with ⟨p,e⟩
    rcases y with ⟨q,f⟩
    rcases hxy with ⟨rfl,hle⟩
    rw [pp_cons, pp_cons]
    exact mul_dvd_mul (Nat.pow_dvd_pow p hle) ih



private def limit : ℕ := 10 ^ 21 - 1
private def B0 : ℕ := 3076425
private def T0 : ℕ := 3033838
private def C0 : ℕ := 23

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma baseCover : Covered B0.properDivisors C0 T0 := by
  have h : checkDivSet [(3, 2), (5, 2), (11, 2), (113, 1)] B0 8 C0 3033861 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma res11 : Residues B0 11 18 :=
  checkResidues_sound (ds := [1, 3, 5, 9]) (by decide +kernel)

private lemma res113 : Residues B0 113 147 :=
  checkResidues_sound (ds := [1, 3, 5, 9, 11, 15, 25, 33, 45]) (by decide +kernel)

private def seed : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]

private lemma smallSeed {x : ℕ} (hx : x < 23) (h2 : x ≠ 2) (h7 : x ≠ 7)
    (h22 : x ≠ 22) : ∃ t ⊆ B0.properDivisors, ∑ d ∈ t, d = x := by
  have hcheck : ∀ f : Fin 23, f.val ≠ 2 → f.val ≠ 7 → f.val ≠ 22 →
      (subsetMask seed).testBit f.val = true := by decide +kernel
  obtain ⟨t,ht,hs⟩ := subsetSum_of_testBit (l := seed) (x := x)
    (by decide) (hcheck ⟨x,hx⟩ h2 h7 h22)
  have hsub : seed.toFinset ⊆ B0.properDivisors := by
    intro d hd
    simp [seed] at hd
    rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Nat.mem_properDivisors.mpr ⟨by decide, by decide⟩
  exact ⟨t, ht.trans hsub, hs⟩

private lemma sigma_3_2 : sigma 1 (3 ^ 2) = 13 := by
  rw [powerSum_eq_sigma (by decide)]
  decide

private lemma sigma_5_2 : sigma 1 (5 ^ 2) = 31 := by
  rw [powerSum_eq_sigma (by decide)]
  decide
private lemma sigma_pp_power (l : List (ℕ × ℕ)) (hpr : ∀ t ∈ l, t.1.Prime)
    (hpw : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 (pp l) = (l.map fun t => powerSum t.1 t.2).prod := by
  rw [pp, sigma_list l hpr hpw]
  congr 1
  apply List.map_congr_left
  intro t ht
  exact powerSum_eq_sigma (hpr t ht) t.2

private lemma fixed_mod3 (p e : ℕ) (hp : p % 3 = 2) :
    powerSum p e % 3 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, Nat.add_mod, Nat.mul_mod, ih, hp]
    by_cases he : e % 2 = 0
    · have hs : (e+1)%2 = 1 := by omega
      simp [he, hs]
    · have hs : (e+1)%2 = 0 := by omega
      simp [he, hs]

private lemma even_from_sigma {p e n : ℕ} (hp : p.Prime) (hm : p%3=2)
    (hd : sigma 1 (p^e) ∣ sigma 1 n) (h3 : ¬ 3 ∣ sigma 1 n) : e%2=0 := by
  by_contra he
  apply h3
  apply dvd_trans _ hd
  rw [powerSum_eq_sigma hp]
  exact Nat.dvd_of_mod_eq_zero (by rw [fixed_mod3 p e hm, if_neg he])

private lemma amgm4_int (a b c d : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    256*a*b*c*d ≤ (a+b+c+d)^4 := by
  have pair (x y : ℤ) : 4*x*y ≤ (x+y)^2 := by nlinarith [sq_nonneg (x-y)]
  have hmul := mul_le_mul (pair a b) (pair c d) (by positivity) (by positivity)
  have hsum := pow_le_pow_left₀ (by positivity : 0 ≤ 4*(a+b)*(c+d))
    (pair (a+b) (c+d)) 2
  calc
    256*a*b*c*d = 16*((4*a*b)*(4*c*d)) := by ring
    _ ≤ 16*((a+b)^2*(c+d)^2) := mul_le_mul_of_nonneg_left hmul (by decide)
    _ = (4*(a+b)*(c+d))^2 := by ring
    _ ≤ (((a+b)+(c+d))^2)^2 := hsum
    _ = ((a+b)+(c+d))^4 := by ring
    _ = (a+b+c+d)^4 := by ring

private lemma amgm4_nat (a b c d : ℕ) :
    256*a*b*c*d ≤ (a+b+c+d)^4 := by
  exact_mod_cast amgm4_int (a:ℤ) (b:ℤ) (c:ℤ) (d:ℤ)
    (by positivity) (by positivity) (by positivity) (by positivity)

private lemma prime_mod3 {p : ℕ} (hp : p.Prime) (hlo : 165 ≤ p)
    (h : ¬ 3 ∣ p+1) : p%3=1 := by
  have hnd : ¬ 3 ∣ p := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp hd
    omega
  have h0 : p%3≠0 := fun hm => hnd (Nat.dvd_of_mod_eq_zero hm)
  have h2 : p%3≠2 := fun hm => h (Nat.dvd_of_mod_eq_zero (by omega))
  omega


set_option maxHeartbeats 500000 in
private lemma product_progression (P T : ℕ) (he : 5524127336*T=347636025*P+11)
    (hp : P ≤ 2876571839756) :
    ∃ j : ℕ, j ≤ 519 ∧ P=5338265133+5524127336*j ∧ T=335939626+347636025*j := by
  have heqInt : (5524127336:ℤ)*T=347636025*(P:ℤ)+11 := by exact_mod_cast he
  let J : ℤ := 3030056929*((T:ℤ)-335939626)-190682959*((P:ℤ)-5338265133)
  have hi : (P:ℤ)-5338265133=5524127336*J := by
    dsimp [J]; linarith
  have ht : (T:ℤ)-335939626=347636025*J := by
    dsimp [J]; linarith
  have hpz : (P:ℤ) ≤ 2876571839756 := by exact_mod_cast hp
  have hpn : 0 ≤ (P:ℤ) := by positivity
  clear_value J
  have hl : 0 ≤ J := by
    by_contra! h
    have hj : J ≤ -1 := Int.le_sub_one_of_lt h
    linarith only [hi,hpn,hj]
  have hu : J ≤ 519 := by
    by_contra! h
    have hj : 520 ≤ J := Int.add_one_le_of_lt h
    linarith only [hi,hpz,hj]
  have hjNat : (J.toNat : ℤ) = J := Int.toNat_of_nonneg hl
  refine ⟨J.toNat, ?_, ?_, ?_⟩
  · exact_mod_cast (show (J.toNat : ℤ) ≤ 519 by rw [hjNat]; exact hu)
  · exact_mod_cast (show (P : ℤ) = 5338265133+5524127336*(J.toNat : ℤ) by rw [hjNat]; linarith only [hi])
  · exact_mod_cast (show (T : ℤ) = 335939626+347636025*(J.toNat : ℤ) by rw [hjNat]; linarith only [ht])

private def pairBad (u v : ℕ) : Bool :=
  let j := 2+3*u
  let x := 169+6*v
  ((5338265133+5524127336*j) % x == 0) &&
    ((16*(335939626+347636025*j)) % (x+1) == 0)


private def roots : List ℕ := [
  0, 0, 180, 41, 101, 123, 115, 150, 0, 97, 130, 230, 26, 0, 162, 0,
  210, 141, 242, 160, 143, 95, 0, 162, 245, 250, 0, 186, 256, 0, 57, 65,
  0, 152, 224, 139, 0, 24, 223, 0, 197, 5, 131, 0, 396, 323, 60, 74,
  363, 347, 0, 0, 0, 241, 279, 396, 475, 0, 371, 237, 369, 440, 115, 265,
  0, 0, 315, 460, 313, 316, 0, 0, 296, 25, 476, 293, 415, 465, 0, 370,
  272, 65, 13, 47, 522, 0, 390, 43, 279, 0, 29, 0, 0, 181, 386, 269,
  565, 254, 658, 0, 513, 0, 349, 565, 0, 653, 0, 308, 0, 782, 91, 545,
  743, 0, 683, 119, 815, 0, 425, 859, 0, 855, 687, 292, 503, 229, 165, 0,
  147, 484, 0, 810, 0, 477, 0, 327, 300, 0, 50, 449, 876, 0, 189, 0,
  809, 790, 0, 938, 0, 599, 902, 590, 277, 368, 264, 0, 0, 778, 690, 150,
  1079, 1015, 0, 0, 629, 0, 1005, 412, 547, 0, 279, 1095, 719, 704, 648, 369,
  0, 741, 603, 767, 448, 170, 0, 0, 0, 341, 1150, 65, 532]

private def rootAt (v : ℕ) : ℕ := roots.getD v 0

private def qVal (u : ℕ) : ℕ := 16*(335939626+347636025*(2+3*u))

private def rootCheck (v r : ℕ) : Bool :=
  let x := 169+6*v
  if Nat.gcd x 16572382008 = 1 then
    decide (r<x) && ((16386519805+16572382008*r)%x == 0) &&
    (decide (172<r) || (qVal r % (x+1) != 0)) &&
    (decide (172<r+x) || (qVal (r+x) % (x+1) != 0))
  else true

private def checkRoots (v : ℕ) : List ℕ → Bool
  | [] => true
  | r :: rs => rootCheck v r && checkRoots (v+1) rs

private lemma checkRoots_sound : ∀ {rs : List ℕ} {v i : ℕ},
    checkRoots v rs = true → i < rs.length →
      rootCheck (v+i) (rs.getD i 0) = true
  | [], _, _, _, hlt => by simp at hlt
  | r::rs, v, 0, h, _ => by
    change (rootCheck v r && checkRoots (v+1) rs) = true at h
    simp only [Bool.and_eq_true] at h
    simpa only [Nat.add_zero,List.getD_cons_zero] using h.1
  | r::rs, v, i+1, h, hlt => by
    change (rootCheck v r && checkRoots (v+1) rs) = true at h
    simp only [Bool.and_eq_true] at h
    have hi : i < rs.length := by simpa using hlt
    have hrec := checkRoots_sound (rs := rs) (v := v+1) (i := i) h.2 hi
    simpa only [show v+1+i=v+(i+1) by omega, List.getD_cons_succ] using hrec

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
private lemma rootChecks : checkRoots 0 roots = true := by decide +kernel

private lemma gcd_of_divisibility {x u : ℕ}
    (hp : x ∣ 16386519805+16572382008*u) :
    Nat.gcd x 16572382008 = 1 := by
  have h1 := dvd_trans (Nat.gcd_dvd_left x 16572382008) hp
  have h2 := dvd_mul_of_dvd_left (Nat.gcd_dvd_right x 16572382008) u
  have h3 : Nat.gcd x 16572382008 ∣ 16386519805 := by
    simpa using Nat.dvd_sub h1 h2
  have hg := Nat.dvd_gcd h3 (Nat.gcd_dvd_right x 16572382008)
  rw [show Nat.gcd 16386519805 16572382008 = 1 by decide] at hg
  exact Nat.dvd_one.mp hg

set_option maxRecDepth 4096 in
private lemma roots_length : roots.length = 189 := by decide +kernel

private lemma ltTwo {t : ℕ} (ht : t<2) : t=0 ∨ t=1 := by omega

set_option maxRecDepth 4096 in
private lemma noPair (u v : ℕ) (hu : u ≤ 172) (hv : v ≤ 188) :
    pairBad u v = false := by
  by_contra hbad
  have hpair : pairBad u v = true := by
    cases h : pairBad u v
    · exact (hbad h).elim
    · rfl
  let x := 169+6*v
  let r := rootAt v
  have hxpos : 0<x := by dsimp [x]; omega
  have hxlo : 169≤x := by dsimp [x]; omega
  have hpq : ((5338265133+5524127336*(2+3*u)) % x = 0) ∧
      (qVal u % (x+1)=0) := by
    simpa [pairBad,x,qVal] using hpair
  have hPform : 5338265133+5524127336*(2+3*u) = 16386519805+16572382008*u := by ring
  have hpmod : (16386519805+16572382008*u)%x=0 := hPform ▸ hpq.1
  have hgc := gcd_of_divisibility (Nat.dvd_of_mod_eq_zero hpmod)
  have hlen : roots.length = 189 := roots_length
  have hck : rootCheck v r = true := by
    have hc := checkRoots_sound (rs := roots) (v := 0) (i := v) rootChecks (by rw [hlen]; exact Nat.lt_succ_of_le hv)
    simpa only [Nat.zero_add,r,rootAt] using hc
  change (if Nat.gcd x 16572382008 = 1 then
    decide (r<x) && ((16386519805+16572382008*r)%x == 0) &&
    (decide (172<r) || (qVal r % (x+1) != 0)) &&
    (decide (172<r+x) || (qVal (r+x) % (x+1) != 0))
    else true) = true at hck
  rw [if_pos hgc] at hck
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne] at hck
  obtain ⟨⟨⟨hrlt, hpr⟩, hq1⟩, hq2⟩ := hck
  have hm : (16386519805+16572382008*u) ≡ (16386519805+16572382008*r) [MOD x] := by
    change _ % x = _ % x
    rw [hpmod,hpr]
  have hmr : u ≡ r [MOD x] := Nat.ModEq.cancel_left_of_coprime hgc (Nat.ModEq.add_left_cancel' _ hm)
  have hur : u%x=r := by
    change u%x=r%x at hmr
    rwa [Nat.mod_eq_of_lt hrlt] at hmr
  have hdiv_bound : u/x < 2 := (Nat.div_lt_iff_lt_mul hxpos).mpr (by
    clear * - hu hxlo
    omega)
  have hposs := Nat.mod_add_div u x
  rw [hur] at hposs
  have hdiv_cases : u/x=0 ∨ u/x=1 := ltTwo hdiv_bound
  rcases hdiv_cases with h0|h1
  · rw [h0,mul_zero,add_zero] at hposs
    rcases hq1 with hq1|hq1
    · clear * - hq1 hposs hu
      omega
    · apply hq1; rw [hposs]; exact hpq.2
  · rw [h1,mul_one] at hposs
    rcases hq2 with hq2|hq2
    · clear * - hq2 hposs hu
      omega
    · apply hq2; rw [hposs]; exact hpq.2

private lemma excess22 {s n : ℕ} (hab : 2*n<s) (hsm : s%3=1)
    (hnm : n%3=0) (hev : s%2=0) (hE : s-2*n=2 ∨ s-2*n=7 ∨ s-2*n=22) :
    s-2*n=22 := by omega

set_option maxHeartbeats 800000 in
set_option maxRecDepth 4096 in
private lemma congruence_product {x y z w n : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 165 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w)
    (hxodd : Odd x) (hyodd : Odd y) (hzodd : Odd z) (hwodd : Odd w)
    (hn : n = 347636025*(x*y*z*w)) (hlim : n ≤ limit)
    (hs : sigma 1 n = 690515917*((x+1)*(y+1)*(z+1)*(w+1)))
    (h3 : ¬ 3 ∣ sigma 1 n) (hab : 2*n < sigma 1 n)
    (hE : sigma 1 n-2*n=2 ∨ sigma 1 n-2*n=7 ∨ sigma 1 n-2*n=22) : False := by
  let P := x*y*z*w
  let Q := (x+1)*(y+1)*(z+1)*(w+1)
  change n = 347636025*P at hn
  change sigma 1 n = 690515917*Q at hs
  have hnd (p : ℕ) (hp : p+1 ∣ Q) : ¬ 3 ∣ p+1 := by
    intro hh
    apply h3
    rw [hs]
    exact dvd_mul_of_dvd_right (dvd_trans hh hp) _
  have hmx := prime_mod3 px hx (hnd x ⟨(y+1)*(z+1)*(w+1), by dsimp [Q]; ring⟩)
  have hmy := prime_mod3 py (by omega) (hnd y ⟨(x+1)*(z+1)*(w+1), by dsimp [Q]; ring⟩)
  have hmz := prime_mod3 pz (by omega) (hnd z ⟨(x+1)*(y+1)*(w+1), by dsimp [Q]; ring⟩)
  have hmw := prime_mod3 pw (by omega) (hnd w ⟨(x+1)*(y+1)*(z+1), by dsimp [Q]; ring⟩)
  have hPm : P%3=1 := by
    dsimp [P]
    rw [Nat.mul_mod (x*y*z) w 3, Nat.mul_mod (x*y) z 3, Nat.mul_mod x y 3, hmx,hmy,hmz,hmw]
  have hQm : Q%3=1 := by
    have hx' : (x+1)%3=2 := by omega
    have hy' : (y+1)%3=2 := by omega
    have hz' : (z+1)%3=2 := by omega
    have hw' : (w+1)%3=2 := by omega
    dsimp [Q]
    rw [Nat.mul_mod ((x+1)*(y+1)*(z+1)) (w+1) 3,
      Nat.mul_mod ((x+1)*(y+1)) (z+1) 3, Nat.mul_mod (x+1) (y+1) 3,
      hx',hy',hz',hw']
  have hsigMod : sigma 1 n % 3=1 := by
    rw [hs, Nat.mul_mod, hQm]
  have hnMod : n%3=0 := by rw [hn,Nat.mul_mod]; norm_num
  have heven (p : ℕ) (hp : Odd p) : 2 ∣ p+1 := by
    obtain ⟨j,hj⟩ := hp
    exact ⟨j+1, by omega⟩
  have hdiv16 : 16 ∣ Q := by
    dsimp [Q]
    have hd := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (heven x hxodd) (heven y hyodd))
      (heven z hzodd)) (heven w hwodd)
    norm_num at hd
    exact hd
  obtain ⟨T,hT⟩ := hdiv16
  have hsigEven : sigma 1 n % 2=0 := by
    rw [hs,hT]
    exact Nat.mod_eq_zero_of_dvd ⟨690515917*8*T, by ring⟩
  have hE22 : sigma 1 n-2*n=22 := excess22 hab hsigMod hnMod hsigEven hE
  have hsum := Nat.sub_add_cancel hab.le
  rw [hE22,hs,hn,hT] at hsum
  have hEq' : 5524127336*T=347636025*P+11 := by
    have hh : 2*(5524127336*T)=2*(347636025*P+11) := calc
      _ = 690515917*(16*T) := by ring
      _ = 22+2*(347636025*P) := hsum.symm
      _ = _ := by ring
    exact Nat.eq_of_mul_eq_mul_left (by decide) hh
  have hpBound : P ≤ 2876571839756 := by
    rw [hn] at hlim
    by_contra! hbad
    have hp : 347636025*2876571839757 ≤ 347636025*P :=
      Nat.mul_le_mul_left _ hbad
    exact (not_le_of_gt (by decide : limit < 347636025*2876571839757)) (hp.trans hlim)
  obtain ⟨j,hj,hP,hT'⟩ := product_progression P T hEq' hpBound
  have hjmod : j%3=2 := by
    rw [hP, Nat.add_mod, Nat.mul_mod] at hPm
    norm_num at hPm
    clear * - hPm
    omega
  have hxmod : x%6=1 := by
    obtain ⟨v,hv⟩ := hxodd
    clear * - hmx hv
    omega
  have hxpow : x^4 ≤ P := by
    dsimp [P]
    simpa [pow_succ,pow_zero,one_mul] using
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_refl x) (show x ≤ y by omega))
        (show x ≤ z by omega)) (show x ≤ w by omega)
  have hxBound : x ≤ 1302 := by
    by_contra! hlarge
    have hl := Nat.pow_le_pow_left hlarge 4
    exact (not_le_of_gt (by decide : 2876571839756 < 1303^4)) (hl.trans (hxpow.trans hpBound))
  let u := j/3
  let v := (x-169)/6
  have hju : j=2+3*u := by
    dsimp [u]
    clear * - hjmod
    omega
  have hxv : x=169+6*v := by
    dsimp [v]
    clear * - hxmod hx
    omega
  have hu : u ≤ 172 := by
    clear * - hj hju
    omega
  have hv : v ≤ 188 := by
    clear * - hxBound hxv
    omega
  have hdP : x ∣ P := ⟨y*z*w, by dsimp [P]; ring⟩
  have hdQ : x+1 ∣ Q := ⟨(y+1)*(z+1)*(w+1), by dsimp [Q]; ring⟩
  have hp0 := Nat.mod_eq_zero_of_dvd hdP
  have hq0 := Nat.mod_eq_zero_of_dvd hdQ
  rw [hP,hju,hxv] at hp0
  rw [hT,hT',hju,hxv] at hq0
  have hbad : pairBad u v = true := by simp [pairBad,hp0,hq0]
  exact Bool.false_ne_true ((noPair u v hu hv).symm.trans hbad)

set_option maxHeartbeats 1500000 in
private lemma four_deficient (P R Q : ℕ)
    (hPR : P+R ≤ Q) (hR : 4*P ≤ 393*R)
    (hdef : 690515917*Q < 695272050*P) : False := by
  linarith only [hPR,hR,hdef,Nat.zero_le P]

private lemma prime_dvd_pp {p : ℕ} (hp : p.Prime) :
    ∀ {l : List (ℕ × ℕ)}, (∀ x ∈ l, x.1.Prime) → p ∣ pp l →
    ∃ x ∈ l, x.1 = p
  | [], _, hd => by simp [pp, hp.not_dvd_one] at hd
  | (q,e)::l, hpr, hd => by
    rw [pp_cons, hp.dvd_mul] at hd
    rcases hd with hq | hl
    · have hqp := hpr (q,e) (by simp)
      have hdq := hp.dvd_of_dvd_pow hq
      exact ⟨(q,e), by simp, (Nat.prime_dvd_prime_iff_eq hp hqp).mp hdq |>.symm⟩
    · obtain ⟨z,hz,hpz⟩ := prime_dvd_pp hp (fun x hx => hpr x (by simp [hx])) hl
      exact ⟨z, by simp [hz], hpz⟩



private def evenFactors : List (ℕ × ℕ) := [(3,2),(5,2),(11,2),(113,2)]

private lemma even_primes : ∀ t ∈ evenFactors, t.1.Prime := by
  intro t ht
  simp [evenFactors] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> norm_num

private lemma even_pairwise :
    evenFactors.Pairwise (fun x y => x.1 < y.1) := by
  simp [evenFactors,List.pairwise_cons]

private lemma coprime_C (p : ℕ) (hp : p.Prime) (hlo : 165 ≤ p) : p.Coprime 347636025 := by
  rw [show (347636025:ℕ) = pp evenFactors by decide]
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  obtain ⟨t,ht,heq⟩ := prime_dvd_pp hp even_primes hd
  simp [evenFactors] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> omega

private lemma sigma_C : sigma 1 347636025 = 690515917 := by
  simpa only [show pp evenFactors = 347636025 by decide,
    show (List.map (fun t => powerSum t.1 t.2) evenFactors).prod = 690515917 by decide]
    using sigma_pp_power _ even_primes even_pairwise
private lemma sigma_newprime {m p : ℕ} (hp : p.Prime) (hcop : p.Coprime m) :
    sigma 1 (m*p) = sigma 1 m*(p+1) := by
  have hsig : sigma 1 p = p+1 := by simpa [powerSum] using powerSum_eq_sigma hp 1
  rw [isMultiplicative_sigma.map_mul_of_coprime hcop.symm,hsig]

private lemma sigma_three {M x y z : ℕ}
    (hM : ∀ p : ℕ, p.Prime → 165 ≤ p → p.Coprime M)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime)
    (hx : 165 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) :
    sigma 1 (M*x*y*z) = sigma 1 M*(x+1)*(y+1)*(z+1) := by
  have hcx := hM x px hx
  have hcy := (hM y py (by omega)).mul_right ((Nat.coprime_primes py px).mpr (by omega))
  have hcz := ((hM z pz (by omega)).mul_right
    ((Nat.coprime_primes pz px).mpr (by omega))).mul_right
    ((Nat.coprime_primes pz py).mpr (by omega))
  rw [sigma_newprime pz hcz,sigma_newprime py hcy,sigma_newprime px hcx]

private lemma sigma_four {M x y z w : ℕ}
    (hM : ∀ p : ℕ, p.Prime → 165 ≤ p → p.Coprime M)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 165 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w) :
    sigma 1 (M*x*y*z*w) = sigma 1 M*(x+1)*(y+1)*(z+1)*(w+1) := by
  have hcw := (((hM w pw (by omega)).mul_right
    ((Nat.coprime_primes pw px).mpr (by omega))).mul_right
    ((Nat.coprime_primes pw py).mpr (by omega))).mul_right
    ((Nat.coprime_primes pw pz).mpr (by omega))
  rw [sigma_newprime pw hcw,sigma_three hM px py pz hx hxy hyz]

private lemma sigma_four_C {x y z w : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 165 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w) :
    sigma 1 (347636025*(x*y*z*w)) = 690515917*((x+1)*(y+1)*(z+1)*(w+1)) := by
  rw [show 347636025*(x*y*z*w) = 347636025*x*y*z*w by simp only [mul_assoc]]
  rw [sigma_four coprime_C px py pz pw hx hxy hyz hzw,sigma_C]
  simp only [mul_assoc]

private lemma multiplier_small {n x y z w K : ℕ}
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hx : 165 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w)
    (hPpos : 0 < x*y*z*w) (hlim : n ≤ limit)
    (hnEq : n=347636025*(x*y*z*w)*K)
    (hprim : ∀ t ∈ n.properDivisors, t.Deficient) : K < 121 := by
  let P := x*y*z*w
  change 0 < P at hPpos
  change n=347636025*P*K at hnEq

  by_contra! hge
  have hPbound : P < 393^4 := by
    by_contra! hlarge
    have hlo := Nat.mul_le_mul (Nat.mul_le_mul_left 347636025 hlarge) hge
    rw [← hnEq] at hlo
    exact (not_le_of_gt (by decide : limit < 347636025*393^4*121)) (hlo.trans hlim)
  have hproper : 347636025*P < n := by
    rw [hnEq]
    exact lt_mul_of_one_lt_right (Nat.mul_pos (by decide) hPpos) (lt_of_lt_of_le (by decide : 1 < 121) hge)
  have hdvd : 347636025*P ∣ n := by rw [hnEq]; exact dvd_mul_right _ _
  let R := x*y*z+x*y*w+x*z*w+y*z*w
  have ham : 256*P^3 ≤ R^4 := by
    dsimp [P,R]
    convert amgm4_nat (x*y*z) (x*y*w) (x*z*w) (y*z*w) using 1 <;> ring
  have hR : 4*P ≤ 393*R := by
    by_contra! hless
    have hpow := Nat.pow_lt_pow_left hless (n := 4) (by decide)
    have hineq : 393^4*(256*P^3) < 256*P*P^3 := calc
      _ ≤ 393^4*R^4 := Nat.mul_le_mul_left _ ham
      _ = (393*R)^4 := by ring
      _ < (4*P)^4 := hpow
      _ = _ := by ring
    have hcancel : 393^4*256 < 256*P := Nat.lt_of_mul_lt_mul_right
      (show (393^4*256)*P^3 < (256*P)*P^3 by
        calc
          _ = 393^4*(256*P^3) := by ring
          _ < 256*P*P^3 := hineq)
    have hc : 256*393^4 < 256*P := by rwa [Nat.mul_comm 256 (393^4)]
    exact (not_lt_of_ge hPbound.le) (Nat.lt_of_mul_lt_mul_left hc)
  have hs := sigma_four_C px py pz pw hx hxy hyz hzw
  change sigma 1 (347636025*P) = _ at hs
  have hdef := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd,hproper⟩))
  rw [hs] at hdef
  have hPR : P+R ≤ (x+1)*(y+1)*(z+1)*(w+1) := by
    rw [show (x+1)*(y+1)*(z+1)*(w+1) =
        P+R+(x*y+x*z+x*w+y*z+y*w+z*w+x+y+z+w+1) by dsimp [P,R]; ring]
    exact Nat.le_add_right _ _
  have hdef' : 690515917*((x+1)*(y+1)*(z+1)*(w+1)) < 695272050*P := by
    convert hdef using 1 <;> ring
  exact four_deficient P R _ hPR hR hdef' 

private lemma small_power (K p e : ℕ) (hK : K < 121) (hp : 121 ≤ p) (hl : p^e ≤ K) :
    e=0 := by
  by_contra he
  have hle := Nat.le_self_pow he p
  exact (not_le_of_gt hK) (hp.trans (hle.trans hl))

private lemma even_sub_two (e : ℕ) (he : e%2=0) : (e-2)%2=0 := by omega

private lemma even_lower_two (e : ℕ) (he : e%2=0) (h : 1 ≤ e) : 2 ≤ e := by omega

private lemma even_lower_four (e : ℕ) (he : e%2=0) (h : 2 ≤ e) (hne : e≠2) :
    4 ≤ e := by omega

private lemma small_even_power (K p e : ℕ) (hK : K < 121) (hp : 11 ≤ p)
    (he : e%2=0) (hl : p^e ≤ K) : e=0 := by
  by_contra hn0
  have hle : p^2 ≤ p^e := Nat.pow_le_pow_right (by omega) (by omega)
  have hnum : 121 ≤ p^2 := Nat.pow_le_pow_left hp 2
  exact (not_le_of_gt hK) ((by decide : 121 ≤ 121).trans (hnum.trans (hle.trans hl)))

set_option maxHeartbeats 800000 in
private lemma small_contra (b d x y z w f g h i : ℕ)
    (hb : 2 ≤ b) (hd : 1 ≤ d)
    (hx : 165 ≤ x) (hxy : x+2 ≤ y) (hyz : y+2 ≤ z) (hzw : z+2 ≤ w)
    (hf : 0 < f) (hg : 0 < g) (hh : 0 < h) (hi : 0 < i)
    (px : x.Prime) (py : y.Prime) (pz : z.Prime) (pw : w.Prime)
    (hpr : ∀ t ∈ [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)], t.1.Prime)
    (hpw : [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)].Pairwise
      (fun x y => x.1 < y.1))
    (hlim : pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)] ≤ limit)
    (hab : 2*pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)] <
      sigma 1 (pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)]))
    (hE : sigma 1 (pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)]) -
      2*pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)] = 2 ∨
      sigma 1 (pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)]) -
      2*pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)] = 7 ∨
      sigma 1 (pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)]) -
      2*pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)] = 22)
    (hprim : ∀ t ∈ (pp [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)]).properDivisors,
      t.Deficient) : False := by
  let l := [(3,2),(5,2),(11,b),(113,d),(x,f),(y,g),(z,h),(w,i)]
  let n := pp l
  change ∀ t ∈ l, t.1.Prime at hpr
  change l.Pairwise (fun x y => x.1 < y.1) at hpw
  change n ≤ limit at hlim
  change 2*n < sigma 1 n at hab
  change sigma 1 n-2*n=2 ∨ sigma 1 n-2*n=7 ∨ sigma 1 n-2*n=22 at hE
  change ∀ t ∈ n.properDivisors, t.Deficient at hprim
  have hxpos := px.pos
  have hypos := py.pos
  have hzpos := pz.pos
  have hwpos := pw.pos
  have h3n : 3 ∣ n := by
    dsimp [n, l, pp]
    simp only [List.map_cons, List.map_nil,List.prod_cons,List.prod_nil]
    exact dvd_mul_of_dvd_left (by decide : 3 ∣ (3^2:ℕ)) _
  have h3 : ¬ 3 ∣ sigma 1 n := by
    intro hdvd
    have hd := dvd_excess h3n hdvd hab.le
    rcases hE with hE|hE|hE <;> rw [hE] at hd <;> norm_num at hd
  have hdiv (p e : ℕ) (hm : (p,e) ∈ l) : sigma 1 (p^e) ∣ sigma 1 n := by
    dsimp only [n, pp]
    rw [sigma_list l hpr hpw]
    exact List.dvd_prod (List.mem_map.mpr ⟨(p,e),hm,rfl⟩)
  have hbe := even_from_sigma (by decide : Nat.Prime 11) (by decide) (hdiv 11 b (by simp [l])) h3
  have hde := even_from_sigma (by decide : Nat.Prime 113) (by decide) (hdiv 113 d (by simp [l])) h3
  have hb2 := hb
  have hd2 := even_lower_two d hde hd
  let P := x*y*z*w
  have hPpos : 0 < P := by dsimp [P]; positivity
  let extra := [(11,b-2),(113,d-2),(x,f-1),(y,g-1),(z,h-1),(w,i-1)]
  let K := pp extra
  have hkPos : 0 < K := by
    simp only [K,extra,pp,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil]
    positivity
  have hnEq : n = 347636025*P*K := by
    have hs (p e t : ℕ) (ht : t ≤ e) : p^e = p^t * p^(e-t) := by
      rw [← pow_add, Nat.add_sub_of_le ht]
    simp only [n,l,pp,P,K,extra,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil]
    rw [hs 11 b 2 hb2, hs 113 d 2 hd2,
      hs x f 1 hf, hs y g 1 hg, hs z h 1 hh, hs w i 1 hi]
    simp only [List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one,pow_add,pow_one]
    ring
  have hKsmall := multiplier_small px py pz pw hx hxy hyz hzw hPpos hlim hnEq hprim
  have hfactor (p e : ℕ) (hm : (p,e) ∈ extra) : p^e ≤ K :=
    Nat.le_of_dvd hkPos (List.dvd_prod (List.mem_map.mpr ⟨(p,e),hm,rfl⟩))
  have hbEq : b=2 := by
    have h0 := small_even_power K 11 (b-2) hKsmall (by decide) (even_sub_two b hbe) (hfactor 11 (b-2) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hb2
  have hdEq : d=2 := by
    have h0 := small_even_power K 113 (d-2) hKsmall (by decide) (even_sub_two d hde) (hfactor 113 (d-2) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hd2
  have hfEq : f=1 := by
    have h0 := small_power K x (f-1) hKsmall (by omega) (hfactor x (f-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hf
  have hgEq : g=1 := by
    have h0 := small_power K y (g-1) hKsmall (by omega) (hfactor y (g-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hg
  have hhEq : h=1 := by
    have h0 := small_power K z (h-1) hKsmall (by omega) (hfactor z (h-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hh
  have hiEq : i=1 := by
    have h0 := small_power K w (i-1) hKsmall (by omega) (hfactor w (i-1) (by simp [extra]))
    exact Nat.le_antisymm (Nat.sub_eq_zero_iff_le.mp h0) hi

  have hnFinal : n = 347636025*P := by
    have hk1 : K=1 := by simp [K,extra,pp,hbEq,hdEq,hfEq,hgEq,hhEq,hiEq]
    rw [hnEq,hk1,mul_one]
  have hsFinal : sigma 1 n =
      690515917*((x+1)*(y+1)*(z+1)*(w+1)) := by
    rw [hnFinal]
    exact sigma_four_C px py pz pw hx hxy hyz hzw
  have hxodd := px.odd_of_ne_two (by omega)
  have hyodd := py.odd_of_ne_two (by omega)
  have hzodd := pz.odd_of_ne_two (by omega)
  have hwodd := pw.odd_of_ne_two (by omega)
  exact congruence_product px py pz pw hx hxy hyz hzw
    hxodd hyodd hzodd hwodd hnFinal hlim hsFinal h3 hab hE

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 4096 in
theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, hfa⟩
    rcases hfa with _ | ⟨h3, _⟩
    rcases x0 with ⟨p3', e3⟩; rcases x1 with ⟨p5', e5⟩; rcases x2 with ⟨p11', e11⟩
    rcases x3 with ⟨p113', e113⟩
    have hp3 : p3' = 3 := h0.2.1.symm
    have he3 : e3 = 2 := (h0.2.2.2 rfl).symm
    have hp5 : p5' = 5 := h1.2.1.symm
    have he5 : e5 = 2 := (h1.2.2.2 rfl).symm
    have hp11 : p11' = 11 := h2.2.1.symm
    have he11 : 2 ≤ e11 := h2.2.2.1
    have hp113 : p113' = 113 := h3.2.1.symm
    have he113 : 1 ≤ e113 := h3.2.2.1
    subst hp3; subst he3; subst hp5; subst he5; subst hp11; subst hp113
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | _⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩; rcases y3 with ⟨q3, f3⟩; rcases y4 with ⟨q4, f4⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨hq1_lo, _, hq1p, hq1o, hf1,
        hq2_lo, _, hq2p, hq2o, hf2,
        hq3_lo, _, hq3p, hq3o, hf3,
        hq4_lo, _, hq4p, hq4o, hf4, _⟩

      have hq1_min : 165 ≤ q1 := hq1_lo
      have hq2_min : 167 ≤ q2 := by omega
      have hq3_min : 169 ≤ q3 := by omega
      have hq4_min : 171 ≤ q4 := by omega
      have hn_eq : n = 3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 113 ^ e113 *
          (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      have hsig_eq : sigma 1 n = sigma 1 (3 ^ 2) * sigma 1 (5 ^ 2) * sigma 1 (11 ^ e11) *
          sigma 1 (113 ^ e113) *
          (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4)) := by
        dsimp only [n]
        rw [sigma_list _ hprimes hpw]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      let K_slot : ℕ := 11 ^ (e11 - 2) * 113 ^ (e113 - 1)
      let m_s1 : ℕ := B0 * 11 ^ (e11 - 2)
      let m_s4 : ℕ := m_s1 * 113 ^ (e113 - 1)
      let m1 : ℕ := m_s4 * q1 ^ f1
      let m2 : ℕ := m1 * q2 ^ f2
      let m3 : ℕ := m2 * q3 ^ f3
      let m4 : ℕ := m3 * q4 ^ f4
      have hms4_eq : m_s4 = 3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 113 ^ e113 := by
        dsimp [m_s4, m_s1, B0]
        have h11 : 121 * 11 ^ (e11 - 2) = 11 ^ e11 := by
          calc 121 * 11 ^ (e11 - 2) = 11 ^ 2 * 11 ^ (e11 - 2) := by norm_num
            _ = 11 ^ (2 + (e11 - 2)) := (pow_add 11 2 (e11 - 2)).symm
            _ = 11 ^ e11 := by rw [show 2 + (e11 - 2) = e11 by omega]
        have h113 : 113 * 113 ^ (e113 - 1) = 113 ^ e113 := by
          rw [← pow_succ', show e113 - 1 + 1 = e113 by omega]
        calc 3076425 * 11 ^ (e11 - 2) * 113 ^ (e113 - 1)
            = 3 ^ 2 * 5 ^ 2 * (121 * 11 ^ (e11 - 2)) *
                (113 * 113 ^ (e113 - 1)) := by ring
          _ = 3 ^ 2 * 5 ^ 2 * 11 ^ e11 * 113 ^ e113 := by rw [h11, h113]
      have hm4_eq : n = m4 := by
        rw [hn_eq, ← hms4_eq]; dsimp [m4, m3, m2, m1]; ring
      have hK_slot_pos : 0 < K_slot := by positivity
      have hm_s1_pos : 0 < m_s1 := by dsimp [m_s1, B0]; positivity
      have hm_s4_pos : 0 < m_s4 := by dsimp [m_s4]; exact Nat.mul_pos hm_s1_pos (by positivity)
      have hm1_pos : 0 < m1 := Nat.mul_pos hm_s4_pos (Nat.pow_pos hq1p.pos)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
      have hq1_le_pow : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
      have hq2_le_pow : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
      have hq3_le_pow : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
      have hq4_le_pow : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
      have hcov_s1 : Covered m_s1.properDivisors C0 (T0 * 11 ^ (e11 - 2)) :=
        cover_mul_pow (by dsimp [B0]; omega) (by omega) res11 baseCover (by dsimp [T0, C0]; omega) (e11 - 2)
      have hcov_s4 : Covered m_s4.properDivisors C0 (T0 * K_slot) := by
        have hres : Residues m_s1 113 147 := residues_mono (dvd_mul_right B0 _) hm_s1_pos res113
        have hTle : T0 ≤ T0 * 11 ^ (e11 - 2) := Nat.le_mul_of_pos_right T0 (by positivity)
        simpa only [K_slot, mul_assoc] using
          cover_mul_pow hm_s1_pos (by omega) hres hcov_s1 (by dsimp [T0, C0] at hTle ⊢; omega) (e113 - 1)
      have hnd_ms4 : ∀ {q : ℕ}, q.Prime → 165 ≤ q → ¬ q ∣ m_s4 := by
        intro q hqp hqlo
        rw [hms4_eq, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp]
        exact ⟨⟨⟨not_dvd_prime_pow_of_ne hqp (by decide) (by omega),
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩
      -- Step bounds for q1..q4
      have hn_le_lim : n ≤ limit := by dsimp [limit]; omega
      have hq1_step : q1 * (C0 + 1) + C0 ≤ T0 * K_slot + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot) (q := q1) (rem := 4) (mp := 1) (lim := limit)
          (by omega) (by omega) (by dsimp [T0, C0]; omega) (by omega)
        · calc B0 * K_slot * q1 ^ 4
              = m_s4 * (q1 * q1 * q1 * q1) := by dsimp [m_s4, m_s1, K_slot]; ring
            _ ≤ m_s4 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1_le_pow
                  (le_trans (by omega) hq2_le_pow)) (le_trans (by omega) hq3_le_pow))
                  (le_trans (by omega) hq4_le_pow)
            _ = n := by rw [hm4_eq]; dsimp [m4, m3, m2, m1]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq2_step : q2 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1) (q := q2) (rem := 3) (mp := 165) (lim := limit)
        · calc 165 = 1 * 165 := by norm_num
            _ ≤ K_slot * q1 ^ f1 := Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1) * q2 ^ 3
              = m1 * (q2 * q2 * q2) := by dsimp [m1, m_s4, m_s1, K_slot]; ring
            _ ≤ m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul (Nat.mul_le_mul hq2_le_pow (le_trans (by omega) hq3_le_pow))
                  (le_trans (by omega) hq4_le_pow)
            _ = n := by rw [hm4_eq]; dsimp [m4, m3, m2]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq3_step : q3 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1 * q2 ^ f2) (q := q3) (rem := 2) (mp := 27555) (lim := limit)
        · calc 27555 = 1 * 165 * 167 := by norm_num
            _ ≤ K_slot * q1 ^ f1 * q2 ^ f2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2) * q3 ^ 2
              = m2 * (q3 * q3) := by dsimp [m2, m1, m_s4, m_s1, K_slot]; ring
            _ ≤ m2 * (q3 ^ f3 * q4 ^ f4) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq3_le_pow (le_trans (by omega) hq4_le_pow))
            _ = n := by rw [hm4_eq]; dsimp [m4, m3]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq4_step : q4 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) (q := q4) (rem := 1) (mp := 4656795) (lim := limit)
        · calc 4656795 = 1 * 165 * 167 * 169 := by norm_num
            _ ≤ K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)) (le_trans hq3_min hq3_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * q4 ^ 1
              = m3 * q4 := by dsimp [m3, m2, m1, m_s4, m_s1, K_slot]; ring
            _ ≤ m3 * q4 ^ f4 := Nat.mul_le_mul_left _ hq4_le_pow
            _ = n := hm4_eq.symm
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      -- Propagate cover through q1..q4
      have hcov1 : Covered m1.properDivisors C0 (T0 * (K_slot * q1 ^ f1)) := by
        simpa only [mul_assoc] using
          cover_mul_fresh_pow hm_s4_pos hq1p.pos (by dsimp [C0]; omega) (hnd_ms4 hq1p hq1_lo) hcov_s4 hq1_step f1
      have hcov2 : Covered m2.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2)) := by
        have hnd2 : ¬ q2 ∣ m1 := by
          dsimp [m1]; rw [not_dvd_mul_iff hq2p]
          exact ⟨hnd_ms4 hq2p (by omega), not_dvd_prime_pow_of_ne hq2p hq1p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm1_pos hq2p.pos (by dsimp [C0]; omega) hnd2 hcov1 hq2_step f2
      have hcov3 : Covered m3.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3)) := by
        have hnd3 : ¬ q3 ∣ m2 := by
          dsimp [m2, m1]; rw [not_dvd_mul_iff hq3p, not_dvd_mul_iff hq3p]
          exact ⟨⟨hnd_ms4 hq3p (by omega), not_dvd_prime_pow_of_ne hq3p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq3p hq2p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm2_pos hq3p.pos (by dsimp [C0]; omega) hnd3 hcov2 hq3_step f3
      let K_all : ℕ := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
      have hcov4 : Covered n.properDivisors C0 (T0 * K_all) := by
        have hnd4 : ¬ q4 ∣ m3 := by
          dsimp [m3, m2, m1]
          rw [not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p]
          exact ⟨⟨⟨hnd_ms4 hq4p (by omega), not_dvd_prime_pow_of_ne hq4p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq2p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq3p (by omega)⟩
        rw [hm4_eq]
        simpa only [K_all, mul_assoc] using cover_mul_fresh_pow hm3_pos hq4p.pos (by dsimp [C0]; omega) hnd4 hcov3 hq4_step f4

      have hn_B0K : n = B0 * K_all := by
        rw [hm4_eq]; dsimp [m4, m3, m2, m1, m_s4, m_s1, K_all, K_slot]; ring
      have hE_upper : sigma 1 n - 2 * n ≤ T0 * K_all := by
        have hb3 : sigma 1 (3 ^ 2) * 9 ≤ 3 ^ 2 * 13 := by rw [sigma_3_2]; norm_num
        have hb5 : sigma 1 (5 ^ 2) * 25 ≤ 5 ^ 2 * 31 := by rw [sigma_5_2]; norm_num
        have hb11 : sigma 1 (11 ^ e11) * 10 ≤ 11 ^ e11 * 11 :=
          sigma_bound 11 e11 11 (by decide) (by omega) (by omega)
        have hb113 : sigma 1 (113 ^ e113) * 112 ≤ 113 ^ e113 * 113 :=
          sigma_bound 113 e113 113 (by decide) (by omega) (by omega)
        have hbq1 : sigma 1 (q1 ^ f1) * (165 - 1) ≤ q1 ^ f1 * 165 :=
          sigma_bound q1 f1 165 hq1p (by omega) hq1_min
        have hbq2 : sigma 1 (q2 ^ f2) * (167 - 1) ≤ q2 ^ f2 * 167 :=
          sigma_bound q2 f2 167 hq2p (by omega) hq2_min
        have hbq3 : sigma 1 (q3 ^ f3) * (169 - 1) ≤ q3 ^ f3 * 169 :=
          sigma_bound q3 f3 169 hq3p (by omega) hq3_min
        have hbq4 : sigma 1 (q4 ^ f4) * (171 - 1) ≤ q4 ^ f4 * 171 :=
          sigma_bound q4 f4 171 hq4p (by omega) hq4_min
        have hball := bound_mul (bound_mul (bound_mul hb3 hb5) (bound_mul hb11 hb113))
          (bound_mul (bound_mul hbq1 hbq2) (bound_mul hbq3 hbq4))
        have hsig_re : sigma 1 (3 ^ 2) * sigma 1 (5 ^ 2) *
            (sigma 1 (11 ^ e11) * sigma 1 (113 ^ e113)) *
            (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * (sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4))) = sigma 1 n := by
          rw [hsig_eq]; ring
        have hn_re : 3 ^ 2 * 5 ^ 2 * (11 ^ e11 * 113 ^ e113) *
            (q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * q4 ^ f4)) = n := by
          rw [hn_eq]; ring
        rw [hsig_re, hn_re] at hball
        have hcoeff : B0 * 398895746296905 ≤ (2 * B0 + T0) * 195934394880000 := by dsimp [B0, T0]; norm_num
        have hsig_le : sigma 1 n * 195934394880000 ≤ (2 * B0 + T0) * K_all * 195934394880000 := by
          calc sigma 1 n * 195934394880000
              = sigma 1 n * (9 * 25 * (10 * 112) * ((165 - 1) * (167 - 1) * ((169 - 1) * (171 - 1)))) := by norm_num
            _ ≤ n * (13 * 31 * (11 * 113) * (165 * 167 * (169 * 171))) := hball
            _ = B0 * 398895746296905 * K_all := by rw [hn_B0K]; ring
            _ ≤ (2 * B0 + T0) * 195934394880000 * K_all := Nat.mul_le_mul_right K_all hcoeff
            _ = (2 * B0 + T0) * K_all * 195934394880000 := by ring
        have hsig_le' : sigma 1 n ≤ (2 * B0 + T0) * K_all := Nat.le_of_mul_le_mul_right hsig_le (by omega)
        have hsig_le'' : sigma 1 n ≤ T0 * K_all + 2*n := by
          rw [show (2 * B0 + T0) * K_all = T0 * K_all + 2*n by rw [hn_B0K]; ring] at hsig_le'
          exact hsig_le'
        exact Nat.sub_le_of_le_add hsig_le''
      have habund : 2*n < sigma 1 n := by
        simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hweird.1
      by_cases hE_big : C0 ≤ sigma 1 n - 2*n
      · exact hweird.2 (pp_of_sum hweird.1 (hcov4 (sigma 1 n - 2*n) hE_big hE_upper))
      · by_cases hE : sigma 1 n-2*n=2 ∨ sigma 1 n-2*n=7 ∨ sigma 1 n-2*n=22
        · exact small_contra e11 e113 q1 q2 q3 q4 f1 f2 f3 f4
            he11 he113 hq1_lo hq2_lo hq3_lo hq4_lo hf1 hf2 hf3 hf4
            hq1p hq2p hq3p hq4p hprimes hpw hn_le_lim habund hE hprim
        · apply hweird.2
          apply pp_of_sum hweird.1
          obtain ⟨t,ht,hs⟩ := smallSeed (x := sigma 1 n-2*n) (Nat.lt_of_not_ge hE_big)
            (fun h => hE (Or.inl h)) (fun h => hE (Or.inr (Or.inl h))) (fun h => hE (Or.inr (Or.inr h)))
          have hK_all_pos : 0 < K_all :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK_slot_pos
              (Nat.pow_pos hq1p.pos)) (Nat.pow_pos hq2p.pos))
              (Nat.pow_pos hq3p.pos)) (Nat.pow_pos hq4p.pos)
          have hnPos : 0 < n := by rw [hn_B0K]; exact Nat.mul_pos (by decide) hK_all_pos
          have hdvd : B0 ∣ n := by rw [hn_B0K]; exact dvd_mul_right _ _
          exact ⟨t,ht.trans (properDivisors_mono hdvd hnPos),hs⟩
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470Even113

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1.H2 :=
  OMA.Erdos470Even113.solve
