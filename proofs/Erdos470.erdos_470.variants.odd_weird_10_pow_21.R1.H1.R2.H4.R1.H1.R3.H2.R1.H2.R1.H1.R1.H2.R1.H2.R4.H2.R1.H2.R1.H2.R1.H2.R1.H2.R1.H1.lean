import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

namespace OMA.Erdos470Batch2Leaf19

open Finset ArithmeticFunction

private noncomputable def factorRatio (n p : ℕ) : ℚ :=
  (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p

private noncomputable def ratLim (q : ℕ) : ℚ :=
  (q : ℚ) / ((q : ℚ) - 1)

private lemma abundancyIndex_eq_prod {n : ℕ} (hn : n ≠ 0) :
    n.abundancyIndex = ∏ p ∈ n.primeFactors, factorRatio n p := by
  have hsigma :=
    ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul (k := 1) hn
  rw [ArithmeticFunction.sigma_one_apply] at hsigma
  simp only [mul_one] at hsigma
  have hpow := Nat.prod_primeFactors_pow_factorization hn
  rw [Nat.abundancyIndex, hsigma]
  conv_lhs =>
    arg 2
    rw [hpow]
  simp only [factorRatio, Nat.cast_prod, Nat.cast_sum, Nat.cast_pow, ← Finset.prod_div_distrib]

private lemma factorRatio_nonneg (n p : ℕ) : 0 ≤ factorRatio n p := by
  unfold factorRatio
  positivity

private lemma factorRatio_le {n p q : ℕ} (hq : 1 < q) (hqp : q ≤ p) :
    factorRatio n p ≤ ratLim q := by
  unfold factorRatio ratLim
  have hq' : (1 : ℚ) < q := by exact_mod_cast hq
  have hp' : (1 : ℚ) < p := by exact_mod_cast (hq.trans_le hqp)
  have hqp' : (q : ℚ) ≤ p := by exact_mod_cast hqp
  have hq1 : (0 : ℚ) < q - 1 := sub_pos.mpr hq'
  have hp1 : (0 : ℚ) < p - 1 := sub_pos.mpr hp'
  have hpow : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by positivity
  calc
    (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) / (p : ℚ) ^ n.factorization p
      ≤ (p : ℚ) / ((p : ℚ) - 1) := by
        rw [div_le_div_iff₀ hpow hp1, geom_sum_mul, pow_succ]
        linarith
    _ ≤ (q : ℚ) / ((q : ℚ) - 1) := by
        rw [div_le_div_iff₀ hp1 hq1]
        linarith

private lemma factorRatio_le_of_le {n p e : ℕ} (hp : 1 < p) (he : n.factorization p ≤ e) :
    factorRatio n p ≤ (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) / (p : ℚ) ^ e := by
  unfold factorRatio
  have hp' : (1 : ℚ) < p := by exact_mod_cast hp
  have hp1 : (0 : ℚ) < p - 1 := sub_pos.mpr hp'
  have ha : (0 : ℚ) < (p : ℚ) ^ n.factorization p := by positivity
  have hb : (0 : ℚ) < (p : ℚ) ^ e := by positivity
  rw [div_le_div_iff₀ ha hb]
  have h1 : (∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) =
      (p : ℚ) ^ (n.factorization p + 1) - 1 := geom_sum_mul (p : ℚ) (n.factorization p + 1)
  have h2 : (∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) =
      (p : ℚ) ^ (e + 1) - 1 := geom_sum_mul (p : ℚ) (e + 1)
  have hpow : (p : ℚ) ^ n.factorization p ≤ (p : ℚ) ^ e := pow_le_pow_right₀ hp'.le he
  have hmul : ((∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) * (p : ℚ) ^ e) * ((p : ℚ) - 1) ≤
      ((∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * (p : ℚ) ^ n.factorization p) * ((p : ℚ) - 1) := by
    have eL : ((∑ i ∈ Finset.range (n.factorization p + 1), (p : ℚ) ^ i) * (p : ℚ) ^ e) * ((p : ℚ) - 1) =
        ((p : ℚ) ^ (n.factorization p + 1) - 1) * (p : ℚ) ^ e := by
      rw [← h1]; ring
    have eR : ((∑ i ∈ Finset.range (e + 1), (p : ℚ) ^ i) * (p : ℚ) ^ n.factorization p) * ((p : ℚ) - 1) =
        ((p : ℚ) ^ (e + 1) - 1) * (p : ℚ) ^ n.factorization p := by
      rw [← h2]; ring
    rw [eL, eR, sub_mul, sub_mul, one_mul, one_mul, ← pow_add, ← pow_add,
      show n.factorization p + 1 + e = e + 1 + n.factorization p by omega]
    linarith
  exact le_of_mul_le_mul_right hmul hp1

private lemma prime_ge_of_gt {a b p : ℕ} (hp : p.Prime) (ha : a < p)
    (hb : ∀ x ∈ Finset.Ioo a b, ¬ x.Prime) : b ≤ p := by
  by_contra! h
  exact hb p (Finset.mem_Ioo.mpr ⟨ha, h⟩) hp

private lemma prime_mod3_ge_of_gt {a b r p : ℕ} (hp : p.Prime) (hr : p % 3 = r) (ha : a < p)
    (hb : ∀ x ∈ Finset.Ioo a b, ¬ (x.Prime ∧ x % 3 = r)) : b ≤ p := by
  by_contra! h
  exact hb p (Finset.mem_Ioo.mpr ⟨ha, h⟩) ⟨hp, hr⟩

private lemma step_gt {a b : ℕ} {t : List ℕ} (h : (a :: b :: t).Pairwise (· < ·)) :
    a < b ∧ (b :: t).Pairwise (· < ·) := by
  rw [List.pairwise_cons] at h
  exact ⟨h.1 b (by simp), h.2⟩

private lemma step_mul {n p q : ℕ} {rhs bnd : ℚ} (hq : 1 < q) (hqp : q ≤ p)
    (h : 0 ≤ rhs ∧ rhs ≤ bnd) :
    0 ≤ factorRatio n p * rhs ∧ factorRatio n p * rhs ≤ ratLim q * bnd := by
  have hp : 0 ≤ factorRatio n p := factorRatio_nonneg n p
  have hle : factorRatio n p ≤ ratLim q := factorRatio_le hq hqp
  exact ⟨mul_nonneg hp h.1, mul_le_mul hle h.2 h.1 (hp.trans hle)⟩

private lemma list_eq_seven {α : Type*} :
    ∀ {L : List α}, L.length = 7 →
      ∃ p0 p1 p2 p3 p4 p5 p6, L = [p0, p1, p2, p3, p4, p5, p6]
  | [p0, p1, p2, p3, p4, p5, p6], _ => ⟨p0, p1, p2, p3, p4, p5, p6, rfl⟩
  | [], h => by simp only [List.length_nil] at h; omega
  | [_], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | [_, _, _, _, _, _], h => by simp only [List.length_cons, List.length_nil] at h; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, h => by simp only [List.length_cons] at h; omega

private lemma three_dvd_sigma_prime_pow_odd {p k : ℕ} (hp : p.Prime) (hm : p % 3 = 2) :
    3 ∣ sigma 1 (p ^ (2 * k + 1)) := by
  rw [sigma_one_apply_prime_pow hp]
  induction k with
  | zero =>
    simp only [mul_zero, zero_add, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
    omega
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 + 1 = (2 * k + 1 + 1) + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have hpair : p ^ (2 * k + 2) + p ^ (2 * k + 3) = p ^ (2 * k + 2) * (1 + p) := by
      rw [pow_succ]; ring
    have h3p : 3 ∣ 1 + p := by omega
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, add_assoc, hpair]
    exact dvd_add ih (dvd_mul_of_dvd_right h3p _)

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
    ∃ t ⊆ m.properDivisors, (∀ a ∈ t, ¬ p ∣ a) ∧ ∑ a ∈ t, a = d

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

private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 1) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hp_exp : p * (C + 1) = p * C + p := by ring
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

private def B0 : ℕ := 63825
private def C0 : ℕ := 60
private def T0 : ℕ := 49203

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma baseCover : Covered B0.properDivisors C0 T0 := by
  have h : checkDivSet [(3, 1), (5, 2), (23, 1), (37, 1)] B0 9 C0 49263 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma res5 : Residues B0 5 27 :=
  checkResidues_sound (ds := [1, 3, 23]) (by decide +kernel)

private lemma res23 : Residues B0 23 82 :=
  checkResidues_sound (ds := [1, 3, 5, 15, 25, 37]) (by decide +kernel)

private lemma res37 : Residues B0 37 96 :=
  checkResidues_sound (ds := [1, 3, 5, 15, 23, 25, 69]) (by decide +kernel)

private lemma small_mod12_covered {x : ℕ} (hmod : x % 12 = 6) (hlt : x < 60) :
    ∃ t ⊆ B0.properDivisors, ∑ d ∈ t, d = x := by
  have hcases : x = 6 ∨ x = 18 ∨ x = 30 ∨ x = 42 ∨ x = 54 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl
  · refine ⟨{1, 5}, ?_, by decide⟩
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr (by dsimp [B0]; decide)
  · refine ⟨{3, 15}, ?_, by decide⟩
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr (by dsimp [B0]; decide)
  · refine ⟨{5, 25}, ?_, by decide⟩
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr (by dsimp [B0]; decide)
  · refine ⟨{5, 37}, ?_, by decide⟩
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl <;> exact Nat.mem_properDivisors.mpr (by dsimp [B0]; decide)
  · refine ⟨{1, 5, 23, 25}, ?_, by decide⟩
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl <;> exact Nat.mem_properDivisors.mpr (by dsimp [B0]; decide)

private lemma prod_list_le_bounds {n : ℕ} :
    ∀ (L bs : List ℕ), L.length = bs.length →
      (∀ b ∈ bs, 1 < b) →
      List.Forall₂ (· ≤ ·) bs L →
      0 ≤ (L.map (factorRatio n)).prod ∧
        (L.map (factorRatio n)).prod ≤ (bs.map ratLim).prod
  | [], [], _, _, _ => by simp
  | p :: ps, b :: bs, hlen, hb, hle => by
    simp only [List.map_cons, List.prod_cons]
    have hle' := List.forall₂_cons.mp hle
    have ih := prod_list_le_bounds (n := n) ps bs (by simp at hlen; exact hlen)
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hle'.2
    exact step_mul (hb b (by simp)) hle'.1 ih

private lemma sorted_mod3_1_bounds :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime ∧ 37 ≤ p ∧ p % 3 = 1) →
      L.length ≤ 7 →
      List.Forall₂ (· ≤ ·) ([37, 43, 61, 67, 73, 79, 97].take L.length) L := by
  intro L hpw hm hlen
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | _⟩⟩⟩⟩⟩⟩⟩
  · simp
  · have h0 := hm a0 (by simp)
    exact .cons h0.2.1 .nil
  · obtain ⟨h01, _⟩ := step_gt hpw
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp)
    have b1 : 43 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 37 < a1) (by decide)
    exact .cons h0.2.1 (.cons b1 .nil)
  · obtain ⟨h01, t1⟩ := step_gt hpw; obtain ⟨h12, _⟩ := step_gt t1
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp); have h2 := hm a2 (by simp)
    have b1 : 43 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 37 < a1) (by decide)
    have b2 : 61 ≤ a2 := prime_mod3_ge_of_gt h2.1 h2.2.2 (by omega : 43 < a2) (by decide)
    exact .cons h0.2.1 (.cons b1 (.cons b2 .nil))
  · obtain ⟨h01, t1⟩ := step_gt hpw; obtain ⟨h12, t2⟩ := step_gt t1; obtain ⟨h23, _⟩ := step_gt t2
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp); have h2 := hm a2 (by simp); have h3 := hm a3 (by simp)
    have b1 : 43 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 37 < a1) (by decide)
    have b2 : 61 ≤ a2 := prime_mod3_ge_of_gt h2.1 h2.2.2 (by omega : 43 < a2) (by decide)
    have b3 : 67 ≤ a3 := prime_mod3_ge_of_gt h3.1 h3.2.2 (by omega : 61 < a3) (by decide)
    exact .cons h0.2.1 (.cons b1 (.cons b2 (.cons b3 .nil)))
  · obtain ⟨h01, t1⟩ := step_gt hpw; obtain ⟨h12, t2⟩ := step_gt t1; obtain ⟨h23, t3⟩ := step_gt t2; obtain ⟨h34, _⟩ := step_gt t3
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp); have h2 := hm a2 (by simp); have h3 := hm a3 (by simp); have h4 := hm a4 (by simp)
    have b1 : 43 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 37 < a1) (by decide)
    have b2 : 61 ≤ a2 := prime_mod3_ge_of_gt h2.1 h2.2.2 (by omega : 43 < a2) (by decide)
    have b3 : 67 ≤ a3 := prime_mod3_ge_of_gt h3.1 h3.2.2 (by omega : 61 < a3) (by decide)
    have b4 : 73 ≤ a4 := prime_mod3_ge_of_gt h4.1 h4.2.2 (by omega : 67 < a4) (by decide)
    exact .cons h0.2.1 (.cons b1 (.cons b2 (.cons b3 (.cons b4 .nil))))
  · obtain ⟨h01, t1⟩ := step_gt hpw; obtain ⟨h12, t2⟩ := step_gt t1; obtain ⟨h23, t3⟩ := step_gt t2
    obtain ⟨h34, t4⟩ := step_gt t3; obtain ⟨h45, _⟩ := step_gt t4
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp); have h2 := hm a2 (by simp)
    have h3 := hm a3 (by simp); have h4 := hm a4 (by simp); have h5 := hm a5 (by simp)
    have b1 : 43 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 37 < a1) (by decide)
    have b2 : 61 ≤ a2 := prime_mod3_ge_of_gt h2.1 h2.2.2 (by omega : 43 < a2) (by decide)
    have b3 : 67 ≤ a3 := prime_mod3_ge_of_gt h3.1 h3.2.2 (by omega : 61 < a3) (by decide)
    have b4 : 73 ≤ a4 := prime_mod3_ge_of_gt h4.1 h4.2.2 (by omega : 67 < a4) (by decide)
    have b5 : 79 ≤ a5 := prime_mod3_ge_of_gt h5.1 h5.2.2 (by omega : 73 < a5) (by decide)
    exact .cons h0.2.1 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 .nil)))))
  · obtain ⟨h01, t1⟩ := step_gt hpw; obtain ⟨h12, t2⟩ := step_gt t1; obtain ⟨h23, t3⟩ := step_gt t2
    obtain ⟨h34, t4⟩ := step_gt t3; obtain ⟨h45, t5⟩ := step_gt t4; obtain ⟨h56, _⟩ := step_gt t5
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp); have h2 := hm a2 (by simp)
    have h3 := hm a3 (by simp); have h4 := hm a4 (by simp); have h5 := hm a5 (by simp); have h6 := hm a6 (by simp)
    have b1 : 43 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 37 < a1) (by decide)
    have b2 : 61 ≤ a2 := prime_mod3_ge_of_gt h2.1 h2.2.2 (by omega : 43 < a2) (by decide)
    have b3 : 67 ≤ a3 := prime_mod3_ge_of_gt h3.1 h3.2.2 (by omega : 61 < a3) (by decide)
    have b4 : 73 ≤ a4 := prime_mod3_ge_of_gt h4.1 h4.2.2 (by omega : 67 < a4) (by decide)
    have b5 : 79 ≤ a5 := prime_mod3_ge_of_gt h5.1 h5.2.2 (by omega : 73 < a5) (by decide)
    have b6 : 97 ≤ a6 := prime_mod3_ge_of_gt h6.1 h6.2.2 (by omega : 79 < a6) (by decide)
    exact .cons h0.2.1 (.cons b1 (.cons b2 (.cons b3 (.cons b4 (.cons b5 (.cons b6 .nil))))))
  · simp at hlen; omega

private lemma sorted_mod3_2_bounds :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) →
      (∀ p ∈ L, p.Prime ∧ 37 ≤ p ∧ p % 3 = 2) →
      L.length ≤ 2 →
      List.Forall₂ (· ≤ ·) ([41, 47].take L.length) L := by
  intro L hpw hm hlen
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | _⟩⟩
  · simp
  · have h0 := hm a0 (by simp)
    have b0 : 41 ≤ a0 := prime_mod3_ge_of_gt h0.1 h0.2.2 (by omega : 36 < a0) (by decide)
    exact .cons b0 .nil
  · obtain ⟨h01, _⟩ := step_gt hpw
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp)
    have b0 : 41 ≤ a0 := prime_mod3_ge_of_gt h0.1 h0.2.2 (by omega : 36 < a0) (by decide)
    have b1 : 47 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 41 < a1) (by decide)
    exact .cons b0 (.cons b1 .nil)
  · simp at hlen

private lemma sorted_mod3_2_prod_ge2 {L : List ℕ} (hpw : L.Pairwise (· < ·))
    (hm : ∀ p ∈ L, p.Prime ∧ 37 ≤ p ∧ p % 3 = 2) (hlen : 2 ≤ L.length) :
    41 * 47 ≤ L.prod := by
  rcases L with _ | ⟨a0, _ | ⟨a1, rest⟩⟩
  · simp at hlen
  · simp at hlen
  · obtain ⟨h01, _⟩ := step_gt hpw
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp)
    have b0 : 41 ≤ a0 := prime_mod3_ge_of_gt h0.1 h0.2.2 (by omega : 36 < a0) (by decide)
    have b1 : 47 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 41 < a1) (by decide)
    have hrest : 1 ≤ rest.prod := List.prod_pos (fun x hx => (hm x (by simp [hx])).1.pos)
    simp only [List.prod_cons]
    calc 41 * 47 = 41 * (47 * 1) := by ring
      _ ≤ a0 * (a1 * rest.prod) := Nat.mul_le_mul b0 (Nat.mul_le_mul b1 hrest)

private lemma sorted_mod3_2_prod_ge3 {L : List ℕ} (hpw : L.Pairwise (· < ·))
    (hm : ∀ p ∈ L, p.Prime ∧ 37 ≤ p ∧ p % 3 = 2) (hlen : 3 ≤ L.length) :
    41 * 47 * 53 ≤ L.prod := by
  rcases L with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen
  · simp at hlen
  · obtain ⟨h01, t1⟩ := step_gt hpw; obtain ⟨h12, _⟩ := step_gt t1
    have h0 := hm a0 (by simp); have h1 := hm a1 (by simp); have h2 := hm a2 (by simp)
    have b0 : 41 ≤ a0 := prime_mod3_ge_of_gt h0.1 h0.2.2 (by omega : 36 < a0) (by decide)
    have b1 : 47 ≤ a1 := prime_mod3_ge_of_gt h1.1 h1.2.2 (by omega : 41 < a1) (by decide)
    have b2 : 53 ≤ a2 := prime_mod3_ge_of_gt h2.1 h2.2.2 (by omega : 47 < a2) (by decide)
    have hrest : 1 ≤ rest.prod := List.prod_pos (fun x hx => (hm x (by simp [hx])).1.pos)
    simp only [List.prod_cons]
    calc 41 * 47 * 53 = 41 * (47 * (53 * 1)) := by ring
      _ ≤ a0 * (a1 * (a2 * rest.prod)) := Nat.mul_le_mul b0 (Nat.mul_le_mul b1 (Nat.mul_le_mul b2 hrest))

private lemma sub_two_mul_mod12 {n s : ℕ} (h12 : 12 ∣ s) (h3 : 3 ∣ n) (ho : Odd n)
    (hgt : 2 * n < s) : (s - 2 * n) % 12 = 6 := by
  rcases h12 with ⟨w, hw⟩
  rcases h3 with ⟨u, hu⟩
  rcases ho with ⟨v, hv⟩
  omega

private lemma nat_sub_le_of_le_add {a b c : ℕ} (h : a ≤ b + c) : a - b ≤ c := by omega

private lemma three_dvd_sigma_step {n p1 p2 p3 p4 p5 p6 : ℕ}
    (hn : n < 10 ^ 21) (hn0 : n ≠ 0) (hab2 : 2 < n.abundancyIndex)
    (h3mem : 3 ∈ n.primeFactors) (h5mem : 5 ∈ n.primeFactors) (h23mem : 23 ∈ n.primeFactors)
    (h5mem' : 5 ∈ n.primeFactors.erase 3) (h23mem' : 23 ∈ (n.primeFactors.erase 3).erase 5)
    (hf3 : n.factorization 3 = 1) (hf5_lo : 2 ≤ n.factorization 5)
    (hf5_hi : n.factorization 5 ≤ 5) (hf23_lo : 1 ≤ n.factorization 23)
    (hr3 : factorRatio n 3 = 4 / 3)
    (hSmem : ∀ p ∈ ((n.primeFactors.erase 3).erase 5).erase 23, p.Prime ∧ 37 ≤ p)
    (hScard : (((n.primeFactors.erase 3).erase 5).erase 23).card = 7)
    (hL : (((n.primeFactors.erase 3).erase 5).erase 23).sort (· ≤ ·) = [37, p1, p2, p3, p4, p5, p6])
    (q1 : 41 ≤ p1) (q2 : 43 ≤ p2) (q3 : 47 ≤ p3) (q4 : 53 ≤ p4) (q5 : 59 ≤ p5) (q6 : 61 ≤ p6) :
    3 ∣ sigma 1 n := by
  let S := ((n.primeFactors.erase 3).erase 5).erase 23
  let L := S.sort (· ≤ ·)
  by_contra hnot3
  have hσ_prod : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have heven : ∀ p ∈ n.primeFactors, p % 3 = 2 → n.factorization p % 2 = 0 := by
    intro p hp hm
    by_contra hodd_e
    have hk : ∃ k, n.factorization p = 2 * k + 1 := ⟨n.factorization p / 2, by omega⟩
    obtain ⟨k, hk⟩ := hk
    have hd1 : 3 ∣ sigma 1 (p ^ n.factorization p) := by
      rw [hk]
      exact three_dvd_sigma_prime_pow_odd (Nat.prime_of_mem_primeFactors hp) hm
    have hd2 : sigma 1 (p ^ n.factorization p) ∣ sigma 1 n := by
      rw [hσ_prod]
      exact Finset.dvd_prod_of_mem _ hp
    exact hnot3 (hd1.trans hd2)
  have hf5_even : n.factorization 5 % 2 = 0 := heven 5 h5mem (by decide)
  have hf23_even : n.factorization 23 % 2 = 0 := heven 23 h23mem (by decide)
  have hf23_ge2 : 2 ≤ n.factorization 23 := by omega
  let S2 := S.filter (fun p => p % 3 = 2)
  let S1 := S.filter (fun p => p % 3 = 1)
  have hS_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2; omega
  have hS_union : S1 ∪ S2 = S := by
    ext p
    simp only [S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hp
      have ⟨hpp, hp37⟩ := hSmem p hp
      have hnd3 : p % 3 ≠ 0 := by
        intro h0
        have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hpp).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      rcases (by omega : p % 3 = 1 ∨ p % 3 = 2) with h1 | h2
      · exact Or.inl ⟨hp, h1⟩
      · exact Or.inr ⟨hp, h2⟩
  have hcard_split : S1.card + S2.card = 7 := by
    rw [← Finset.card_union_of_disjoint hS_disj, hS_union, hScard]
  let L1 := S1.sort (· ≤ ·)
  let L2 := S2.sort (· ≤ ·)
  have hL1_pw : L1.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S1)
  have hL2_pw : L2.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S2)
  have hL1_m : ∀ p ∈ L1, p.Prime ∧ 37 ≤ p ∧ p % 3 = 1 := by
    intro p hp
    have hmem : p ∈ S1 := by simpa [L1] using hp
    have ⟨hpS, hmod⟩ := Finset.mem_filter.mp hmem
    exact ⟨(hSmem p hpS).1, (hSmem p hpS).2, hmod⟩
  have hL2_m : ∀ p ∈ L2, p.Prime ∧ 37 ≤ p ∧ p % 3 = 2 := by
    intro p hp
    have hmem : p ∈ S2 := by simpa [L2] using hp
    have ⟨hpS, hmod⟩ := Finset.mem_filter.mp hmem
    exact ⟨(hSmem p hpS).1, (hSmem p hpS).2, hmod⟩
  have hprod_S_ge : 37 * 41 * 43 * 47 * 53 * 59 * 61 ≤ ∏ p ∈ S, p := by
    have hEq : ∏ p ∈ S, p = L.prod := by
      have h1 : ∏ p ∈ S, id p = (L.map id).prod := by
        rw [← List.prod_toFinset id (Finset.sort_nodup _ _), Finset.sort_toFinset]
      simpa using h1
    have hL' : L = [37, p1, p2, p3, p4, p5, p6] := hL
    rw [hEq, hL']
    simp only [List.prod_cons, List.prod_nil, mul_one]
    have : 37 * (41 * (43 * (47 * (53 * (59 * 61))))) ≤ 37 * (p1 * (p2 * (p3 * (p4 * (p5 * p6))))) := by
      gcongr
    linarith
  have hS_split_dvd : 3 * 5 ^ n.factorization 5 * 23 ^ 2 * (∏ p ∈ S, p) * (∏ p ∈ S2, p) ≤ n := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
      rw [Finsupp.prod, Nat.support_factorization]
    have hfac' : n = 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (23 ^ n.factorization 23 *
        ∏ p ∈ S, p ^ n.factorization p)) := by
      conv_lhs =>
        rw [hfac, ← Finset.insert_erase h3mem, Finset.prod_insert (Finset.notMem_erase 3 _),
          ← Finset.insert_erase h5mem', Finset.prod_insert (Finset.notMem_erase 5 _),
          ← Finset.insert_erase h23mem', Finset.prod_insert (Finset.notMem_erase 23 _)]
    have hS_pow : (∏ p ∈ S, p) * (∏ p ∈ S2, p) ≤ ∏ p ∈ S, p ^ n.factorization p := by
      rw [← hS_union, Finset.prod_union hS_disj, Finset.prod_union hS_disj]
      have h1 : ∏ p ∈ S1, p ≤ ∏ p ∈ S1, p ^ n.factorization p := by
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpS := (Finset.mem_filter.mp hp).1
        have hpf : p ∈ n.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS))
        have hpos : 1 ≤ n.factorization p :=
          (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)
        exact Nat.le_self_pow (by omega) p
      have h2 : (∏ p ∈ S2, p) * (∏ p ∈ S2, p) ≤ ∏ p ∈ S2, p ^ n.factorization p := by
        rw [← Finset.prod_mul_distrib]
        apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have ⟨hpS, hmod⟩ := Finset.mem_filter.mp hp
        have hpf : p ∈ n.primeFactors :=
          Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hpS))
        have hpos : 1 ≤ n.factorization p :=
          (Nat.prime_of_mem_primeFactors hpf).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpf)
        have hev := heven p hpf hmod
        have hge2 : 2 ≤ n.factorization p := by omega
        calc p * p = p ^ 2 := by ring
          _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hpf).pos hge2
      calc (∏ p ∈ S1, p) * (∏ p ∈ S2, p) * (∏ p ∈ S2, p)
          = (∏ p ∈ S1, p) * ((∏ p ∈ S2, p) * (∏ p ∈ S2, p)) := by ring
        _ ≤ (∏ p ∈ S1, p ^ n.factorization p) * (∏ p ∈ S2, p ^ n.factorization p) :=
            Nat.mul_le_mul h1 h2
    have h23_le : 23 ^ 2 ≤ 23 ^ n.factorization 23 := Nat.pow_le_pow_right (by decide) hf23_ge2
    conv_rhs => rw [hfac', hf3, pow_one]
    calc 3 * 5 ^ n.factorization 5 * 23 ^ 2 * (∏ p ∈ S, p) * (∏ p ∈ S2, p)
        = 3 * (5 ^ n.factorization 5 * (23 ^ 2 * ((∏ p ∈ S, p) * (∏ p ∈ S2, p)))) := by ring
      _ ≤ 3 * (5 ^ n.factorization 5 * (23 ^ n.factorization 23 * ∏ p ∈ S, p ^ n.factorization p)) :=
          Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ (Nat.mul_le_mul h23_le hS_pow))
  have hL2_prod_eq : ∏ p ∈ S2, p = L2.prod := by
    have h1 : ∏ p ∈ S2, id p = (L2.map id).prod := by
      rw [← List.prod_toFinset id (Finset.sort_nodup _ _), Finset.sort_toFinset]
    simpa using h1
  have hS_ab_split : (∏ p ∈ S, factorRatio n p) =
      (L1.map (factorRatio n)).prod * (L2.map (factorRatio n)).prod := by
    rw [← hS_union, Finset.prod_union hS_disj]
    congr 1
    · rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
    · rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hS_ab_eq : n.abundancyIndex =
      factorRatio n 3 * (factorRatio n 5 * (factorRatio n 23 * (∏ p ∈ S, factorRatio n p))) := by
    rw [abundancyIndex_eq_prod hn0, ← Finset.insert_erase h3mem,
      Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors),
      ← Finset.insert_erase h5mem',
      Finset.prod_insert (Finset.notMem_erase 5 _),
      ← Finset.insert_erase h23mem',
      Finset.prod_insert (Finset.notMem_erase 23 _)]
  have hf5_cases : n.factorization 5 = 2 ∨ n.factorization 5 = 4 := by omega
  rcases hf5_cases with hf5_2 | hf5_4
  · by_cases hS2_big : 3 ≤ S2.card
    · have hL2_ge : 41 * 47 * 53 ≤ ∏ p ∈ S2, p := by
        rw [hL2_prod_eq]
        exact sorted_mod3_2_prod_ge3 hL2_pw hL2_m (by rw [Finset.length_sort]; exact hS2_big)
      rw [hf5_2] at hS_split_dvd
      have hbig : 10 ^ 21 ≤ 3 * 5 ^ 2 * 23 ^ 2 * (37 * 41 * 43 * 47 * 53 * 59 * 61) * (41 * 47 * 53) := by
        decide
      have hle_n : 3 * 5 ^ 2 * 23 ^ 2 * (37 * 41 * 43 * 47 * 53 * 59 * 61) * (41 * 47 * 53) ≤ n :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hprod_S_ge) hL2_ge).trans hS_split_dvd
      exact absurd (hbig.trans hle_n) (not_le.mpr hn)
    · have hS2_le : S2.card ≤ 2 := by omega
      have hL1_len : L1.length = 7 - S2.card := by rw [Finset.length_sort]; omega
      have hL2_len : L2.length = S2.card := Finset.length_sort _
      have hL1_le : L1.length ≤ 7 := by omega
      have hL2_le : L2.length ≤ 2 := by omega
      have hb1 := prod_list_le_bounds (n := n) L1 ([37, 43, 61, 67, 73, 79, 97].take L1.length)
        (by rw [List.length_take]; simp only [List.length_cons, List.length_nil]; exact (Nat.min_eq_left hL1_le).symm)
        (fun b hb => by
          have := List.mem_of_mem_take hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (sorted_mod3_1_bounds hL1_pw hL1_m hL1_le)
      have hb2 := prod_list_le_bounds (n := n) L2 ([41, 47].take L2.length)
        (by rw [List.length_take]; simp only [List.length_cons, List.length_nil]; exact (Nat.min_eq_left hL2_le).symm)
        (fun b hb => by
          have := List.mem_of_mem_take hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl <;> decide)
        (sorted_mod3_2_bounds hL2_pw hL2_m hL2_le)
      have hr5_2 : factorRatio n 5 = 31 / 25 := by
        unfold factorRatio; rw [hf5_2]; norm_num [Finset.sum_range_succ]
      have hr23_le : factorRatio n 23 ≤ ratLim 23 := factorRatio_le (by decide) le_rfl
      have hprod_bound : (∏ p ∈ S, factorRatio n p) ≤
          (([37, 43, 61, 67, 73, 79, 97].take (7 - S2.card)).map ratLim).prod *
          (([41, 47].take S2.card).map ratLim).prod := by
        rw [hS_ab_split, ← hL1_len, ← hL2_len]
        exact mul_le_mul hb1.2 hb2.2 hb2.1 (hb1.1.trans hb1.2)
      have hprod_nonneg : 0 ≤ ∏ p ∈ S, factorRatio n p := by
        rw [hS_ab_split]; exact mul_nonneg hb1.1 hb2.1
      have hub : n.abundancyIndex ≤ (4 : ℚ) / 3 * (31 / 25 * (ratLim 23 *
          ((([37, 43, 61, 67, 73, 79, 97].take (7 - S2.card)).map ratLim).prod *
          (([41, 47].take S2.card).map ratLim).prod))) := by
        rw [hS_ab_eq, hr3, hr5_2]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
        exact mul_le_mul hr23_le hprod_bound hprod_nonneg (by norm_num [ratLim])
      have hlt2 : (4 : ℚ) / 3 * (31 / 25 * (ratLim 23 *
          ((([37, 43, 61, 67, 73, 79, 97].take (7 - S2.card)).map ratLim).prod *
          (([41, 47].take S2.card).map ratLim).prod))) < 2 := by
        have hc_cases : S2.card = 0 ∨ S2.card = 1 ∨ S2.card = 2 := by omega
        rcases hc_cases with h | h | h <;> (
          rw [h]
          simp only [Nat.sub_zero, Nat.reduceSub, List.take_zero, List.take_succ_cons, List.take_nil,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          norm_num [ratLim])
      linarith
  · by_cases hS2_big : 2 ≤ S2.card
    · have hL2_ge : 41 * 47 ≤ ∏ p ∈ S2, p := by
        rw [hL2_prod_eq]
        exact sorted_mod3_2_prod_ge2 hL2_pw hL2_m (by rw [Finset.length_sort]; exact hS2_big)
      rw [hf5_4] at hS_split_dvd
      have hbig : 10 ^ 21 ≤ 3 * 5 ^ 4 * 23 ^ 2 * (37 * 41 * 43 * 47 * 53 * 59 * 61) * (41 * 47) := by
        decide
      have hle_n : 3 * 5 ^ 4 * 23 ^ 2 * (37 * 41 * 43 * 47 * 53 * 59 * 61) * (41 * 47) ≤ n :=
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ hprod_S_ge) hL2_ge).trans hS_split_dvd
      exact absurd (hbig.trans hle_n) (not_le.mpr hn)
    · have hS2_le : S2.card ≤ 1 := by omega
      have hL1_len : L1.length = 7 - S2.card := by rw [Finset.length_sort]; omega
      have hL2_len : L2.length = S2.card := Finset.length_sort _
      have hL1_le : L1.length ≤ 7 := by omega
      have hL2_le : L2.length ≤ 2 := by omega
      have hb1 := prod_list_le_bounds (n := n) L1 ([37, 43, 61, 67, 73, 79, 97].take L1.length)
        (by rw [List.length_take]; simp only [List.length_cons, List.length_nil]; exact (Nat.min_eq_left hL1_le).symm)
        (fun b hb => by
          have := List.mem_of_mem_take hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (sorted_mod3_1_bounds hL1_pw hL1_m hL1_le)
      have hb2 := prod_list_le_bounds (n := n) L2 ([41, 47].take L2.length)
        (by rw [List.length_take]; simp only [List.length_cons, List.length_nil]; exact (Nat.min_eq_left hL2_le).symm)
        (fun b hb => by
          have := List.mem_of_mem_take hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl <;> decide)
        (sorted_mod3_2_bounds hL2_pw hL2_m hL2_le)
      have hr5_4 : factorRatio n 5 = 781 / 625 := by
        unfold factorRatio; rw [hf5_4]; norm_num [Finset.sum_range_succ]
      have hr23_le : factorRatio n 23 ≤ ratLim 23 := factorRatio_le (by decide) le_rfl
      have hprod_bound : (∏ p ∈ S, factorRatio n p) ≤
          (([37, 43, 61, 67, 73, 79, 97].take (7 - S2.card)).map ratLim).prod *
          (([41, 47].take S2.card).map ratLim).prod := by
        rw [hS_ab_split, ← hL1_len, ← hL2_len]
        exact mul_le_mul hb1.2 hb2.2 hb2.1 (hb1.1.trans hb1.2)
      have hprod_nonneg : 0 ≤ ∏ p ∈ S, factorRatio n p := by
        rw [hS_ab_split]; exact mul_nonneg hb1.1 hb2.1
      have hub : n.abundancyIndex ≤ (4 : ℚ) / 3 * (781 / 625 * (ratLim 23 *
          ((([37, 43, 61, 67, 73, 79, 97].take (7 - S2.card)).map ratLim).prod *
          (([41, 47].take S2.card).map ratLim).prod))) := by
        rw [hS_ab_eq, hr3, hr5_4]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by norm_num)) (by norm_num)
        exact mul_le_mul hr23_le hprod_bound hprod_nonneg (by norm_num [ratLim])
      have hlt2 : (4 : ℚ) / 3 * (781 / 625 * (ratLim 23 *
          ((([37, 43, 61, 67, 73, 79, 97].take (7 - S2.card)).map ratLim).prod *
          (([41, 47].take S2.card).map ratLim).prod))) < 2 := by
        have hc_cases : S2.card = 0 ∨ S2.card = 1 := by omega
        rcases hc_cases with h | h <;> (
          rw [h]
          simp only [Nat.sub_zero, Nat.reduceSub, List.take_zero, List.take_succ_cons, List.take_nil,
            List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          norm_num [ratLim])
      linarith

private lemma cover_chain_step {e5 e23 e37 p1 p2 p3 p4 p5 p6 e1 e2 e3 e4 e5' e6' : ℕ}
    (h01 : 37 < p1) (h12 : p1 < p2) (h23' : p2 < p3) (h34 : p3 < p4)
    (h45 : p4 < p5) (h56' : p5 < p6) (hp6_lt : p6 < 220)
    (pr1 : p1.Prime) (pr2 : p2.Prime) (pr3 : p3.Prime)
    (pr4 : p4.Prime) (pr5 : p5.Prime) (pr6 : p6.Prime) :
    Covered (B0 * (5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 *
      p4 ^ e4 * p5 ^ e5' * p6 ^ e6')).properDivisors C0
      (T0 * (5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 *
        p4 ^ e4 * p5 ^ e5' * p6 ^ e6')) := by
  let m1 := B0 * 5 ^ e5
  let m2 := m1 * 23 ^ e23
  let m3 := m2 * 37 ^ e37
  let m4 := m3 * p1 ^ e1
  let m5 := m4 * p2 ^ e2
  let m6 := m5 * p3 ^ e3
  let m7 := m6 * p4 ^ e4
  let m8 := m7 * p5 ^ e5'
  let m9 := m8 * p6 ^ e6'
  have hm1_pos : 0 < m1 := by dsimp [m1, B0]; positivity
  have hm2_pos : 0 < m2 := by dsimp [m2]; exact Nat.mul_pos hm1_pos (by positivity)
  have hm3_pos : 0 < m3 := by dsimp [m3]; exact Nat.mul_pos hm2_pos (by positivity)
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (pow_pos pr1.pos _)
  have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (pow_pos pr2.pos _)
  have hm6_pos : 0 < m6 := Nat.mul_pos hm5_pos (pow_pos pr3.pos _)
  have hm7_pos : 0 < m7 := Nat.mul_pos hm6_pos (pow_pos pr4.pos _)
  have hm8_pos : 0 < m8 := Nat.mul_pos hm7_pos (pow_pos pr5.pos _)
  have hc1 : Covered m1.properDivisors C0 (T0 * 5 ^ e5) :=
    cover_mul_pow (by decide : 0 < B0) (by decide : 0 < 5) res5 baseCover (by decide) _
  have hc2 : Covered m2.properDivisors C0 (T0 * 5 ^ e5 * 23 ^ e23) := by
    have hT : T0 ≤ T0 * 5 ^ e5 := Nat.le_mul_of_pos_right T0 (pow_pos (by decide) e5)
    have hdec : 23 * C0 + 82 ≤ T0 + 1 := by decide
    exact cover_mul_pow hm1_pos (by decide : 0 < 23) (residues_mono (dvd_mul_right B0 _) hm1_pos res23)
      hc1 (by omega) e23
  have hc3 : Covered m3.properDivisors C0 (T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37) := by
    have hT : T0 ≤ T0 * 5 ^ e5 * 23 ^ e23 := by
      have h1 : 0 < 5 ^ e5 * 23 ^ e23 := Nat.mul_pos (pow_pos (by decide) e5) (pow_pos (by decide) e23)
      have := Nat.le_mul_of_pos_right T0 h1
      rwa [← mul_assoc] at this
    have hdec : 37 * C0 + 96 ≤ T0 + 1 := by decide
    exact cover_mul_pow hm2_pos (by decide : 0 < 37)
      (residues_mono (dvd_mul_of_dvd_left (dvd_mul_right B0 _) _) hm2_pos res37)
      hc2 (by omega) e37
  have hnd_m3 : ∀ p, p.Prime → 37 < p → ¬ p ∣ m3 := by
    intro p hp hp37 hd
    dsimp [m3, m2, m1, B0] at hd
    have hB : (63825 : ℕ) = 3 * 5 * 5 * 23 * 37 := by decide
    rw [hB] at hd
    rcases hp.dvd_mul.mp hd with hd | h37'
    · rcases hp.dvd_mul.mp hd with hd | h23'
      · rcases hp.dvd_mul.mp hd with hd | h5'
        · rcases hp.dvd_mul.mp hd with hd | h37a
          · rcases hp.dvd_mul.mp hd with hd | h23a
            · rcases hp.dvd_mul.mp hd with hd | h5a
              · rcases hp.dvd_mul.mp hd with h3a | h5b
                · have := Nat.le_of_dvd (by decide) h3a; omega
                · have := Nat.le_of_dvd (by decide) h5b; omega
              · have := Nat.le_of_dvd (by decide) h5a; omega
            · have := Nat.le_of_dvd (by decide) h23a; omega
          · have := Nat.le_of_dvd (by decide) h37a; omega
        · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h5'); omega
      · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h23'); omega
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h37'); omega
  have hstep_fresh : ∀ p T, p < 220 → T0 ≤ T → p * (C0 + 1) + C0 ≤ T + 1 := by
    intro p T hp hT; dsimp [C0, T0] at *; omega
  have hT3 : T0 ≤ T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 := by
    have h1 : 0 < 5 ^ e5 * 23 ^ e23 * 37 ^ e37 :=
      Nat.mul_pos (Nat.mul_pos (pow_pos (by decide) e5) (pow_pos (by decide) e23)) (pow_pos (by decide) e37)
    have := Nat.le_mul_of_pos_right T0 h1
    rwa [← mul_assoc, ← mul_assoc] at this
  have hc4 : Covered m4.properDivisors C0 (T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1) :=
    cover_mul_fresh_pow hm3_pos pr1.pos (hnd_m3 p1 pr1 (by omega)) hc3
      (hstep_fresh p1 _ (by omega) hT3) e1
  have hT4 : T0 ≤ T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 :=
    hT3.trans (Nat.le_mul_of_pos_right _ (pow_pos pr1.pos e1))
  have hnd_m4 : ¬ p2 ∣ m4 := by
    intro hd; rcases pr2.dvd_mul.mp hd with h | h
    · exact hnd_m3 p2 pr2 (by omega) h
    · have := (Nat.prime_dvd_prime_iff_eq pr2 pr1).mp (pr2.dvd_of_dvd_pow h); omega
  have hc5 : Covered m5.properDivisors C0 (T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2) :=
    cover_mul_fresh_pow hm4_pos pr2.pos hnd_m4 hc4
      (hstep_fresh p2 _ (by omega) hT4) e2
  have hT5 : T0 ≤ T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 :=
    hT4.trans (Nat.le_mul_of_pos_right _ (pow_pos pr2.pos e2))
  have hnd_m5 : ¬ p3 ∣ m5 := by
    intro hd; rcases pr3.dvd_mul.mp hd with h | h
    · rcases pr3.dvd_mul.mp h with h | h
      · exact hnd_m3 p3 pr3 (by omega) h
      · have := (Nat.prime_dvd_prime_iff_eq pr3 pr1).mp (pr3.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq pr3 pr2).mp (pr3.dvd_of_dvd_pow h); omega
  have hc6 : Covered m6.properDivisors C0
      (T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :=
    cover_mul_fresh_pow hm5_pos pr3.pos hnd_m5 hc5
      (hstep_fresh p3 _ (by omega) hT5) e3
  have hT6 : T0 ≤ T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 :=
    hT5.trans (Nat.le_mul_of_pos_right _ (pow_pos pr3.pos e3))
  have hnd_m6 : ¬ p4 ∣ m6 := by
    intro hd; rcases pr4.dvd_mul.mp hd with h | h
    · rcases pr4.dvd_mul.mp h with h | h
      · rcases pr4.dvd_mul.mp h with h | h
        · exact hnd_m3 p4 pr4 (by omega) h
        · have := (Nat.prime_dvd_prime_iff_eq pr4 pr1).mp (pr4.dvd_of_dvd_pow h); omega
      · have := (Nat.prime_dvd_prime_iff_eq pr4 pr2).mp (pr4.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq pr4 pr3).mp (pr4.dvd_of_dvd_pow h); omega
  have hc7 : Covered m7.properDivisors C0
      (T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
    cover_mul_fresh_pow hm6_pos pr4.pos hnd_m6 hc6
      (hstep_fresh p4 _ (by omega) hT6) e4
  have hT7 : T0 ≤ T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 :=
    hT6.trans (Nat.le_mul_of_pos_right _ (pow_pos pr4.pos e4))
  have hnd_m7 : ¬ p5 ∣ m7 := by
    intro hd; rcases pr5.dvd_mul.mp hd with h | h
    · rcases pr5.dvd_mul.mp h with h | h
      · rcases pr5.dvd_mul.mp h with h | h
        · rcases pr5.dvd_mul.mp h with h | h
          · exact hnd_m3 p5 pr5 (by omega) h
          · have := (Nat.prime_dvd_prime_iff_eq pr5 pr1).mp (pr5.dvd_of_dvd_pow h); omega
        · have := (Nat.prime_dvd_prime_iff_eq pr5 pr2).mp (pr5.dvd_of_dvd_pow h); omega
      · have := (Nat.prime_dvd_prime_iff_eq pr5 pr3).mp (pr5.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq pr5 pr4).mp (pr5.dvd_of_dvd_pow h); omega
  have hc8 : Covered m8.properDivisors C0
      (T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5') :=
    cover_mul_fresh_pow hm7_pos pr5.pos hnd_m7 hc7
      (hstep_fresh p5 _ (by omega) hT7) e5'
  have hT8 : T0 ≤ T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' :=
    hT7.trans (Nat.le_mul_of_pos_right _ (pow_pos pr5.pos e5'))
  have hnd_m8 : ¬ p6 ∣ m8 := by
    intro hd; rcases pr6.dvd_mul.mp hd with h | h
    · rcases pr6.dvd_mul.mp h with h | h
      · rcases pr6.dvd_mul.mp h with h | h
        · rcases pr6.dvd_mul.mp h with h | h
          · rcases pr6.dvd_mul.mp h with h | h
            · exact hnd_m3 p6 pr6 (by omega) h
            · have := (Nat.prime_dvd_prime_iff_eq pr6 pr1).mp (pr6.dvd_of_dvd_pow h); omega
          · have := (Nat.prime_dvd_prime_iff_eq pr6 pr2).mp (pr6.dvd_of_dvd_pow h); omega
        · have := (Nat.prime_dvd_prime_iff_eq pr6 pr3).mp (pr6.dvd_of_dvd_pow h); omega
      · have := (Nat.prime_dvd_prime_iff_eq pr6 pr4).mp (pr6.dvd_of_dvd_pow h); omega
    · have := (Nat.prime_dvd_prime_iff_eq pr6 pr5).mp (pr6.dvd_of_dvd_pow h); omega
  have hc9 : Covered m9.properDivisors C0
      (T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5' * p6 ^ e6') :=
    cover_mul_fresh_pow hm8_pos pr6.pos hnd_m8 hc8
      (hstep_fresh p6 _ (by omega) hT8) e6'
  have hm9_eq : m9 = B0 * (5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 *
      p4 ^ e4 * p5 ^ e5' * p6 ^ e6') := by
    dsimp only [m9, m8, m7, m6, m5, m4, m3, m2, m1]; ring
  have hT9_eq : T0 * 5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 *
      p4 ^ e4 * p5 ^ e5' * p6 ^ e6' =
      T0 * (5 ^ e5 * 23 ^ e23 * 37 ^ e37 * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 *
        p4 ^ e4 * p5 ^ e5' * p6 ^ e6') := by ring
  rwa [hm9_eq, hT9_eq] at hc9

set_option maxHeartbeats 2000000 in
theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn ho ha _ h3 hcard h9 h5 h7 h25 h56 ⟨h11, h13, h17, h19, h23, h29, h31⟩
  have hn0 : n ≠ 0 := ha.pos.ne'
  have hab2 : 2 < n.abundancyIndex := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn0⟩
  have h23mem : 23 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h23, hn0⟩
  have h5mem' : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by decide, h5mem⟩
  have h23mem' : 23 ∈ (n.primeFactors.erase 3).erase 5 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_erase.mpr ⟨by decide, h23mem⟩⟩
  have hf3 : n.factorization 3 = 1 := by
    have hge1 : 1 ≤ n.factorization 3 := Nat.prime_three.factorization_pos_of_dvd hn0 h3
    have hlt2 : n.factorization 3 < 2 := by
      by_contra! hge2
      exact h9 (by simpa using (Nat.prime_three.pow_dvd_iff_le_factorization hn0).mpr hge2)
    omega
  have hf5_lo : 2 ≤ n.factorization 5 :=
    ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0).mp (by rwa [show (5 ^ 2 : ℕ) = 25 by decide])
  have hf5_hi : n.factorization 5 ≤ 5 := by
    by_contra! hge6
    have hd : 5 ^ 6 ∣ n := ((by decide : Nat.Prime 5).pow_dvd_iff_le_factorization hn0).mpr hge6
    exact h56 (by rwa [show (15625 : ℕ) = 5 ^ 6 by decide])
  have hf23_lo : 1 ≤ n.factorization 23 :=
    (by decide : Nat.Prime 23).factorization_pos_of_dvd hn0 h23
  have hr3 : factorRatio n 3 = 4 / 3 := by
    unfold factorRatio; rw [hf3]; norm_num [Finset.sum_range_succ]
  have hr5_le : factorRatio n 5 ≤ 3906 / 3125 := by
    have h := factorRatio_le_of_le (n := n) (p := 5) (e := 5) (by decide) hf5_hi
    norm_num [Finset.sum_range_succ] at h
    exact h
  let S := ((n.primeFactors.erase 3).erase 5).erase 23
  let L := S.sort (· ≤ ·)
  have hSprod : n.abundancyIndex =
      factorRatio n 3 * (factorRatio n 5 * (factorRatio n 23 * (L.map (factorRatio n)).prod)) := by
    rw [abundancyIndex_eq_prod hn0, ← Finset.insert_erase h3mem,
      Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors),
      ← Finset.insert_erase h5mem',
      Finset.prod_insert (Finset.notMem_erase 5 _),
      ← Finset.insert_erase h23mem',
      Finset.prod_insert (Finset.notMem_erase 23 _)]
    congr 3
    rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
  have hSmem : ∀ p ∈ S, p.Prime ∧ 37 ≤ p := by
    intro p hp
    have ⟨hp23, hp1⟩ := Finset.mem_erase.mp hp
    have ⟨hp5, hp2⟩ := Finset.mem_erase.mp hp1
    have ⟨hp3, hpf⟩ := Finset.mem_erase.mp hp2
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hdvd := Nat.dvd_of_mem_primeFactors hpf
    have hodd : Odd p := ho.of_dvd_nat hdvd
    have hp7 : p ≠ 7 := fun h => h7 (h ▸ hdvd)
    have hp11 : p ≠ 11 := fun h => h11 (h ▸ hdvd)
    have hp13 : p ≠ 13 := fun h => h13 (h ▸ hdvd)
    have hp17 : p ≠ 17 := fun h => h17 (h ▸ hdvd)
    have hp19 : p ≠ 19 := fun h => h19 (h ▸ hdvd)
    have hp29 : p ≠ 29 := fun h => h29 (h ▸ hdvd)
    have hp31 : p ≠ 31 := fun h => h31 (h ▸ hdvd)
    refine ⟨hprime, ?_⟩
    by_contra! hlt
    have h2 := hprime.two_le
    interval_cases p <;> first | exact absurd hodd (by decide) | exact absurd hprime (by decide) | contradiction
  have hLmem : ∀ p ∈ L, p.Prime ∧ 37 ≤ p := fun p hp => hSmem p (by simpa [L] using hp)
  have hpair : L.Pairwise (· < ·) := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort S)
  have hScard : S.card = 7 := by
    rw [Finset.card_erase_of_mem h23mem', Finset.card_erase_of_mem h5mem',
      Finset.card_erase_of_mem h3mem, hcard]
  have hlen : L.length = 7 := by rw [Finset.length_sort, hScard]
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, hL⟩ := list_eq_seven hlen
  rw [hL] at hSprod hLmem hpair
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hSprod
  obtain ⟨h01, t1⟩ := step_gt hpair
  obtain ⟨h12, t2⟩ := step_gt t1
  obtain ⟨h23', t3⟩ := step_gt t2
  obtain ⟨h34, t4⟩ := step_gt t3
  obtain ⟨h45, t5⟩ := step_gt t4
  obtain ⟨h56', _⟩ := step_gt t5
  obtain ⟨pr0, q0⟩ := hLmem p0 (by simp)
  obtain ⟨pr1, _⟩ := hLmem p1 (by simp)
  obtain ⟨pr2, _⟩ := hLmem p2 (by simp)
  obtain ⟨pr3, _⟩ := hLmem p3 (by simp)
  obtain ⟨pr4, _⟩ := hLmem p4 (by simp)
  obtain ⟨pr5, _⟩ := hLmem p5 (by simp)
  obtain ⟨pr6, _⟩ := hLmem p6 (by simp)
  have q1 : 41 ≤ p1 := prime_ge_of_gt pr1 (by omega : 37 < p1) (by decide)
  have q2 : 43 ≤ p2 := prime_ge_of_gt pr2 (by omega : 41 < p2) (by decide)
  have q3 : 47 ≤ p3 := prime_ge_of_gt pr3 (by omega : 43 < p3) (by decide)
  have q4 : 53 ≤ p4 := prime_ge_of_gt pr4 (by omega : 47 < p4) (by decide)
  have q5 : 59 ≤ p5 := prime_ge_of_gt pr5 (by omega : 53 < p5) (by decide)
  have q6 : 61 ≤ p6 := prime_ge_of_gt pr6 (by omega : 59 < p6) (by decide)
  -- Step 1: p0 = 37
  have hp0_eq : p0 = 37 := by
    by_contra hne
    have b0 : 41 ≤ p0 := prime_ge_of_gt pr0 (by omega : 37 < p0) (by decide)
    have b1 : 43 ≤ p1 := prime_ge_of_gt pr1 (by omega : 41 < p1) (by decide)
    have b2 : 47 ≤ p2 := prime_ge_of_gt pr2 (by omega : 43 < p2) (by decide)
    have b3 : 53 ≤ p3 := prime_ge_of_gt pr3 (by omega : 47 < p3) (by decide)
    have b4 : 59 ≤ p4 := prime_ge_of_gt pr4 (by omega : 53 < p4) (by decide)
    have b5 : 61 ≤ p5 := prime_ge_of_gt pr5 (by omega : 59 < p5) (by decide)
    have b6 : 67 ≤ p6 := prime_ge_of_gt pr6 (by omega : 61 < p6) (by decide)
    have s6 : 0 ≤ factorRatio n p6 ∧ factorRatio n p6 ≤ ratLim 67 :=
      ⟨factorRatio_nonneg n p6, factorRatio_le (by decide) b6⟩
    have s5 := step_mul (n := n) (by decide) b5 s6
    have s4 := step_mul (n := n) (by decide) b4 s5
    have s3 := step_mul (n := n) (by decide) b3 s4
    have s2 := step_mul (n := n) (by decide) b2 s3
    have s1 := step_mul (n := n) (by decide) b1 s2
    have s0 := step_mul (n := n) (by decide) b0 s1
    have s23 := step_mul (n := n) (by decide) (le_refl 23) s0
    have hlt : (4 : ℚ) / 3 * ((3906 / 3125) * (ratLim 23 * (ratLim 41 * (ratLim 43 *
        (ratLim 47 * (ratLim 53 * (ratLim 59 * (ratLim 61 * ratLim 67)))))))) < 2 := by
      norm_num [ratLim]
    have hub : n.abundancyIndex ≤ (4 : ℚ) / 3 * ((3906 / 3125) * (ratLim 23 * (ratLim 41 *
        (ratLim 43 * (ratLim 47 * (ratLim 53 * (ratLim 59 * (ratLim 61 * ratLim 67)))))))) := by
      rw [hSprod, hr3]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul hr5_le s23.2 s23.1 (by norm_num)
    linarith
  subst hp0_eq
  -- Step 2: p6 < 220
  have hp6_lt : p6 < 220 := by
    by_contra! hge
    have s6 : 0 ≤ factorRatio n p6 ∧ factorRatio n p6 ≤ ratLim 220 :=
      ⟨factorRatio_nonneg n p6, factorRatio_le (by decide) hge⟩
    have s5 := step_mul (n := n) (by decide) q5 s6
    have s4 := step_mul (n := n) (by decide) q4 s5
    have s3 := step_mul (n := n) (by decide) q3 s4
    have s2 := step_mul (n := n) (by decide) q2 s3
    have s1 := step_mul (n := n) (by decide) q1 s2
    have s0 := step_mul (n := n) (by decide) (le_refl 37) s1
    have s23 := step_mul (n := n) (by decide) (le_refl 23) s0
    have hlt : (4 : ℚ) / 3 * ((3906 / 3125) * (ratLim 23 * (ratLim 37 * (ratLim 41 *
        (ratLim 43 * (ratLim 47 * (ratLim 53 * (ratLim 59 * ratLim 220)))))))) < 2 := by
      norm_num [ratLim]
    have hub : n.abundancyIndex ≤ (4 : ℚ) / 3 * ((3906 / 3125) * (ratLim 23 * (ratLim 37 *
        (ratLim 41 * (ratLim 43 * (ratLim 47 * (ratLim 53 * (ratLim 59 * ratLim 220)))))))) := by
      rw [hSprod, hr3]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact mul_le_mul hr5_le s23.2 s23.1 (by norm_num)
    linarith
  -- Step 3: 3 | sigma 1 n
  have h3_sig : 3 ∣ sigma 1 n :=
    three_dvd_sigma_step hn hn0 hab2 h3mem h5mem h23mem h5mem' h23mem' hf3 hf5_lo hf5_hi hf23_lo
      hr3 hSmem hScard hL q1 q2 q3 q4 q5 q6
  -- Step 4: Δ % 12 = 6
  have h4_sig : 4 ∣ sigma 1 n := by
    have hσ_prod : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
      rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
        Nat.support_factorization]
    have hd : sigma 1 (3 ^ n.factorization 3) ∣ sigma 1 n := by
      rw [hσ_prod]; exact Finset.dvd_prod_of_mem _ h3mem
    rw [hf3] at hd
    have hsig3 : sigma 1 (3 ^ 1) = 4 := by rw [sigma_one_apply_prime_pow Nat.prime_three]; decide
    rwa [hsig3] at hd
  have h12_sig : 12 ∣ sigma 1 n :=
    (by decide : Nat.Coprime 3 4).mul_dvd_of_dvd_of_dvd h3_sig h4_sig
  have hab_nat : 2 * n < sigma 1 n := by
    have h := Nat.abundant_iff_sum_divisors.mp ha
    rwa [← sigma_one_apply] at h
  have hDel_mod12 : (sigma 1 n - 2 * n) % 12 = 6 :=
    sub_two_mul_mod12 h12_sig h3 ho hab_nat
  -- Step 5: Exact factorization of n and covering propagation from B0 = 63825
  have hS_eq : S = {37, p1, p2, p3, p4, p5, p6} := by
    rw [← Finset.sort_toFinset (r := (· ≤ ·)) S]
    change L.toFinset = _
    rw [hL]
    simp [List.toFinset_cons]
  have h37mem : 37 ∈ n.primeFactors := by
    have : 37 ∈ S := by rw [hS_eq]; simp
    exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase this))
  have hf37_lo : 1 ≤ n.factorization 37 :=
    (by decide : Nat.Prime 37).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors h37mem)
  let K := 5 ^ (n.factorization 5 - 2) * 23 ^ (n.factorization 23 - 1) *
      37 ^ (n.factorization 37 - 1) * p1 ^ n.factorization p1 * p2 ^ n.factorization p2 *
      p3 ^ n.factorization p3 * p4 ^ n.factorization p4 * p5 ^ n.factorization p5 *
      p6 ^ n.factorization p6
  have hn_eq : n = B0 * K := by
    have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
      rw [Finsupp.prod, Nat.support_factorization]
    have hpf_S : ∏ p ∈ S, p ^ n.factorization p =
        37 ^ n.factorization 37 * p1 ^ n.factorization p1 * p2 ^ n.factorization p2 *
        p3 ^ n.factorization p3 * p4 ^ n.factorization p4 * p5 ^ n.factorization p5 *
        p6 ^ n.factorization p6 := by
      have hEq : ∏ p ∈ S, p ^ n.factorization p = (L.map (fun p => p ^ n.factorization p)).prod := by
        rw [← List.prod_toFinset _ (Finset.sort_nodup _ _), Finset.sort_toFinset]
      rw [hEq, hL]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hfac' : n = 3 ^ n.factorization 3 * (5 ^ n.factorization 5 * (23 ^ n.factorization 23 *
        ∏ p ∈ S, p ^ n.factorization p)) := by
      conv_lhs =>
        rw [hfac, ← Finset.insert_erase h3mem, Finset.prod_insert (Finset.notMem_erase 3 _),
          ← Finset.insert_erase h5mem', Finset.prod_insert (Finset.notMem_erase 5 _),
          ← Finset.insert_erase h23mem', Finset.prod_insert (Finset.notMem_erase 23 _)]
    have h5e : 5 ^ 2 * 5 ^ (n.factorization 5 - 2) = 5 ^ n.factorization 5 := by
      rw [← pow_add, Nat.add_sub_of_le hf5_lo]
    have h23e : 23 * 23 ^ (n.factorization 23 - 1) = 23 ^ n.factorization 23 := by
      rw [← pow_succ', Nat.sub_add_cancel hf23_lo]
    have h37e : 37 * 37 ^ (n.factorization 37 - 1) = 37 ^ n.factorization 37 := by
      rw [← pow_succ', Nat.sub_add_cancel hf37_lo]
    conv_lhs => rw [hfac', hf3, pow_one, hpf_S, ← h5e, ← h23e, ← h37e]
    dsimp only [B0, K]
    ring
  have hB0_dvd : B0 ∣ n := ⟨K, hn_eq⟩
  have hcov_n : Covered n.properDivisors C0 (T0 * K) := by
    have h := cover_chain_step (e5 := n.factorization 5 - 2) (e23 := n.factorization 23 - 1)
      (e37 := n.factorization 37 - 1) (e1 := n.factorization p1) (e2 := n.factorization p2)
      (e3 := n.factorization p3) (e4 := n.factorization p4) (e5' := n.factorization p5)
      (e6' := n.factorization p6) h01 h12 h23' h34 h45 h56' hp6_lt pr1 pr2 pr3 pr4 pr5 pr6
    change Covered (B0 * K).properDivisors C0 (T0 * K) at h
    rwa [← hn_eq] at h
  -- Step 6: Upper bound Δ <= T0 * K
  have hDel_le : sigma 1 n - 2 * n ≤ T0 * K := by
    have s6 : 0 ≤ factorRatio n p6 ∧ factorRatio n p6 ≤ ratLim 61 :=
      ⟨factorRatio_nonneg n p6, factorRatio_le (by decide) q6⟩
    have s5 := step_mul (n := n) (by decide) q5 s6
    have s4 := step_mul (n := n) (by decide) q4 s5
    have s3 := step_mul (n := n) (by decide) q3 s4
    have s2 := step_mul (n := n) (by decide) q2 s3
    have s1 := step_mul (n := n) (by decide) q1 s2
    have s0 := step_mul (n := n) (by decide) (le_refl 37) s1
    have s23 := step_mul (n := n) (by decide) (le_refl 23) s0
    have hub_q : n.abundancyIndex ≤ (2 : ℚ) + (T0 : ℚ) / (B0 : ℚ) := by
      have h1 : n.abundancyIndex ≤ (4 : ℚ) / 3 * ((3906 / 3125) * (ratLim 23 * (ratLim 37 *
          (ratLim 41 * (ratLim 43 * (ratLim 47 * (ratLim 53 * (ratLim 59 * ratLim 61)))))))) := by
        rw [hSprod, hr3]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact mul_le_mul hr5_le s23.2 s23.1 (by norm_num)
      have h2 : (4 : ℚ) / 3 * ((3906 / 3125) * (ratLim 23 * (ratLim 37 * (ratLim 41 *
          (ratLim 43 * (ratLim 47 * (ratLim 53 * (ratLim 59 * ratLim 61)))))))) ≤
          (2 : ℚ) + (T0 : ℚ) / (B0 : ℚ) := by
        norm_num [ratLim, T0, B0]
      exact h1.trans h2
    have hsig_q : (sigma 1 n : ℚ) / (n : ℚ) ≤ (2 * (B0 : ℚ) + (T0 : ℚ)) / (B0 : ℚ) := by
      rw [Nat.abundancyIndex, ← sigma_one_apply] at hub_q
      have hB0_ne : (B0 : ℚ) ≠ 0 := by norm_num [B0]
      have : (2 : ℚ) + (T0 : ℚ) / (B0 : ℚ) = (2 * (B0 : ℚ) + (T0 : ℚ)) / (B0 : ℚ) := by
        field_simp
      rwa [← this]
    have hsig_mul : (sigma 1 n : ℚ) * (B0 : ℚ) ≤ (2 * (B0 : ℚ) + (T0 : ℚ)) * (n : ℚ) := by
      have hn_q : (0 : ℚ) < n := by exact_mod_cast ha.pos
      have hB0_q : (0 : ℚ) < B0 := by norm_num [B0]
      exact (div_le_div_iff₀ hn_q hB0_q).mp hsig_q
    have hsig_nat : sigma 1 n * B0 ≤ (2 * B0 + T0) * n := by
      have hq : ((sigma 1 n * B0 : ℕ) : ℚ) ≤ (((2 * B0 + T0) * n : ℕ) : ℚ) := by
        push_cast; linarith [hsig_mul]
      exact Nat.cast_le.mp hq
    have hsig_K : sigma 1 n * B0 ≤ (2 * n + T0 * K) * B0 := by
      have h1 : (2 * B0 + T0) * (B0 * K) = (2 * (B0 * K) + T0 * K) * B0 := by ring
      rw [← hn_eq] at h1
      exact hsig_nat.trans_eq h1
    have hsig_le : sigma 1 n ≤ 2 * n + T0 * K := Nat.le_of_mul_le_mul_right hsig_K (by decide)
    exact nat_sub_le_of_le_add hsig_le
  -- Step 7: Conclude Pseudoperfect
  apply pp_of_sum ha
  by_cases hbig : C0 ≤ sigma 1 n - 2 * n
  · exact hcov_n (sigma 1 n - 2 * n) hbig hDel_le
  · obtain ⟨t, ht, hs⟩ := small_mod12_covered hDel_mod12 (Nat.lt_of_not_ge hbig)
    exact ⟨t, ht.trans (properDivisors_mono hB0_dvd ha.pos), hs⟩

end OMA.Erdos470Batch2Leaf19

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H2_R1_H1_R1_H2_R1_H2_R4_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.Erdos470Batch2Leaf19.main_proof
