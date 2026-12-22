import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2_H2_R1_H3_R1
import Mathlib

namespace OMA.Erdos470Target4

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

private lemma cover_mul_fresh_pow {m p C T : ℕ} (hm : 0 < m) (hp : 0 < p)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) (hC : 0 < C := by decide) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  have hdist : p * (C + 1) = p * C + p := by ring
  have hpC : 1 ≤ p * C := Nat.mul_pos hp hC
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

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * powerSum p e

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.mul_sum, Finset.sum_range_succ' (fun i => p ^ i) (e + 1)]
    simp_rw [pow_succ', pow_zero]
    exact add_comm _ _

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]

private lemma powerSum_mul_sub (p e : ℕ) (hp : 1 ≤ p) :
    powerSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    rw [powerSum, Nat.add_mul, one_mul, Nat.mul_assoc]
    have hpow : 1 ≤ p ^ (e + 1) := Nat.one_le_pow _ _ (by omega)
    have h1 : p * (powerSum p e * (p - 1)) + p = p * p ^ (e + 1) := by
      calc p * (powerSum p e * (p - 1)) + p
          = p * (powerSum p e * (p - 1) + 1) := by ring
        _ = p * p ^ (e + 1) := by rw [ih]
    rw [pow_succ']
    omega

private lemma sigma_bound (p e a : ℕ) (hp : p.Prime) (ha : 1 ≤ a) (hap : a ≤ p) :
    sigma 1 (p ^ e) * (a - 1) ≤ p ^ e * a := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hx : sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
    rw [powerSum_eq_sigma hp]; exact powerSum_mul_sub p e hp1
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

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private def oddProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, k + 1 => q * oddProd (q + 2) k

private def oddSubProd : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, k + 1 => (q - 1) * oddSubProd (q + 2) k

private lemma oddProd_pos : ∀ {q k : ℕ}, 0 < q → 0 < oddProd q k
  | _, 0, _ => by simp [oddProd]
  | q, k + 1, hq => Nat.mul_pos hq (oddProd_pos (by omega))

private lemma oddSubProd_pos : ∀ {q k : ℕ}, 2 ≤ q → 0 < oddSubProd q k
  | _, 0, _ => by simp [oddSubProd]
  | q, k + 1, hq => Nat.mul_pos (by omega) (oddSubProd_pos (by omega))

private lemma oddProd_mono : ∀ {q1 q2 k : ℕ}, q1 ≤ q2 → oddProd q1 k ≤ oddProd q2 k
  | _, _, 0, _ => le_rfl
  | q1, q2, k + 1, h => Nat.mul_le_mul h (oddProd_mono (by omega))

private lemma oddRatio_antitone : ∀ {q1 q2 k : ℕ}, 2 ≤ q1 → q1 ≤ q2 →
    oddProd q2 k * oddSubProd q1 k ≤ oddProd q1 k * oddSubProd q2 k
  | _, _, 0, _, _ => by simp [oddProd, oddSubProd]
  | q1, q2, k + 1, h1, hle => by
    simp only [oddProd, oddSubProd]
    have hstep : q2 * (q1 - 1) ≤ q1 * (q2 - 1) := by
      have : q2 * (q1 - 1) + q2 = q2 * q1 := by
        calc q2 * (q1 - 1) + q2 = q2 * ((q1 - 1) + 1) := by ring
          _ = q2 * q1 := by rw [show q1 - 1 + 1 = q1 by omega]
      have : q1 * (q2 - 1) + q1 = q1 * q2 := by
        calc q1 * (q2 - 1) + q1 = q1 * ((q2 - 1) + 1) := by ring
          _ = q1 * q2 := by rw [show q2 - 1 + 1 = q2 by omega]
      nlinarith
    exact bound_mul hstep (oddRatio_antitone (by omega) (by omega))

private def TailValid (cutoff : ℕ) (ys : List (ℕ × ℕ)) : Prop :=
  ys.foldr (fun x rest c => c ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
    (fun _ : ℕ => True) cutoff

private def tailProd (ys : List (ℕ × ℕ)) : ℕ :=
  (ys.map fun x => x.1 ^ x.2).prod

private def tailSigma (ys : List (ℕ × ℕ)) : ℕ :=
  (ys.map fun x => powerSum x.1 x.2).prod

private lemma tailProd_pos : ∀ {cutoff : ℕ} {ys : List (ℕ × ℕ)},
    TailValid cutoff ys → 0 < tailProd ys
  | _, [], _ => by simp [tailProd]
  | _, y :: ys, h => by
    simp only [TailValid, List.foldr_cons] at h
    exact Nat.mul_pos (Nat.pow_pos h.2.2.1.pos) (tailProd_pos h.2.2.2.2.2)

private lemma oddProd_le_tailProd : ∀ {cutoff : ℕ} {ys : List (ℕ × ℕ)},
    TailValid cutoff ys → oddProd cutoff ys.length ≤ tailProd ys
  | _, [], _ => by simp [oddProd, tailProd]
  | cutoff, y :: ys, h => by
    simp only [TailValid, List.foldr_cons] at h
    rcases h with ⟨hc, _, _, _, hf, hrest⟩
    simp only [List.length_cons, oddProd, tailProd, List.map_cons, List.prod_cons]
    have h1 : cutoff ≤ y.1 ^ y.2 := le_trans hc (Nat.le_self_pow (by omega) y.1)
    have h2 : oddProd (cutoff + 2) ys.length ≤ oddProd (y.1 + 2) ys.length :=
      oddProd_mono (by omega)
    exact Nat.mul_le_mul h1 (h2.trans (oddProd_le_tailProd hrest))

private lemma tailSigma_bound : ∀ {cutoff : ℕ} {ys : List (ℕ × ℕ)},
    2 ≤ cutoff → TailValid cutoff ys →
    tailSigma ys * oddSubProd cutoff ys.length ≤ tailProd ys * oddProd cutoff ys.length
  | _, [], _, _ => by simp [tailSigma, tailProd, oddProd, oddSubProd]
  | cutoff, y :: ys, h2, h => by
    simp only [TailValid, List.foldr_cons] at h
    rcases h with ⟨hc, _, hp, _, hf, hrest⟩
    simp only [List.length_cons, tailSigma, tailProd, oddProd, oddSubProd, List.map_cons, List.prod_cons]
    have hb1 : powerSum y.1 y.2 * (cutoff - 1) ≤ y.1 ^ y.2 * cutoff := by
      rw [← powerSum_eq_sigma hp]
      exact sigma_bound y.1 y.2 cutoff hp (by omega) hc
    have hrest_valid : TailValid (cutoff + 2) ys := by
      cases ys with
      | nil => trivial
      | cons z zs =>
        simp only [TailValid, List.foldr_cons] at hrest ⊢
        exact ⟨by omega, hrest.2⟩
    exact bound_mul hb1 (tailSigma_bound (by omega) hrest_valid)

private def limit : ℕ := 10 ^ 21 - 1
private def B0 : ℕ := 11986947
private def T0 : ℕ := 9270546
private def C0 : ℕ := 27

private def admissible (p : ℕ) : Bool :=
  (p % 2 == 1) && (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) &&
    (p % 11 != 0) && (p % 13 != 0) && (p % 17 != 0) && (p % 19 != 0) &&
    (p % 23 != 0) && (p % 29 != 0)

private lemma admissible_of_prime_ge31 {p : ℕ} (hp : p.Prime) (h31 : 31 ≤ p) :
    admissible p = true := by
  have hnd : ∀ q : ℕ, q.Prime → q < 31 → p % q ≠ 0 := by
    intro q hqp hqlt hmod
    have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp).mp (Nat.dvd_of_mod_eq_zero hmod)
    omega
  have h2 := hnd 2 (by decide) (by omega)
  have h3 := hnd 3 (by decide) (by omega)
  have h5 := hnd 5 (by decide) (by omega)
  have h7 := hnd 7 (by decide) (by omega)
  have h11 := hnd 11 (by decide) (by omega)
  have h13 := hnd 13 (by decide) (by omega)
  have h17 := hnd 17 (by decide) (by omega)
  have h19 := hnd 19 (by decide) (by omega)
  have h23 := hnd 23 (by decide) (by omega)
  have h29 := hnd 29 (by decide) (by omega)
  have h2eq : p % 2 = 1 := by omega
  simp [admissible, h2eq, h3, h5, h7, h11, h13, h17, h19, h23, h29]

private def wideExcess (m S : ℕ) : Bool :=
  decide (S ≤ 2 * m) || decide (2 * m + C0 ≤ S)

private def checkPowers (p baseSum bound : ℕ) (check : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, m, _ => decide (bound < m)
  | fuel + 1, m, S =>
    if bound < m then true
    else check m S && checkPowers p baseSum bound check fuel (m * p) (S * p + baseSum)

private def scanPowers (fuel p m S bound first : ℕ) (check : ℕ → ℕ → Bool) : Bool :=
  checkPowers p S bound check fuel (m * p ^ first) (S * powerSum p first)

private lemma checkPowers_sound {p m S bound : ℕ} {check : ℕ → ℕ → Bool}
    (hp : 0 < p) {fuel j e : ℕ} (hje : j ≤ e) (hsize : m * p ^ e ≤ bound)
    (h : checkPowers p S bound check fuel (m * p ^ j) (S * powerSum p j) = true) :
    check (m * p ^ e) (S * powerSum p e) = true := by
  have hsmall : m * p ^ j ≤ bound :=
    (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hje)).trans hsize
  induction fuel generalizing j with
  | zero => simp [checkPowers, hsmall.not_gt] at h
  | succ fuel ih =>
    simp only [checkPowers, if_neg hsmall.not_gt, Bool.and_eq_true] at h
    rcases hje.eq_or_lt with heq | hlt
    · simpa only [heq] using h.1
    · apply ih (j := j + 1) hlt
      · rw [pow_succ, ← mul_assoc, powerSum]
        convert h.2 using 2
        ring
      · exact (Nat.mul_le_mul_left m (Nat.pow_le_pow_right hp hlt)).trans hsize

private lemma scanPowers_sound {fuel p m S bound first e : ℕ} {check : ℕ → ℕ → Bool}
    (hp : 0 < p) (hfirst : first ≤ e) (hsize : m * p ^ e ≤ bound)
    (h : scanPowers fuel p m S bound first check = true) :
    check (m * p ^ e) (S * powerSum p e) = true :=
  checkPowers_sound hp hfirst hsize h

private def checkOddsWhile (m S kr : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | q, fuel + 1 =>
    if limit < m * oddProd q kr || S * oddProd q kr ≤ 2 * m * oddSubProd q kr then true
    else check q && checkOddsWhile m S kr check (q + 2) fuel

private lemma checkOddsWhile_sound {m S kr : ℕ} {check : ℕ → Bool} {q0 q fuel : ℕ}
    (h : checkOddsWhile m S kr check q0 fuel = true)
    (hq2 : 2 ≤ q0) (hq0 : q0 ≤ q) (hpar : (q - q0) % 2 = 0)
    (hsize : m * oddProd q kr ≤ limit)
    (hab : 2 * m * oddSubProd q kr < S * oddProd q kr) :
    check q = true := by
  induction fuel generalizing q0 with
  | zero => simp [checkOddsWhile] at h
  | succ fuel ih =>
    have hsize0 : m * oddProd q0 kr ≤ limit :=
      (Nat.mul_le_mul_left m (oddProd_mono hq0)).trans hsize
    have hab0 : 2 * m * oddSubProd q0 kr < S * oddProd q0 kr := by
      have hrat := oddRatio_antitone (k := kr) hq2 hq0
      have hmul : 2 * m * oddSubProd q0 kr * oddProd q kr < S * oddProd q0 kr * oddProd q kr := by
        calc 2 * m * oddSubProd q0 kr * oddProd q kr
            = 2 * m * (oddProd q kr * oddSubProd q0 kr) := by ring
          _ ≤ 2 * m * (oddProd q0 kr * oddSubProd q kr) := Nat.mul_le_mul_left (2 * m) hrat
          _ = (2 * m * oddSubProd q kr) * oddProd q0 kr := by ring
          _ < (S * oddProd q kr) * oddProd q0 kr :=
              Nat.mul_lt_mul_of_pos_right hab (oddProd_pos (by omega))
          _ = S * oddProd q0 kr * oddProd q kr := by ring
      exact Nat.lt_of_mul_lt_mul_right hmul
    simp only [checkOddsWhile, not_lt_of_ge hsize0, not_le_of_gt hab0,
      decide_false, Bool.or_false, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
    rcases hq0.eq_or_lt with rfl | hlt
    · exact h.1
    · exact ih h.2 (by omega) (by omega) (by omega)

private def fastKill (chosen : List ℕ) (S : ℕ) : Bool :=
  (S % 27 == 0) || (S % 29 == 0) || (S % 21 == 0) || chosen.any (fun q => S % q == 0)

private def GoodSig (chosen : List ℕ) (S : ℕ) : Prop :=
  27 ∣ S ∨ 29 ∣ S ∨ 21 ∣ S ∨ ∃ q ∈ chosen, q ∣ S

private lemma goodSig_of_fastKill {chosen : List ℕ} {S : ℕ} (h : fastKill chosen S = true) :
    GoodSig chosen S := by
  simp only [fastKill, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  rcases h with ((h27 | h29) | h21) | ⟨q, hqm, hqd⟩
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h27)
  · exact Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h29))
  · exact Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h21)))
  · exact Or.inr (Or.inr (Or.inr ⟨q, hqm, Nat.dvd_of_mod_eq_zero hqd⟩))

private lemma goodSig_mul {chosen : List ℕ} {S k : ℕ} (h : GoodSig chosen S) :
    GoodSig chosen (S * k) := by
  rcases h with h | h | h | ⟨q, hqm, hqd⟩
  · exact Or.inl (dvd_mul_of_dvd_left h k)
  · exact Or.inr (Or.inl (dvd_mul_of_dvd_left h k))
  · exact Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left h k)))
  · exact Or.inr (Or.inr (Or.inr ⟨q, hqm, dvd_mul_of_dvd_left hqd k⟩))

private def checkLast (chosen : List ℕ) (prev m S : ℕ) : Bool :=
  if 2 * m ≤ S then true
  else if fastKill chosen S then true
  else
    let D := 2 * m - S
    if D < C0 then false
    else if limit < m * (prev + 2) || S * (prev + 2) ≤ 2 * m * (prev + 1) then true
    else
      let k := S / D
      (if prev + 2 ≤ k && admissible k && m * k ≤ limit then
        wideExcess (m * k) (S * (k + 1)) else true) &&
      (if prev + 2 ≤ k + 1 && admissible (k + 1) then
        scanPowers 8 (k + 1) m S limit 2 wideExcess else true)

private def checkTail (chosen : List ℕ) (prev : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | 1, m, S => checkLast chosen prev m S
  | kr + 2, m, S =>
    if 2 * m ≤ S then true
    else if fastKill chosen S then true
    else
      let near := S / (2 * m - S) + 1
      let lo0 := max (prev + 2) near
      let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
      checkOddsWhile m S (kr + 2) (fun q =>
        if admissible q then
          scanPowers 8 q m S (limit / oddProd (q + 2) (kr + 1)) 1
            (checkTail (q :: chosen) q (kr + 1))
        else true) lo 200

private def checkAll : Bool :=
  let b := limit / oddProd 31 6
  scanPowers 10 7 (3 ^ 10) (powerSum 3 10) (b / 29) 1 fun m S =>
    scanPowers 8 29 m S b 1 (checkTail [] 29 6)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma baseCover : Covered B0.properDivisors C0 T0 := by
  have h : checkDivSet [(3, 10), (7, 1), (29, 1)] B0 8 C0 9270573 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma res7 : Residues B0 7 13 :=
  checkResidues_sound (ds := [1, 3, 9]) (by decide +kernel)

private lemma res29 : Residues B0 29 55 :=
  checkResidues_sound (ds := [1, 3, 7, 9, 21, 27]) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 4096 in
private lemma cert_ok : checkAll = true := by
  decide +kernel

private lemma checkLast_sound {chosen : List ℕ} {prev q f m S : ℕ}
    (hchk : checkLast chosen prev m S = true)
    (hdef : S < 2 * m)
    (hqp : q.Prime) (hq_lo : prev + 2 ≤ q) (hq_adm : admissible q = true)
    (hf : 1 ≤ f)
    (hsize : m * q ^ f ≤ limit)
    (habund : 2 * (m * q ^ f) < S * powerSum q f)
    (hprim : 2 ≤ f → S * (q + 1) < 2 * (m * q)) :
    2 * (m * q ^ f) + C0 ≤ S * powerSum q f ∨ GoodSig chosen (S * powerSum q f) := by
  have hnot_ge : ¬ 2 * m ≤ S := by omega
  simp only [checkLast, if_neg hnot_ge] at hchk
  by_cases hfk : fastKill chosen S
  · exact Or.inr (goodSig_mul (goodSig_of_fastKill hfk))
  · left
    simp only [hfk, Bool.false_eq_true, if_false] at hchk
    set D := 2 * m - S
    have hD_ge : C0 ≤ D := by
      by_contra! hlt
      simp [hlt] at hchk
    simp only [if_neg (not_lt_of_ge hD_ge)] at hchk
    have hm_lim : ¬ limit < m * (prev + 2) := by
      have : m * (prev + 2) ≤ m * q ^ f :=
        Nat.mul_le_mul_left m (le_trans hq_lo (Nat.le_self_pow (by omega) q))
      omega
    have hab2 : ¬ S * (prev + 2) ≤ 2 * m * (prev + 1) := by
      have hb := sigma_bound q f (prev + 2) hqp (by omega) hq_lo
      rw [powerSum_eq_sigma hqp] at hb
      have hmul : 2 * (m * q ^ f) * (prev + 1) < S * powerSum q f * (prev + 1) :=
        Nat.mul_lt_mul_of_pos_right habund (by omega)
      have hmul2 : S * powerSum q f * (prev + 1) ≤ S * (q ^ f * (prev + 2)) := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left S (by simpa [Nat.add_sub_cancel] using hb)
      have : 2 * m * (prev + 1) * q ^ f < S * (prev + 2) * q ^ f := by nlinarith
      have := Nat.lt_of_mul_lt_mul_right this
      omega
    simp only [hm_lim, hab2, decide_false, Bool.or_false, Bool.false_eq_true, if_false,
      Bool.and_eq_true] at hchk
    set k := S / D
    have h2m : 2 * m = S + D := by omega
    have hk_le : D * k ≤ S := Nat.mul_div_le S D
    have hk_lt : S < D * (k + 1) := by
      have hmod := Nat.div_add_mod S D
      have hlt := Nat.mod_lt S (by omega : 0 < D)
      dsimp [k]; rw [Nat.mul_add, mul_one]; omega
    by_cases hf1 : f = 1
    · subst hf1
      have hps1 : powerSum q 1 = q + 1 := by simp [powerSum]; omega
      rw [pow_one] at habund hsize ⊢
      rw [hps1] at habund ⊢
      have hq_le_k : q ≤ k := by
        by_contra! hgt
        have : D * (k + 1) ≤ D * q := Nat.mul_le_mul_left D hgt
        nlinarith
      rcases hq_le_k.eq_or_lt with rfl | hlt
      · have hw := hchk.1
        simp only [hq_lo, hq_adm, hsize, decide_true, and_self, ite_true] at hw
        simp only [wideExcess, Bool.or_eq_true, decide_eq_true_eq] at hw
        rcases hw with hle | hok
        · omega
        · exact hok
      · have hstep : D * (q + 1) ≤ S := (Nat.mul_le_mul_left D hlt).trans hk_le
        nlinarith
    · have hf_ge2 : 2 ≤ f := by omega
      have hq_gt_k : k < q := by
        by_contra! hle
        have : D * q ≤ S := (Nat.mul_le_mul_left D hle).trans hk_le
        have hp3 := hprim hf_ge2
        nlinarith
      have hq_le_k1 : q ≤ k + 1 := by
        by_contra! hgt
        have hDq : S < D * (q - 1) := lt_of_lt_of_le hk_lt (Nat.mul_le_mul_left D (by omega))
        have hps := powerSum_mul_sub q f hqp.one_lt.le
        have hmul1 : S * powerSum q f * (q - 1) + S = S * q ^ f * q := by
          calc S * powerSum q f * (q - 1) + S
              = S * (powerSum q f * (q - 1) + 1) := by ring
            _ = S * q ^ (f + 1) := by rw [hps]
            _ = S * q ^ f * q := by rw [pow_succ]; ring
        have hmul2 : 2 * (m * q ^ f) * (q - 1) =
            S * q ^ f * (q - 1) + D * (q - 1) * q ^ f := by
          calc 2 * (m * q ^ f) * (q - 1)
              = (2 * m) * q ^ f * (q - 1) := by ring
            _ = (S + D) * q ^ f * (q - 1) := by rw [h2m]
            _ = S * q ^ f * (q - 1) + D * (q - 1) * q ^ f := by ring
        have hqsplit : S * q ^ f * q = S * q ^ f * (q - 1) + S * q ^ f := by
          calc S * q ^ f * q = S * q ^ f * ((q - 1) + 1) := by congr 1; omega
            _ = S * q ^ f * (q - 1) + S * q ^ f := by ring
        have hgt_mul : S * q ^ f ≤ D * (q - 1) * q ^ f :=
          Nat.mul_le_mul_right (q ^ f) (le_of_lt hDq)
        have hlt_mul : S * powerSum q f * (q - 1) < 2 * (m * q ^ f) * (q - 1) := by
          nlinarith [habund]
        have : S * powerSum q f < 2 * (m * q ^ f) := Nat.lt_of_mul_lt_mul_right hlt_mul
        omega
      have hq_eq : q = k + 1 := by omega
      have hw := hchk.2
      rw [← hq_eq] at hw
      simp only [hq_lo, hq_adm, decide_true, and_self, ite_true] at hw
      have hsp := scanPowers_sound hqp.pos hf_ge2 hsize hw
      simp only [wideExcess, Bool.or_eq_true, decide_eq_true_eq] at hsp
      rcases hsp with hle | hok
      · omega
      · exact hok

private lemma checkTail_sound : ∀ {kr : ℕ} {chosen : List ℕ} {prev m S : ℕ} {ys : List (ℕ × ℕ)},
    kr = ys.length → 1 ≤ kr → 29 ≤ prev →
    TailValid (prev + 2) ys →
    (∀ y ∈ ys, m.Coprime y.1) →
    0 < m → sigma 1 m = S →
    (∀ d, d ∣ m * tailProd ys → d < m * tailProd ys → sigma 1 d < 2 * d) →
    m * tailProd ys ≤ limit →
    2 * (m * tailProd ys) < S * tailSigma ys →
    checkTail chosen prev kr m S = true →
    2 * (m * tailProd ys) + C0 ≤ S * tailSigma ys ∨
      GoodSig (ys.map Prod.fst ++ chosen) (S * tailSigma ys)
  | 0, _, _, _, _, _, _, hge, _, _, _, _, _, _, _, _, _ => by omega
  | 1, chosen, prev, m, S, ys, hlen, _, hprev, hval, hcop, hm_pos, hsig_m, hprim, hsize, habund, hchk => by
    rcases ys with _ | ⟨⟨q, f⟩, _ | _⟩
    · simp at hlen
    · simp only [TailValid, List.foldr_cons, List.foldr_nil] at hval
      rcases hval with ⟨hq_lo, _, hqp, _, hf, _⟩
      simp only [tailProd, tailSigma, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one] at hsize habund hprim ⊢
      have hqf_gt1 : 1 < q ^ f := by
        have : 31 ≤ q ^ f := le_trans (by omega) (Nat.le_self_pow (by omega) q)
        omega
      have hdef : S < 2 * m := by
        rw [← hsig_m]
        exact hprim m ⟨q ^ f, rfl⟩ (lt_mul_of_one_lt_right hm_pos hqf_gt1)
      have hprim1 : 2 ≤ f → S * (q + 1) < 2 * (m * q) := by
        intro hf2
        have hsig_mq : sigma 1 (m * q) = S * (q + 1) := by
          rw [isMultiplicative_sigma.map_mul_of_coprime (hcop (q, f) (by simp)), hsig_m]
          have := powerSum_eq_sigma hqp 1
          simp only [pow_one, powerSum] at this
          rw [this]; ring
        rw [← hsig_mq]
        apply hprim (m * q)
        · rcases dvd_pow_self q (by omega : f ≠ 0) with ⟨c, hc⟩
          exact ⟨c, by rw [hc]; ring⟩
        · have hlt : q < q ^ f := by
            calc q = q ^ 1 := (pow_one q).symm
              _ < q ^ f := Nat.pow_lt_pow_right hqp.one_lt (by omega)
          exact Nat.mul_lt_mul_of_pos_left hlt hm_pos
      rcases checkLast_sound hchk hdef hqp hq_lo (admissible_of_prime_ge31 hqp (by omega))
          hf hsize habund hprim1 with hwide | hgood
      · exact Or.inl hwide
      · right
        rcases hgood with h | h | h | ⟨p, hpm, hpd⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨p, by simp [hpm], hpd⟩))
    · simp at hlen
  | kr + 2, chosen, prev, m, S, ys, hlen, _, hprev, hval, hcop, hm_pos, hsig_m, hprim, hsize, habund, hchk => by
    rcases ys with _ | ⟨⟨q, f⟩, ys'⟩
    · simp at hlen
    · have hlen' : kr + 1 = ys'.length := by simp at hlen; omega
      simp only [TailValid, List.foldr_cons] at hval
      rcases hval with ⟨hq_lo, _, hqp, hqo, hf, hval'⟩
      have htp_eq : tailProd ((q, f) :: ys') = q ^ f * tailProd ys' := by simp [tailProd]
      have hts_eq : tailSigma ((q, f) :: ys') = powerSum q f * tailSigma ys' := by simp [tailSigma]
      have hqf_pos : 0 < q ^ f := Nat.pow_pos hqp.pos
      have htp'_pos : 0 < tailProd ys' := tailProd_pos hval'
      have htp'_gt1 : 1 < tailProd ys' := by
        have := oddProd_le_tailProd hval'
        rw [← hlen'] at this
        have hge : q + 2 ≤ oddProd (q + 2) (kr + 1) := by
          simp only [oddProd]
          exact Nat.le_mul_of_pos_right (q + 2) (oddProd_pos (by omega))
        omega
      have htp_gt1 : 1 < tailProd ((q, f) :: ys') := by
        rw [htp_eq]
        have : 1 ≤ q ^ f := hqf_pos
        nlinarith
      have hdef : S < 2 * m := by
        rw [← hsig_m]
        exact hprim m ⟨tailProd ((q, f) :: ys'), rfl⟩ (lt_mul_of_one_lt_right hm_pos htp_gt1)
      have hnot_ge : ¬ 2 * m ≤ S := by omega
      simp only [checkTail, if_neg hnot_ge] at hchk
      by_cases hfk : fastKill chosen S
      · right
        have hg : GoodSig chosen (S * tailSigma ((q, f) :: ys')) :=
          goodSig_mul (goodSig_of_fastKill hfk)
        rcases hg with h | h | h | ⟨p, hpm, hpd⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr ⟨p, by simp [hpm], hpd⟩))
      · simp only [hfk, Bool.false_eq_true, if_false] at hchk
        set D := 2 * m - S
        set near := S / D + 1
        set lo0 := max (prev + 2) near
        set lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
        have hdef_mq : S * (q + 1) < 2 * (m * q) := by
          have hsig_mq : sigma 1 (m * q) = S * (q + 1) := by
            rw [isMultiplicative_sigma.map_mul_of_coprime (hcop (q, f) (by simp)), hsig_m]
            have := powerSum_eq_sigma hqp 1
            simp only [pow_one, powerSum] at this
            rw [this]; ring
          rw [← hsig_mq]
          apply hprim (m * q)
          · rcases dvd_pow_self q (by omega : f ≠ 0) with ⟨c, hc⟩
            exact ⟨c * tailProd ys', by rw [htp_eq, hc]; ring⟩
          · have h1 : m * q ≤ m * q ^ f := Nat.mul_le_mul_left m (Nat.le_self_pow (by omega) q)
            have h2 : m * q ^ f < m * q ^ f * tailProd ys' :=
              lt_mul_of_one_lt_right (Nat.mul_pos hm_pos hqf_pos) htp'_gt1
            rw [htp_eq, ← mul_assoc]; exact lt_of_le_of_lt h1 h2
        have hq_ge_near : near ≤ q := by
          by_contra! hlt_n
          have hle_div : q ≤ S / D := by omega
          have hmul : D * q ≤ S := (Nat.mul_le_mul_left D hle_div).trans (Nat.mul_div_le S D)
          have h2m : 2 * m = S + D := by omega
          nlinarith
        have hlo_odd : lo % 2 = 1 := by
          dsimp [lo]; split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega
        have hlo_le_q : lo ≤ q := by
          have hq_odd : q % 2 = 1 := by rcases hqo with ⟨k, hk⟩; omega
          have hlo0_le : lo0 ≤ q := max_le hq_lo hq_ge_near
          dsimp [lo]; split <;> rename_i h <;> simp only [beq_iff_eq] at h <;> omega
        have hpar : (q - lo) % 2 = 0 := by
          have hq_odd : q % 2 = 1 := by rcases hqo with ⟨k, hk⟩; omega
          omega
        have hval_q : TailValid q ((q, f) :: ys') := by
          simp only [TailValid, List.foldr_cons]
          exact ⟨le_rfl, by omega, hqp, hqo, hf, hval'⟩
        have hsize_q : m * oddProd q (kr + 2) ≤ limit := by
          have := oddProd_le_tailProd hval_q
          rw [show ((q, f) :: ys').length = kr + 2 by simp [← hlen']] at this
          exact (Nat.mul_le_mul_left m this).trans hsize
        have hab_q : 2 * m * oddSubProd q (kr + 2) < S * oddProd q (kr + 2) := by
          have htb := tailSigma_bound (by omega : 2 ≤ q) hval_q
          rw [show ((q, f) :: ys').length = kr + 2 by simp [← hlen']] at htb
          have hmul : 2 * (m * tailProd ((q, f) :: ys')) * oddSubProd q (kr + 2) <
              S * tailSigma ((q, f) :: ys') * oddSubProd q (kr + 2) :=
            Nat.mul_lt_mul_of_pos_right habund (oddSubProd_pos (by omega))
          have hmul2 : S * tailSigma ((q, f) :: ys') * oddSubProd q (kr + 2) ≤
              S * (tailProd ((q, f) :: ys') * oddProd q (kr + 2)) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left S htb
          have : 2 * m * oddSubProd q (kr + 2) * tailProd ((q, f) :: ys') <
              S * oddProd q (kr + 2) * tailProd ((q, f) :: ys') := by nlinarith
          exact Nat.lt_of_mul_lt_mul_right this
        have hlo_ge2 : 2 ≤ lo := by
          have : prev + 2 ≤ lo0 := le_max_left _ _
          dsimp [lo]; split <;> omega
        have hstep := checkOddsWhile_sound hchk hlo_ge2 hlo_le_q hpar hsize_q hab_q
        rw [if_pos (admissible_of_prime_ge31 hqp (by omega))] at hstep
        have hmq_bound : m * q ^ f ≤ limit / oddProd (q + 2) (kr + 1) := by
          apply Nat.le_div_iff_mul_le (oddProd_pos (by omega)) |>.mpr
          have hop := oddProd_le_tailProd hval'
          rw [← hlen'] at hop
          calc m * q ^ f * oddProd (q + 2) (kr + 1)
              ≤ m * q ^ f * tailProd ys' := Nat.mul_le_mul_left _ hop
            _ = m * tailProd ((q, f) :: ys') := by rw [htp_eq]; ring
            _ ≤ limit := hsize
        have hrec_chk := scanPowers_sound hqp.pos hf hmq_bound hstep
        have hcop' : ∀ y ∈ ys', (m * q ^ f).Coprime y.1 := by
          intro y hy
          have hmy := hcop y (by simp [hy])
          have hqy : q < y.1 := by
            have : ∀ {c : ℕ} {l : List (ℕ × ℕ)}, TailValid c l → ∀ z ∈ l, c ≤ z.1 := by
              intro c l hv
              induction l generalizing c with
              | nil => intro z hz; cases hz
              | cons a l ihl =>
                simp only [TailValid, List.foldr_cons] at hv
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hzl
                · exact hv.1
                · exact le_trans (by omega) (ihl hv.2.2.2.2.2 z hzl)
            have := this hval' y hy
            omega
          have hyp : y.1.Prime := by
            have : ∀ {c : ℕ} {l : List (ℕ × ℕ)}, TailValid c l → ∀ z ∈ l, z.1.Prime := by
              intro c l hv
              induction l generalizing c with
              | nil => intro z hz; cases hz
              | cons a l ihl =>
                simp only [TailValid, List.foldr_cons] at hv
                intro z hz
                rcases List.mem_cons.mp hz with rfl | hzl
                · exact hv.2.2.1
                · exact ihl hv.2.2.2.2.2 z hzl
            exact this hval' y hy
          exact hmy.mul_left (((Nat.coprime_primes hqp hyp).mpr (by omega)).pow_left f)
        have hsig_mqf : sigma 1 (m * q ^ f) = S * powerSum q f := by
          rw [isMultiplicative_sigma.map_mul_of_coprime ((hcop (q, f) (by simp)).pow_right f),
            hsig_m, powerSum_eq_sigma hqp]
        have hprim' : ∀ d, d ∣ m * q ^ f * tailProd ys' → d < m * q ^ f * tailProd ys' →
            sigma 1 d < 2 * d := by
          intro d hd hlt'
          rw [mul_assoc, ← htp_eq] at hd hlt'
          exact hprim d hd hlt'
        have hsize' : m * q ^ f * tailProd ys' ≤ limit := by
          rw [mul_assoc, ← htp_eq]; exact hsize
        have habund' : 2 * (m * q ^ f * tailProd ys') < S * powerSum q f * tailSigma ys' := by
          rw [mul_assoc, ← htp_eq, mul_assoc, ← hts_eq]; exact habund
        have hres := checkTail_sound hlen' (by omega) (by omega) hval' hcop'
          (Nat.mul_pos hm_pos hqf_pos) hsig_mqf hprim' hsize' habund' hrec_chk
        rw [mul_assoc, ← htp_eq, mul_assoc, ← hts_eq] at hres
        rcases hres with hwide | hgood
        · exact Or.inl hwide
        · right
          rcases hgood with h | h | h | ⟨p, hpm, hpd⟩
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr (Or.inl h))
          · refine Or.inr (Or.inr (Or.inr ⟨p, ?_, hpd⟩))
            simp only [List.map_cons, List.cons_append, List.mem_append, List.mem_cons] at hpm ⊢
            tauto

set_option maxHeartbeats 0 in
theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2_H2_R1_H3_R1.H1 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, _⟩
    rcases x0 with ⟨p3, e3⟩; rcases x1 with ⟨p7, e7⟩; rcases x2 with ⟨p29, e29⟩
    have hp3 : p3 = 3 := h0.2.1.symm; have he3 : e3 = 10 := (h0.2.2.2 rfl).symm
    have hp7 : p7 = 7 := h1.2.1.symm; have he7 : 1 ≤ e7 := h1.2.2.1
    have hp29 : p29 = 29 := h2.2.1.symm; have he29 : 1 ≤ e29 := h2.2.2.1
    subst hp3; subst he3; subst hp7; subst hp29
    let m0 := 3 ^ 10 * 7 ^ e7 * 29 ^ e29
    let S0 := powerSum 3 10 * powerSum 7 e7 * powerSum 29 e29
    have hn_eq : n = m0 * tailProd ys := by
      dsimp only [n, m0, tailProd]
      rw [List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      ring
    have hval : TailValid 31 ys := hfold
    have hsig_eq : sigma 1 n = S0 * tailSigma ys := by
      dsimp only [n]
      rw [sigma_list _ hprimes hpw, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rw [powerSum_eq_sigma (by decide : Nat.Prime 3),
        powerSum_eq_sigma (by decide : Nat.Prime 7),
        powerSum_eq_sigma (by decide : Nat.Prime 29)]
      have hys_sig : (ys.map fun x => sigma 1 (x.1 ^ x.2)).prod = tailSigma ys := by
        dsimp [tailSigma]
        congr 1
        apply List.map_congr_left
        intro y hy
        exact powerSum_eq_sigma (hprimes y (by simp [hy])) y.2
      rw [hys_sig]
      dsimp [S0]; ring
    have hsig_m0 : sigma 1 m0 = S0 := by
      have hc1 : (3 ^ 10).Coprime (7 ^ e7) :=
        (((Nat.coprime_primes (by decide) (by decide)).mpr (by omega)).pow_left _).pow_right _
      have hc2 : (3 ^ 10 * 7 ^ e7).Coprime (29 ^ e29) :=
        ((((Nat.coprime_primes (by decide) (by decide)).mpr (by omega)).pow_left _).mul_left
          (((Nat.coprime_primes (by decide) (by decide)).mpr (by omega)).pow_left _)).pow_right _
      dsimp only [m0, S0]
      rw [isMultiplicative_sigma.map_mul_of_coprime hc2,
        isMultiplicative_sigma.map_mul_of_coprime hc1,
        powerSum_eq_sigma (by decide : Nat.Prime 3),
        powerSum_eq_sigma (by decide : Nat.Prime 7),
        powerSum_eq_sigma (by decide : Nat.Prime 29)]
    have hcop_m0 : ∀ y ∈ ys, m0.Coprime y.1 := by
      intro y hy
      have hyp : y.1.Prime := hprimes y (by simp [hy])
      have hy31 : 31 ≤ y.1 := by
        have : ∀ {c : ℕ} {l : List (ℕ × ℕ)}, TailValid c l → ∀ z ∈ l, c ≤ z.1 := by
          intro c l hv
          induction l generalizing c with
          | nil => intro z hz; cases hz
          | cons a l ihl =>
            simp only [TailValid, List.foldr_cons] at hv
            intro z hz
            rcases List.mem_cons.mp hz with rfl | hzl
            · exact hv.1
            · exact le_trans (by omega) (ihl hv.2.2.2.2.2 z hzl)
        exact this hval y hy
      dsimp only [m0]
      exact ((((Nat.coprime_primes (by decide : Nat.Prime 3) hyp).mpr (by omega)).pow_left _).mul_left
        (((Nat.coprime_primes (by decide : Nat.Prime 7) hyp).mpr (by omega)).pow_left _)).mul_left
        (((Nat.coprime_primes (by decide : Nat.Prime 29) hyp).mpr (by omega)).pow_left _)
    have hlim : m0 * tailProd ys ≤ limit := by dsimp [limit]; rw [hn_eq] at hlt; omega
    have habund : 2 * (m0 * tailProd ys) < S0 * tailSigma ys := by
      have h := Nat.abundant_iff_sum_divisors.mp hweird.1
      rw [← sigma_one_apply, hsig_eq, hn_eq] at h
      exact h
    -- Extract checkTail [] 29 6 m0 S0 = true from cert_ok
    have hm0_lim : m0 ≤ limit / oddProd 31 6 := by
      apply Nat.le_div_iff_mul_le (oddProd_pos (by omega)) |>.mpr
      have hop := oddProd_le_tailProd hval
      rw [hlen] at hop
      exact (Nat.mul_le_mul_left m0 hop).trans hlim
    have htail_chk : checkTail [] 29 6 m0 S0 = true := by
      set b := limit / oddProd 31 6
      have h7_lim : 3 ^ 10 * 7 ^ e7 ≤ b / 29 := by
        apply Nat.le_div_iff_mul_le (by decide : 0 < 29) |>.mpr
        have h29 : 29 ≤ 29 ^ e29 := Nat.le_self_pow (by omega) 29
        calc 3 ^ 10 * 7 ^ e7 * 29 ≤ 3 ^ 10 * 7 ^ e7 * 29 ^ e29 := Nat.mul_le_mul_left _ h29
          _ = m0 := rfl
          _ ≤ b := hm0_lim
      have s7 := scanPowers_sound (by decide : 0 < 7) he7 h7_lim cert_ok
      exact scanPowers_sound (by decide : 0 < 29) he29 hm0_lim s7
    have hprim_m : ∀ d, d ∣ m0 * tailProd ys → d < m0 * tailProd ys → sigma 1 d < 2 * d := by
      intro d hd hlt'
      rw [← hn_eq] at hd hlt'
      exact deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt'⟩))
    have hE_or_good := checkTail_sound hlen.symm (by omega) (by omega) hval hcop_m0
      (by dsimp [m0]; positivity) hsig_m0 hprim_m hlim habund htail_chk
    -- Propagate covering B0 -> m0 -> n (SIZE_AUTOMATIC!)
    let K0 := 7 ^ (e7 - 1) * 29 ^ (e29 - 1)
    have hm0_B0 : m0 = B0 * K0 := by
      dsimp [m0, B0, K0]
      have h7 : 7 * 7 ^ (e7 - 1) = 7 ^ e7 := by
        rw [← pow_succ', show e7 - 1 + 1 = e7 by omega]
      have h29 : 29 * 29 ^ (e29 - 1) = 29 ^ e29 := by
        rw [← pow_succ', show e29 - 1 + 1 = e29 by omega]
      calc 3 ^ 10 * 7 ^ e7 * 29 ^ e29
          = 3 ^ 10 * (7 * 7 ^ (e7 - 1)) * (29 * 29 ^ (e29 - 1)) := by rw [h7, h29]
        _ = 11986947 * (7 ^ (e7 - 1) * 29 ^ (e29 - 1)) := by ring
    have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
    have hcov0 : Covered m0.properDivisors C0 (T0 * K0) := by
      have c1 := cover_mul_pow (by decide : 0 < B0) (by decide : 0 < 7) res7 baseCover (by decide) (e7 - 1)
      have hm1' : 0 < B0 * 7 ^ (e7 - 1) := Nat.mul_pos (by decide : 0 < B0) (by positivity)
      have c2 := cover_mul_pow hm1' (by decide : 0 < 29)
        (residues_mono (dvd_mul_right B0 _) hm1' res29) c1
        (by have : 1 ≤ 7 ^ (e7 - 1) := Nat.pow_pos (by omega)
            have : 29 * C0 + 55 ≤ T0 + 1 := by decide
            nlinarith) (e29 - 1)
      rw [hm0_B0]; simpa only [K0, mul_assoc] using c2
    -- Unpack ys = [y1, y2, y3, y4, y5, y6] for clean 6-step covering propagation
    rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | ⟨⟨q6, f6⟩, _ | _⟩⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [TailValid, List.foldr_cons, List.foldr_nil] at hval
      rcases hval with ⟨hq1_lo, _, hq1p, _, hf1,
        hq2_lo, _, hq2p, _, hf2,
        hq3_lo, _, hq3p, _, hf3,
        hq4_lo, _, hq4p, _, hf4,
        hq5_lo, _, hq5p, _, hf5,
        hq6_lo, _, hq6p, _, hf6, _⟩
      have hq1_p : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
      have hq2_p : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
      have hq3_p : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
      have hq4_p : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
      have hq5_p : q5 ≤ q5 ^ f5 := Nat.le_self_pow (by omega) q5
      have hq6_p : q6 ≤ q6 ^ f6 := Nat.le_self_pow (by omega) q6
      let K1 := K0 * q1 ^ f1
      let K2 := K1 * q2 ^ f2
      let K3 := K2 * q3 ^ f3
      let K4 := K3 * q4 ^ f4
      let K5 := K4 * q5 ^ f5
      let K6 := K5 * q6 ^ f6
      let m1 := m0 * q1 ^ f1
      let m2 := m1 * q2 ^ f2
      let m3 := m2 * q3 ^ f3
      let m4 := m3 * q4 ^ f4
      let m5 := m4 * q5 ^ f5
      let m6 := m5 * q6 ^ f6
      have hn_m6 : n = m6 := by
        rw [hn_eq]; dsimp [m6, m5, m4, m3, m2, m1, tailProd]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
      have hn_B0K6 : n = B0 * K6 := by
        rw [hn_m6]; dsimp [m6, m5, m4, m3, m2, m1, K6, K5, K4, K3, K2, K1]; rw [hm0_B0]; ring
      have hstep_mid : ∀ q K : ℕ, 31 ≤ q → 31 ≤ K → B0 * K * (q * q) < 10 ^ 21 →
          q * (C0 + 1) + C0 ≤ T0 * K + 2 := by
        intro q K hq31 hK31 hsq
        have h29 : (29 * q) * (29 * q) < (T0 * K) * (T0 * K) := by
          have h1 : B0 * K * ((29 * q) * (29 * q)) < 841 * 10 ^ 21 := by
            calc B0 * K * ((29 * q) * (29 * q)) = 841 * (B0 * K * (q * q)) := by ring
              _ < 841 * 10 ^ 21 := Nat.mul_lt_mul_of_pos_left hsq (by decide)
          have h2 : 841 * 10 ^ 21 ≤ B0 * T0 * T0 * (31 * 31 * 31) := by dsimp [B0, T0]; decide
          have h3 : 31 * 31 * 31 ≤ K * K * K :=
            Nat.mul_le_mul (Nat.mul_le_mul hK31 hK31) hK31
          have h4 : B0 * K * ((29 * q) * (29 * q)) < B0 * K * ((T0 * K) * (T0 * K)) := by
            calc B0 * K * ((29 * q) * (29 * q)) < 841 * 10 ^ 21 := h1
              _ ≤ B0 * T0 * T0 * (31 * 31 * 31) := h2
              _ ≤ B0 * T0 * T0 * (K * K * K) := Nat.mul_le_mul_left _ h3
              _ = B0 * K * ((T0 * K) * (T0 * K)) := by ring
          exact Nat.lt_of_mul_lt_mul_left h4
        have hlt29 : 29 * q < T0 * K := by
          by_contra! hge
          have := Nat.mul_le_mul hge hge
          omega
        dsimp [C0]; omega
      have hq1_step : q1 * (C0 + 1) + C0 ≤ T0 * K0 + 2 := by
        have hq1_6 : B0 * (q1 * q1 * q1 * q1 * q1 * q1) < 10 ^ 21 := by
          have h1 : q1 * q1 * q1 * q1 * q1 * q1 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6 :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              hq1_p (le_trans (by omega) hq2_p)) (le_trans (by omega) hq3_p))
              (le_trans (by omega) hq4_p)) (le_trans (by omega) hq5_p)) (le_trans (by omega) hq6_p)
          have h2 : B0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) ≤ n := by
            rw [hn_B0K6]
            have hK0_ge1 : 1 ≤ K0 := hK0_pos
            calc B0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6)
                ≤ B0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6) * K0 :=
                  Nat.le_mul_of_pos_right _ hK0_ge1
              _ = B0 * K6 := by dsimp [K6, K5, K4, K3, K2, K1]; ring
          exact lt_of_le_of_lt ((Nat.mul_le_mul_left B0 h1).trans h2) hlt
        have hq1_le : q1 ≤ 209 := by
          by_contra! hbig
          have hge : 210 ≤ q1 := by omega
          have : 11986947 * (210 * 210 * 210 * 210 * 210 * 210) ≤
              B0 * (q1 * q1 * q1 * q1 * q1 * q1) := by
            dsimp only [B0]
            exact Nat.mul_le_mul_left 11986947 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hge hge) hge) hge) hge) hge)
          omega
        have hTle : T0 ≤ T0 * K0 := Nat.le_mul_of_pos_right T0 hK0_pos
        dsimp [C0, T0] at hTle ⊢; omega
      have hq2_step : q2 * (C0 + 1) + C0 ≤ T0 * K1 + 2 := by
        apply hstep_mid q2 K1 (by omega)
        · exact le_trans hq1_lo (le_trans hq1_p (Nat.le_mul_of_pos_left _ hK0_pos))
        · have h1 : q2 * q2 ≤ q2 ^ f2 * q6 ^ f6 := Nat.mul_le_mul hq2_p (le_trans (by omega) hq6_p)
          have hmid : 1 ≤ q3 ^ f3 * q4 ^ f4 * q5 ^ f5 :=
            Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq3p.pos) (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos)
          have h2 : B0 * K1 * (q2 * q2) ≤ n := by
            rw [hn_B0K6]
            calc B0 * K1 * (q2 * q2)
                ≤ B0 * K1 * (q2 ^ f2 * q6 ^ f6) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
                  (Nat.mul_le_mul_left _ h1).trans (Nat.le_mul_of_pos_right _ hmid)
              _ = B0 * K6 := by dsimp [K6, K5, K4, K3, K2]; ring
          exact lt_of_le_of_lt h2 hlt
      have hq3_step : q3 * (C0 + 1) + C0 ≤ T0 * K2 + 2 := by
        apply hstep_mid q3 K2 (by omega)
        · exact le_trans hq1_lo (le_trans hq1_p (le_trans (Nat.le_mul_of_pos_left _ hK0_pos)
            (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2p.pos))))
        · have h1 : q3 * q3 ≤ q3 ^ f3 * q6 ^ f6 := Nat.mul_le_mul hq3_p (le_trans (by omega) hq6_p)
          have hmid : 1 ≤ q4 ^ f4 * q5 ^ f5 := Nat.mul_pos (Nat.pow_pos hq4p.pos) (Nat.pow_pos hq5p.pos)
          have h2 : B0 * K2 * (q3 * q3) ≤ n := by
            rw [hn_B0K6]
            calc B0 * K2 * (q3 * q3)
                ≤ B0 * K2 * (q3 ^ f3 * q6 ^ f6) * (q4 ^ f4 * q5 ^ f5) :=
                  (Nat.mul_le_mul_left _ h1).trans (Nat.le_mul_of_pos_right _ hmid)
              _ = B0 * K6 := by dsimp [K6, K5, K4, K3]; ring
          exact lt_of_le_of_lt h2 hlt
      have hq4_step : q4 * (C0 + 1) + C0 ≤ T0 * K3 + 2 := by
        apply hstep_mid q4 K3 (by omega)
        · exact le_trans hq1_lo (le_trans hq1_p (le_trans (Nat.le_mul_of_pos_left _ hK0_pos)
            (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2p.pos))
              (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3p.pos)))))
        · have h1 : q4 * q4 ≤ q4 ^ f4 * q6 ^ f6 := Nat.mul_le_mul hq4_p (le_trans (by omega) hq6_p)
          have hmid : 1 ≤ q5 ^ f5 := Nat.pow_pos hq5p.pos
          have h2 : B0 * K3 * (q4 * q4) ≤ n := by
            rw [hn_B0K6]
            calc B0 * K3 * (q4 * q4)
                ≤ B0 * K3 * (q4 ^ f4 * q6 ^ f6) * q5 ^ f5 :=
                  (Nat.mul_le_mul_left _ h1).trans (Nat.le_mul_of_pos_right _ hmid)
              _ = B0 * K6 := by dsimp [K6, K5, K4]; ring
          exact lt_of_le_of_lt h2 hlt
      have hq5_step : q5 * (C0 + 1) + C0 ≤ T0 * K4 + 2 := by
        apply hstep_mid q5 K4 (by omega)
        · exact le_trans hq1_lo (le_trans hq1_p (le_trans (Nat.le_mul_of_pos_left _ hK0_pos)
            (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq2p.pos))
              (le_trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq3p.pos))
                (Nat.le_mul_of_pos_right _ (Nat.pow_pos hq4p.pos))))))
        · have h1 : q5 * q5 ≤ q5 ^ f5 * q6 ^ f6 := Nat.mul_le_mul hq5_p (le_trans (by omega) hq6_p)
          have h2 : B0 * K4 * (q5 * q5) ≤ n := by
            rw [hn_B0K6]
            calc B0 * K4 * (q5 * q5) ≤ B0 * K4 * (q5 ^ f5 * q6 ^ f6) := Nat.mul_le_mul_left _ h1
              _ = B0 * K6 := by dsimp [K6, K5]; ring
          exact lt_of_le_of_lt h2 hlt
      have hq6_step : q6 * (C0 + 1) + C0 ≤ T0 * K5 + 2 := by
        have hK5_ge : 51666615 ≤ K5 := by
          have h1 : 31 ≤ q1 ^ f1 := le_trans hq1_lo hq1_p
          have h2 : 33 ≤ q2 ^ f2 := le_trans (by omega) hq2_p
          have h3 : 35 ≤ q3 ^ f3 := le_trans (by omega) hq3_p
          have h4 : 37 ≤ q4 ^ f4 := le_trans (by omega) hq4_p
          have h5 : 39 ≤ q5 ^ f5 := le_trans (by omega) hq5_p
          have h0 : 1 ≤ K0 := hK0_pos
          calc 51666615 = 1 * 31 * 33 * 35 * 37 * 39 := by norm_num
            _ ≤ K0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2) h3) h4) h5
            _ = K5 := rfl
        have hB0K5q6 : B0 * K5 * q6 < 10 ^ 21 := by
          have : B0 * K5 * q6 ≤ n := by
            rw [hn_B0K6]
            calc B0 * K5 * q6 ≤ B0 * K5 * q6 ^ f6 := Nat.mul_le_mul_left _ hq6_p
              _ = B0 * K6 := by dsimp [K6]; ring
          exact lt_of_le_of_lt this hlt
        have h29 : B0 * K5 * (29 * q6) < B0 * K5 * (T0 * K5) := by
          have h1 : B0 * K5 * (29 * q6) < 29 * 10 ^ 21 := by
            calc B0 * K5 * (29 * q6) = 29 * (B0 * K5 * q6) := by ring
              _ < 29 * 10 ^ 21 := Nat.mul_lt_mul_of_pos_left hB0K5q6 (by decide)
          have h2 : 29 * 10 ^ 21 ≤ B0 * T0 * (51666615 * 51666615) := by dsimp [B0, T0]; decide
          have h3 : 51666615 * 51666615 ≤ K5 * K5 := Nat.mul_le_mul hK5_ge hK5_ge
          calc B0 * K5 * (29 * q6) < 29 * 10 ^ 21 := h1
            _ ≤ B0 * T0 * (51666615 * 51666615) := h2
            _ ≤ B0 * T0 * (K5 * K5) := Nat.mul_le_mul_left _ h3
            _ = B0 * K5 * (T0 * K5) := by ring
        have : 29 * q6 < T0 * K5 := Nat.lt_of_mul_lt_mul_left h29
        dsimp [C0]; omega
      have hnd_cop : ∀ {a p : ℕ}, p.Prime → a.Coprime p → ¬ p ∣ a :=
        fun hp hc => hp.coprime_iff_not_dvd.mp hc.symm
      have hc1 : m0.Coprime q1 := hcop_m0 (q1, f1) (by simp)
      have hc2 : m1.Coprime q2 :=
        (hcop_m0 (q2, f2) (by simp)).mul_left (((Nat.coprime_primes hq1p hq2p).mpr (by omega)).pow_left f1)
      have hc3 : m2.Coprime q3 :=
        ((hcop_m0 (q3, f3) (by simp)).mul_left (((Nat.coprime_primes hq1p hq3p).mpr (by omega)).pow_left f1)).mul_left
          (((Nat.coprime_primes hq2p hq3p).mpr (by omega)).pow_left f2)
      have hc4 : m3.Coprime q4 :=
        (((hcop_m0 (q4, f4) (by simp)).mul_left (((Nat.coprime_primes hq1p hq4p).mpr (by omega)).pow_left f1)).mul_left
          (((Nat.coprime_primes hq2p hq4p).mpr (by omega)).pow_left f2)).mul_left
          (((Nat.coprime_primes hq3p hq4p).mpr (by omega)).pow_left f3)
      have hc5 : m4.Coprime q5 :=
        ((((hcop_m0 (q5, f5) (by simp)).mul_left (((Nat.coprime_primes hq1p hq5p).mpr (by omega)).pow_left f1)).mul_left
          (((Nat.coprime_primes hq2p hq5p).mpr (by omega)).pow_left f2)).mul_left
          (((Nat.coprime_primes hq3p hq5p).mpr (by omega)).pow_left f3)).mul_left
          (((Nat.coprime_primes hq4p hq5p).mpr (by omega)).pow_left f4)
      have hc6 : m5.Coprime q6 :=
        (((((hcop_m0 (q6, f6) (by simp)).mul_left (((Nat.coprime_primes hq1p hq6p).mpr (by omega)).pow_left f1)).mul_left
          (((Nat.coprime_primes hq2p hq6p).mpr (by omega)).pow_left f2)).mul_left
          (((Nat.coprime_primes hq3p hq6p).mpr (by omega)).pow_left f3)).mul_left
          (((Nat.coprime_primes hq4p hq6p).mpr (by omega)).pow_left f4)).mul_left
          (((Nat.coprime_primes hq5p hq6p).mpr (by omega)).pow_left f5)
      have hm0_pos : 0 < m0 := by dsimp [m0]; positivity
      have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (Nat.pow_pos hq1p.pos)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
      have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hq4p.pos)
      have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (Nat.pow_pos hq5p.pos)
      have hcov1 : Covered m1.properDivisors C0 (T0 * K1) := by
        simpa only [K1, mul_assoc] using cover_mul_fresh_pow hm0_pos hq1p.pos (hnd_cop hq1p hc1) hcov0 hq1_step f1
      have hcov2 : Covered m2.properDivisors C0 (T0 * K2) := by
        simpa only [K2, mul_assoc] using cover_mul_fresh_pow hm1_pos hq2p.pos (hnd_cop hq2p hc2) hcov1 hq2_step f2
      have hcov3 : Covered m3.properDivisors C0 (T0 * K3) := by
        simpa only [K3, mul_assoc] using cover_mul_fresh_pow hm2_pos hq3p.pos (hnd_cop hq3p hc3) hcov2 hq3_step f3
      have hcov4 : Covered m4.properDivisors C0 (T0 * K4) := by
        simpa only [K4, mul_assoc] using cover_mul_fresh_pow hm3_pos hq4p.pos (hnd_cop hq4p hc4) hcov3 hq4_step f4
      have hcov5 : Covered m5.properDivisors C0 (T0 * K5) := by
        simpa only [K5, mul_assoc] using cover_mul_fresh_pow hm4_pos hq5p.pos (hnd_cop hq5p hc5) hcov4 hq5_step f5
      have hcov6 : Covered n.properDivisors C0 (T0 * K6) := by
        rw [hn_m6]
        simpa only [K6, mul_assoc] using cover_mul_fresh_pow hm5_pos hq6p.pos (hnd_cop hq6p hc6) hcov5 hq6_step f6
      -- Upper bound sigma 1 n - 2 * n <= T0 * K6
      have hE_upper : sigma 1 n - 2 * n ≤ T0 * K6 := by
        have hb3 := sigma_bound 3 10 3 (by decide) (by omega) le_rfl
        have hb7 := sigma_bound 7 e7 7 (by decide) (by omega) le_rfl
        have hb29 := sigma_bound 29 e29 29 (by decide) (by omega) le_rfl
        rw [powerSum_eq_sigma (by decide : Nat.Prime 3)] at hb3
        rw [powerSum_eq_sigma (by decide : Nat.Prime 7)] at hb7
        rw [powerSum_eq_sigma (by decide : Nat.Prime 29)] at hb29
        have hS0_b : S0 * (2 * 6 * 28) ≤ m0 * (3 * 7 * 29) :=
          bound_mul (bound_mul hb3 hb7) hb29
        have htb := tailSigma_bound (by omega : 2 ≤ 31) hfold
        rw [hlen] at htb
        have hall := bound_mul hS0_b htb
        rw [← hsig_eq, ← hn_eq] at hall
        have hcoeff : B0 * (3 * 7 * 29 * oddProd 31 6) ≤
            (2 * B0 + T0) * (2 * 6 * 28 * oddSubProd 31 6) := by
          dsimp [B0, T0, oddProd, oddSubProd]; decide
        have hsig_le : sigma 1 n * (2 * 6 * 28 * oddSubProd 31 6) ≤
            (2 * B0 + T0) * K6 * (2 * 6 * 28 * oddSubProd 31 6) := by
          calc sigma 1 n * (2 * 6 * 28 * oddSubProd 31 6)
              ≤ B0 * K6 * (3 * 7 * 29 * oddProd 31 6) := by rw [← hn_B0K6]; exact hall
            _ = B0 * (3 * 7 * 29 * oddProd 31 6) * K6 := by ring
            _ ≤ (2 * B0 + T0) * (2 * 6 * 28 * oddSubProd 31 6) * K6 := Nat.mul_le_mul_right K6 hcoeff
            _ = (2 * B0 + T0) * K6 * (2 * 6 * 28 * oddSubProd 31 6) := by ring
        have hsig_le' : sigma 1 n ≤ (2 * B0 + T0) * K6 :=
          Nat.le_of_mul_le_mul_right hsig_le (by dsimp [oddSubProd]; decide)
        have hsplit : (2 * B0 + T0) * K6 = 2 * (B0 * K6) + T0 * K6 := by ring
        rw [hsplit, ← hn_B0K6] at hsig_le'; omega
      -- Lower bound: sigma 1 n - 2 * n = 21 or C0 <= sigma 1 n - 2 * n
      have hE_cases : sigma 1 n - 2 * n = 21 ∨ C0 ≤ sigma 1 n - 2 * n := by
        rw [hsig_eq, hn_eq]
        rcases hE_or_good with hwide | hgood
        · exact Or.inr (by omega)
        · have hE_pos : 0 < S0 * tailSigma [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)] -
              2 * (m0 * tailProd [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)]) := by omega
          rcases hgood with h27 | h29 | h21 | ⟨q, hqm, hqd⟩
          · have h27n : 27 ∣ m0 * tailProd [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)] := by
              rw [← hn_eq, hn_B0K6]; dsimp [B0]; exact ⟨443961 * K6, by ring⟩
            rcases h27 with ⟨a, ha⟩; rcases h27n with ⟨b, hb⟩; right; dsimp [C0]; omega
          · have h29n : 29 ∣ m0 * tailProd [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)] := by
              rw [← hn_eq, hn_B0K6]; dsimp [B0]; exact ⟨413343 * K6, by ring⟩
            rcases h29 with ⟨a, ha⟩; rcases h29n with ⟨b, hb⟩; right; dsimp [C0]; omega
          · have h21n : 21 ∣ m0 * tailProd [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)] := by
              rw [← hn_eq, hn_B0K6]; dsimp [B0]; exact ⟨570807 * K6, by ring⟩
            rcases h21 with ⟨a, ha⟩; rcases h21n with ⟨b, hb⟩; dsimp [C0]; omega
          · simp only [List.append_nil, List.map_cons, List.map_nil, List.mem_cons,
              List.not_mem_nil, or_false] at hqm
            have hqn : q ∣ m0 * tailProd [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)] ∧ 31 ≤ q := by
              rw [← hn_eq, hn_m6]
              rcases hqm with hq | hq | hq | hq | hq | hq
              · rw [hq]; rcases dvd_pow_self q1 (by omega : f1 ≠ 0) with ⟨c, hc⟩
                exact ⟨⟨m0 * c * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6, by dsimp [m6, m5, m4, m3, m2, m1]; rw [hc]; ring⟩, hq1_lo⟩
              · rw [hq]; rcases dvd_pow_self q2 (by omega : f2 ≠ 0) with ⟨c, hc⟩
                exact ⟨⟨m0 * q1 ^ f1 * c * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * q6 ^ f6, by dsimp [m6, m5, m4, m3, m2, m1]; rw [hc]; ring⟩, by omega⟩
              · rw [hq]; rcases dvd_pow_self q3 (by omega : f3 ≠ 0) with ⟨c, hc⟩
                exact ⟨⟨m0 * q1 ^ f1 * q2 ^ f2 * c * q4 ^ f4 * q5 ^ f5 * q6 ^ f6, by dsimp [m6, m5, m4, m3, m2, m1]; rw [hc]; ring⟩, by omega⟩
              · rw [hq]; rcases dvd_pow_self q4 (by omega : f4 ≠ 0) with ⟨c, hc⟩
                exact ⟨⟨m0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * c * q5 ^ f5 * q6 ^ f6, by dsimp [m6, m5, m4, m3, m2, m1]; rw [hc]; ring⟩, by omega⟩
              · rw [hq]; rcases dvd_pow_self q5 (by omega : f5 ≠ 0) with ⟨c, hc⟩
                exact ⟨⟨m0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * c * q6 ^ f6, by dsimp [m6, m5, m4, m3, m2, m1]; rw [hc]; ring⟩, by omega⟩
              · rw [hq]; rcases dvd_pow_self q6 (by omega : f6 ≠ 0) with ⟨c, hc⟩
                exact ⟨⟨m0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 * c, by dsimp [m6, m5, m4, m3, m2, m1]; rw [hc]; ring⟩, by omega⟩
            have hqE : q ∣ S0 * tailSigma [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)] -
                2 * (m0 * tailProd [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)]) :=
              Nat.dvd_sub hqd (dvd_mul_of_dvd_right hqn.1 2)
            have : q ≤ S0 * tailSigma [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)] -
                2 * (m0 * tailProd [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5), (q6, f6)]) :=
              Nat.le_of_dvd hE_pos hqE
            right; dsimp [C0]; omega
      -- Conclude n.Pseudoperfect
      have hpp : n.Pseudoperfect := by
        apply pp_of_sum hweird.1
        rcases hE_cases with hE21 | hE27
        · refine ⟨{21}, ?_, by rw [hE21]; decide⟩
          intro d hd
          simp only [Finset.mem_singleton] at hd
          subst hd
          have hK6_pos : 0 < K6 :=
            Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hK0_pos
              (Nat.pow_pos hq1p.pos)) (Nat.pow_pos hq2p.pos)) (Nat.pow_pos hq3p.pos))
              (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos)) (Nat.pow_pos hq6p.pos)
          refine Nat.mem_properDivisors.mpr ⟨?_, by rw [hn_B0K6]; dsimp [B0]; omega⟩
          rw [hn_B0K6]; dsimp [B0]; exact ⟨570807 * K6, by ring⟩
        · exact hcov6 (sigma 1 n - 2 * n) hE27 hE_upper
      exact hweird.2 hpp
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470Target4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H3_R2_H2_R1_H3_R1.H1 :=
  OMA.Erdos470Target4.solve
