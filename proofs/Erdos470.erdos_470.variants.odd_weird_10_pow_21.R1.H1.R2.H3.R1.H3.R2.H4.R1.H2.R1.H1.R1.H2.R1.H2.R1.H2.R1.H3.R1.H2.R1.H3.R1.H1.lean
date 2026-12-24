import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
import Mathlib

namespace OMA.Erdos470S15T4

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

private lemma one_lt_mul_pos {a b : ℕ} (ha : 1 < a) (hb : 0 < b) : 1 < a * b :=
  lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a hb)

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

private lemma powerSum_mul_sub (p e : ℕ) (hp : 1 ≤ p) :
    powerSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  rw [powerSum_eq_sum]
  have hg := geom_sum_mul_of_one_le hp (e + 1)
  have hpos : 0 < p ^ (e + 1) := Nat.pow_pos (by omega)
  omega

private lemma powerSum_odd_of_odd_even {p : ℕ} (hp : Odd p) : ∀ k : ℕ,
    Odd (powerSum p (2 * k)) ∧ Even (powerSum p (2 * k + 1))
  | 0 => by
    simp only [powerSum]
    refine ⟨⟨0, by simp⟩, ?_⟩
    rcases hp with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  | k + 1 => by
    have ih := powerSum_odd_of_odd_even hp k
    have h2k2 : powerSum p (2 * (k + 1)) = powerSum p (2 * k + 1) * p + 1 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, powerSum]
    have hodd : Odd (powerSum p (2 * (k + 1))) := by
      rw [h2k2]
      rcases ih.2 with ⟨a, ha⟩
      exact ⟨a * p, by rw [ha]; ring⟩
    have h2k3 : powerSum p (2 * (k + 1) + 1) = powerSum p (2 * (k + 1)) * p + 1 := rfl
    have heven : Even (powerSum p (2 * (k + 1) + 1)) := by
      rw [h2k3]
      rcases hodd with ⟨a, ha⟩
      rcases hp with ⟨b, hb⟩
      exact ⟨2 * a * b + a + b + 1, by rw [ha, hb]; ring⟩
    exact ⟨hodd, heven⟩

private lemma two_dvd_sigma_of_odd {p e : ℕ} (hp : p.Prime) (hpo : Odd p) (he : e % 2 = 1) :
    2 ∣ sigma 1 (p ^ e) := by
  rw [powerSum_eq_sigma hp]
  have heq : e = 2 * (e / 2) + 1 := by omega
  rw [heq]
  rcases (powerSum_odd_of_odd_even hpo (e / 2)).2 with ⟨a, ha⟩
  exact ⟨a, by omega⟩

private lemma prod_bound_of_not_four_dvd {M : ℕ} (hM : 1 ≤ M) :
    ∀ (l : List (ℕ × ℕ × ℕ × ℕ)),
      (∀ x ∈ l, x.1.Prime ∧ Odd x.1 ∧ x.2.2.1 ≤ x.1 ∧ x.2.2.1 ≤ M ∧
        (x.2.1 % 2 = 0 → x.2.2.2 ≤ x.2.1) ∧ (x.2.1 % 2 = 1 → x.2.2.2 ≤ x.2.1 + 1)) →
      (¬ 2 ∣ (l.map fun x => sigma 1 (x.1 ^ x.2.1)).prod →
        (l.map fun x => x.2.2.1 ^ x.2.2.2).prod ≤ (l.map fun x => x.1 ^ x.2.1).prod) ∧
      (¬ 4 ∣ (l.map fun x => sigma 1 (x.1 ^ x.2.1)).prod →
        (l.map fun x => x.2.2.1 ^ x.2.2.2).prod ≤ M * (l.map fun x => x.1 ^ x.2.1).prod)
  | [], _ => ⟨fun _ => le_rfl, fun _ => by simp; exact hM⟩
  | (p, e, c, ee) :: tl, hl => by
    have hhd := hl (p, e, c, ee) (List.mem_cons_self ..)
    have htl := prod_bound_of_not_four_dvd hM tl (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    rcases hhd with ⟨hp, hpo, hcp, hcM, hev, hod⟩
    simp only [List.map_cons, List.prod_cons]
    by_cases he : e % 2 = 0
    · have hpow : c ^ ee ≤ p ^ e :=
        le_trans (Nat.pow_le_pow_left hcp ee) (Nat.pow_le_pow_right hp.pos (hev he))
      refine ⟨fun h2 => ?_, fun h4 => ?_⟩
      · have h2tl : ¬ 2 ∣ (tl.map fun x => sigma 1 (x.1 ^ x.2.1)).prod :=
          fun h => h2 (dvd_mul_of_dvd_right h _)
        exact Nat.mul_le_mul hpow (htl.1 h2tl)
      · have h4tl : ¬ 4 ∣ (tl.map fun x => sigma 1 (x.1 ^ x.2.1)).prod :=
          fun h => h4 (dvd_mul_of_dvd_right h _)
        calc c ^ ee * (tl.map fun x => x.2.2.1 ^ x.2.2.2).prod
            ≤ p ^ e * (M * (tl.map fun x => x.1 ^ x.2.1).prod) := Nat.mul_le_mul hpow (htl.2 h4tl)
          _ = M * (p ^ e * (tl.map fun x => x.1 ^ x.2.1).prod) := by ring
    · have he1 : e % 2 = 1 := by omega
      have h2p : 2 ∣ sigma 1 (p ^ e) := two_dvd_sigma_of_odd hp hpo he1
      refine ⟨fun h2 => absurd (dvd_mul_of_dvd_left h2p _) h2, fun h4 => ?_⟩
      have h2tl : ¬ 2 ∣ (tl.map fun x => sigma 1 (x.1 ^ x.2.1)).prod := by
        intro h
        rcases h2p with ⟨a, ha⟩
        rcases h with ⟨b, hb⟩
        exact h4 ⟨a * b, by rw [ha, hb]; ring⟩
      have hpow : c ^ ee ≤ M * p ^ e := by
        by_cases hc0 : c = 0
        · subst hc0
          rcases (show ee = 0 ∨ 1 ≤ ee by omega) with rfl | hee
          · have : 0 < M * p ^ e := Nat.mul_pos hM (Nat.pow_pos hp.pos); simp; omega
          · rw [zero_pow (by omega)]; exact Nat.zero_le _
        · calc c ^ ee ≤ c ^ (e + 1) := Nat.pow_le_pow_right (by omega) (hod he1)
            _ = c * c ^ e := by rw [pow_succ']
            _ ≤ M * p ^ e := Nat.mul_le_mul hcM (Nat.pow_le_pow_left hcp e)
      calc c ^ ee * (tl.map fun x => x.2.2.1 ^ x.2.2.2).prod
          ≤ (M * p ^ e) * (tl.map fun x => x.1 ^ x.2.1).prod := Nat.mul_le_mul hpow (htl.1 h2tl)
        _ = M * (p ^ e * (tl.map fun x => x.1 ^ x.2.1).prod) := by ring

private lemma excess_ge_of_ge_pow2 {m S q C f : ℕ} (hq : 1 ≤ q) (hf : 2 ≤ f)
    (h2 : 2 * (m * q ^ 2) + C ≤ S * powerSum q 2) :
    2 * (m * q ^ f) + C ≤ S * powerSum q f := by
  obtain ⟨t, rfl⟩ : ∃ t, f = 2 + t := ⟨f - 2, by omega⟩
  clear hf
  induction t with
  | zero => simpa using h2
  | succ t ih =>
    rw [show 2 + (t + 1) = (2 + t) + 1 by omega, pow_succ, powerSum]
    have hmul := Nat.mul_le_mul_right q ih
    have hCq : C ≤ C * q := Nat.le_mul_of_pos_right C (by omega)
    calc 2 * (m * (q ^ (2 + t) * q)) + C
        ≤ (2 * (m * q ^ (2 + t)) + C) * q := by nlinarith
      _ ≤ S * powerSum q (2 + t) * q := hmul
      _ ≤ S * (powerSum q (2 + t) * q + 1) := by nlinarith

private lemma deficit_of_gt_near {m S q f : ℕ}
    (hS : S < 2 * m) (hq3 : 3 ≤ q) (hq : S / (2 * m - S) + 2 ≤ q) (_hf : 1 ≤ f) :
    S * powerSum q f ≤ 2 * (m * q ^ f) := by
  set D1 := 2 * m - S
  have h2m : 2 * m = S + D1 := by omega
  have hD1_pos : 0 < D1 := by omega
  have hq1 : 1 ≤ q - 1 := by omega
  have hps : powerSum q f * (q - 1) + 1 = q ^ f * q := by
    simpa only [pow_succ] using powerSum_mul_sub q f (by omega)
  set k := S / D1
  have hk_lt : S < D1 * (k + 1) := by
    have h1 : D1 * k + S % D1 = S := Nat.div_add_mod S D1
    have h2 : S % D1 < D1 := Nat.mod_lt S hD1_pos
    have h3 : D1 * (k + 1) = D1 * k + D1 := by ring
    omega
  have hSq : S * q ^ f ≤ D1 * (q - 1) * q ^ f := by
    apply Nat.mul_le_mul_right
    have : D1 * (k + 1) ≤ D1 * (q - 1) := Nat.mul_le_mul_left D1 (by omega)
    omega
  have hscaled : (S * powerSum q f) * (q - 1) ≤ 2 * (m * q ^ f) * (q - 1) := by
    have h1 : S * powerSum q f * (q - 1) + S = S * q ^ f * q := by
      calc S * powerSum q f * (q - 1) + S
          = S * (powerSum q f * (q - 1) + 1) := by ring
        _ = S * (q ^ f * q) := by rw [hps]
        _ = S * q ^ f * q := by ring
    have h2 : S * q ^ f * q = S * q ^ f * (q - 1) + S * q ^ f := by
      calc S * q ^ f * q = S * q ^ f * ((q - 1) + 1) := congrArg (S * q ^ f * ·) (by omega)
        _ = S * q ^ f * (q - 1) + S * q ^ f := by ring
    have h3 : 2 * (m * q ^ f) * (q - 1) = S * q ^ f * (q - 1) + D1 * q ^ f * (q - 1) := by
      calc 2 * (m * q ^ f) * (q - 1)
          = (2 * m) * q ^ f * (q - 1) := by ring
        _ = (S + D1) * q ^ f * (q - 1) := by rw [h2m]
        _ = S * q ^ f * (q - 1) + D1 * q ^ f * (q - 1) := by ring
    nlinarith
  exact Nat.le_of_mul_le_mul_right hscaled hq1

private lemma q_ub_of_ab2 {m S q : ℕ} (hS : S < 2 * m) (hq : 2 ≤ q)
    (hab : 2 * m * (q - 1) * (q + 1) < S * q * (q + 2)) :
    q ≤ (2 * S) / (2 * m - S) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hab
  set D := 2 * m - S
  have h2m : 2 * m = S + D := by omega
  have hD : 0 < D := by omega
  have hpoly : (t + 1) * (t + 3) + 1 = (t + 2) * (t + 2) := by ring
  have hdiff : D * t * (t + 2) < 2 * S * (t + 2) := by
    have h1 : 2 * m * t * (t + 1 + 1) = S * (t * (t + 2)) + D * t * (t + 2) := by
      have := congrArg (· * (t * (t + 2))) h2m; rw [Nat.add_mul] at this; linarith
    have h2 : S * (t + 1) * (t + 1 + 2) + S * 1 = S * (t * (t + 2)) + 2 * S * (t + 2) := by
      have := congrArg (S * ·) hpoly; linarith
    omega
  have hlt : D * t < 2 * S := Nat.lt_of_mul_lt_mul_right hdiff
  have hdiv : t ≤ (2 * S) / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact le_of_lt hlt)
  omega

private lemma q_ub_of_ab3 {m S q : ℕ} (hS : S < 2 * m) (hq : 2 ≤ q)
    (hab : 2 * m * (q - 1) * (q + 1) * (q + 3) < S * q * (q + 2) * (q + 4)) :
    q ≤ (3 * S) / (2 * m - S) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hab
  set D := 2 * m - S
  have h2m : 2 * m = S + D := by omega
  have hD : 0 < D := by omega
  have hpoly : (t + 1) * (t + 3) * (t + 5) + (3 * t + 9) = (t + 3) * (t + 2) * (t + 4) := by ring
  have hdiff : D * t * ((t + 2) * (t + 4)) < 3 * S * ((t + 2) * (t + 4)) := by
    have h1 : 2 * m * t * (t + 1 + 1) * (t + 1 + 3) =
        S * (t * (t + 2) * (t + 4)) + D * t * ((t + 2) * (t + 4)) := by
      have := congrArg (· * (t * (t + 2) * (t + 4))) h2m; rw [Nat.add_mul] at this; linarith
    have h2 : S * (t + 1) * (t + 1 + 2) * (t + 1 + 4) + S * (3 * t + 9) =
        S * (t * (t + 2) * (t + 4)) + 3 * S * ((t + 2) * (t + 4)) := by
      have := congrArg (S * ·) hpoly; linarith
    omega
  have hlt : D * t < 3 * S := Nat.lt_of_mul_lt_mul_right hdiff
  have hdiv : t ≤ (3 * S) / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact le_of_lt hlt)
  omega

private lemma q_ub_of_ab4 {m S q : ℕ} (hS : S < 2 * m) (hq : 2 ≤ q)
    (hab : 2 * m * (q - 1) * (q + 1) * (q + 3) * (q + 5) < S * q * (q + 2) * (q + 4) * (q + 6)) :
    q ≤ (4 * S) / (2 * m - S) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hab
  set D := 2 * m - S
  have h2m : 2 * m = S + D := by omega
  have hD : 0 < D := by omega
  have hpoly : (t + 1) * (t + 3) * (t + 5) * (t + 7) + (6 * t ^ 2 + 48 * t + 87) =
      (t + 4) * (t + 2) * (t + 4) * (t + 6) := by ring
  have hdiff : D * t * ((t + 2) * (t + 4) * (t + 6)) < 4 * S * ((t + 2) * (t + 4) * (t + 6)) := by
    have h1 : 2 * m * t * (t + 1 + 1) * (t + 1 + 3) * (t + 1 + 5) =
        S * (t * (t + 2) * (t + 4) * (t + 6)) + D * t * ((t + 2) * (t + 4) * (t + 6)) := by
      have := congrArg (· * (t * (t + 2) * (t + 4) * (t + 6))) h2m; rw [Nat.add_mul] at this; linarith
    have h2 : S * (t + 1) * (t + 1 + 2) * (t + 1 + 4) * (t + 1 + 6) + S * (6 * t ^ 2 + 48 * t + 87) =
        S * (t * (t + 2) * (t + 4) * (t + 6)) + 4 * S * ((t + 2) * (t + 4) * (t + 6)) := by
      have := congrArg (S * ·) hpoly; linarith
    omega
  have hlt : D * t < 4 * S := Nat.lt_of_mul_lt_mul_right hdiff
  have hdiv : t ≤ (4 * S) / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact le_of_lt hlt)
  omega

private lemma q_ub_of_ab5 {m S q : ℕ} (hS : S < 2 * m) (hq : 2 ≤ q)
    (hab : 2 * m * (q - 1) * (q + 1) * (q + 3) * (q + 5) * (q + 7) <
      S * q * (q + 2) * (q + 4) * (q + 6) * (q + 8)) :
    q ≤ (5 * S) / (2 * m - S) + 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 1 := ⟨q - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hab
  set D := 2 * m - S
  have h2m : 2 * m = S + D := by omega
  have hD : 0 < D := by omega
  have hpoly : (t + 1) * (t + 3) * (t + 5) * (t + 7) * (t + 9) +
      (10 * t ^ 3 + 150 * t ^ 2 + 695 * t + 975) =
      (t + 5) * (t + 2) * (t + 4) * (t + 6) * (t + 8) := by ring
  have hdiff : D * t * ((t + 2) * (t + 4) * (t + 6) * (t + 8)) <
      5 * S * ((t + 2) * (t + 4) * (t + 6) * (t + 8)) := by
    have h1 : 2 * m * t * (t + 1 + 1) * (t + 1 + 3) * (t + 1 + 5) * (t + 1 + 7) =
        S * (t * (t + 2) * (t + 4) * (t + 6) * (t + 8)) +
        D * t * ((t + 2) * (t + 4) * (t + 6) * (t + 8)) := by
      have := congrArg (· * (t * (t + 2) * (t + 4) * (t + 6) * (t + 8))) h2m; rw [Nat.add_mul] at this; linarith
    have h2 : S * (t + 1) * (t + 1 + 2) * (t + 1 + 4) * (t + 1 + 6) * (t + 1 + 8) +
        S * (10 * t ^ 3 + 150 * t ^ 2 + 695 * t + 975) =
        S * (t * (t + 2) * (t + 4) * (t + 6) * (t + 8)) +
        5 * S * ((t + 2) * (t + 4) * (t + 6) * (t + 8)) := by
      have := congrArg (S * ·) hpoly; linarith
    omega
  have hlt : D * t < 5 * S := Nat.lt_of_mul_lt_mul_right hdiff
  have hdiv : t ≤ (5 * S) / D := (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact le_of_lt hlt)
  omega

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

private def checkStepSplitStop (step : ℕ) (stop check : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, _, count => count == 0
  | depth + 1, cur, count =>
    if count == 0 || stop cur then true
    else if count == 1 then check cur
    else
      let half := count / 2
      checkStepSplitStop step stop check depth cur half &&
      checkStepSplitStop step stop check depth (cur + step * half) (count - half)

private lemma checkStepSplitStop_sound {step : ℕ} {stop check : ℕ → Bool}
    (hmono : ∀ a b, a ≤ b → stop a = true → stop b = true) :
    ∀ {depth cur count i : ℕ},
      checkStepSplitStop step stop check depth cur count = true →
      i < count →
      stop (cur + step * i) = false →
      check (cur + step * i) = true
  | 0, _, count, i, h, hi, _ => by
    simp [checkStepSplitStop] at h; omega
  | depth + 1, cur, count, i, h, hi, hns => by
    simp only [checkStepSplitStop] at h
    have hstop : stop cur = false := by
      cases hs : stop cur
      · rfl
      · exfalso
        have := hmono cur (cur + step * i) (by omega) hs
        rw [this] at hns; cases hns
    have hc0 : (count == 0) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hc0, hstop, Bool.or_self, Bool.false_eq_true, if_false] at h
    split_ifs at h with hc1
    · simp only [beq_iff_eq] at hc1
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using h
    · simp only [Bool.and_eq_true] at h
      set half := count / 2
      by_cases hlt : i < half
      · exact checkStepSplitStop_sound hmono h.1 hlt hns
      · have hrec := checkStepSplitStop_sound hmono h.2 (i := i - half) (by omega)
          (by
            have : cur + step * half + step * (i - half) = cur + step * i := by
              rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (le_of_not_gt hlt)]
            rwa [this])
        have : cur + step * half + step * (i - half) = cur + step * i := by
          rw [add_assoc, ← Nat.mul_add, Nat.add_sub_of_le (le_of_not_gt hlt)]
        rwa [this] at hrec

private def limit : ℕ := 10 ^ 21 - 1
private def B0 : ℕ := 2079
private def T0 : ℕ := 1734
private def C0 : ℕ := 27

private def fastSqrtHi (n hi1 : ℕ) : ℕ :=
  if hi1 * hi1 ≤ n then hi1
  else if n < 1024 * 1024 then min hi1 1024
  else if n < 4096 * 4096 then min hi1 4096
  else if n < 16384 * 16384 then min hi1 16384
  else if n < 65536 * 65536 then min hi1 65536
  else if n < 262144 * 262144 then min hi1 262144
  else if n < 524288 * 524288 then min hi1 524288
  else if n < 1048576 * 1048576 then min hi1 1048576
  else hi1

private lemma le_fastSqrtHi {n hi1 q : ℕ} (hq2 : q * q ≤ n) (hq1 : q ≤ hi1) :
    q ≤ fastSqrtHi n hi1 := by
  dsimp only [fastSqrtHi]
  split_ifs <;> first | exact hq1 | (apply le_min hq1; nlinarith)

private def fastCbrtHi (n hi1 : ℕ) : ℕ :=
  if hi1 * hi1 * hi1 ≤ n then hi1
  else if n < 256 * 256 * 256 then min hi1 256
  else if n < 1024 * 1024 * 1024 then min hi1 1024
  else if n < 4096 * 4096 * 4096 then min hi1 4096
  else if n < 16384 * 16384 * 16384 then min hi1 16384
  else if n < 32768 * 32768 * 32768 then min hi1 32768
  else hi1

private lemma le_fastCbrtHi {n hi1 q : ℕ} (hq3 : q * q * q ≤ n) (hq1 : q ≤ hi1) :
    q ≤ fastCbrtHi n hi1 := by
  dsimp only [fastCbrtHi]
  have hle : ∀ c : ℕ, n < c * c * c → q ≤ c := by
    intro c hc; by_contra! h
    have : c * c * c ≤ q * q * q := Nat.mul_le_mul (Nat.mul_le_mul h.le h.le) h.le
    omega
  split_ifs <;> first | exact hq1 | exact le_min hq1 (hle _ (by assumption))

private def adm (p : ℕ) : Bool :=
  Nat.gcd p 6469693230 == 1

private def adm30 (p : ℕ) : Bool :=
  Nat.gcd p 215656441 == 1

private lemma adm_of_prime_ge31 {p : ℕ} (hp : p.Prime) (h31 : 31 ≤ p) :
    adm p = true := by
  have hcp : ∀ q : ℕ, q.Prime → q < 31 → p.Coprime q := fun q hqp hqlt =>
    (Nat.coprime_primes hp hqp).mpr (by omega)
  have h : p.Coprime (2 * 3 * 5 * 7 * 11 * 13 * 17 * 19 * 23 * 29) :=
    (((((((((hcp 2 (by decide) (by omega)).mul_right (hcp 3 (by decide) (by omega))).mul_right
      (hcp 5 (by decide) (by omega))).mul_right (hcp 7 (by decide) (by omega))).mul_right
      (hcp 11 (by decide) (by omega))).mul_right (hcp 13 (by decide) (by omega))).mul_right
      (hcp 17 (by decide) (by omega))).mul_right (hcp 19 (by decide) (by omega))).mul_right
      (hcp 23 (by decide) (by omega))).mul_right (hcp 29 (by decide) (by omega))
  simpa [adm, Nat.Coprime] using h

private lemma adm30_of_prime_ge31 {p : ℕ} (hp : p.Prime) (h31 : 31 ≤ p) :
    adm30 p = true := by
  have hcp : ∀ q : ℕ, q.Prime → q < 31 → p.Coprime q := fun q hqp hqlt =>
    (Nat.coprime_primes hp hqp).mpr (by omega)
  have h : p.Coprime (7 * 11 * 13 * 17 * 19 * 23 * 29) :=
    ((((((hcp 7 (by decide) (by omega)).mul_right (hcp 11 (by decide) (by omega))).mul_right
      (hcp 13 (by decide) (by omega))).mul_right (hcp 17 (by decide) (by omega))).mul_right
      (hcp 19 (by decide) (by omega))).mul_right (hcp 23 (by decide) (by omega))).mul_right
      (hcp 29 (by decide) (by omega))
  simpa [adm30, Nat.Coprime] using h

private lemma prime_mod30_cases {q : ℕ} (hq : q.Prime) (h31 : 31 ≤ q) :
    q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 11 ∨ q % 30 = 13 ∨
    q % 30 = 17 ∨ q % 30 = 19 ∨ q % 30 = 23 ∨ q % 30 = 29 := by
  have hnd : ∀ p : ℕ, p.Prime → p < 31 → q % p ≠ 0 := by
    intro p hp hplt hmod
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero hmod)
    omega
  have h2 := hnd 2 (by decide) (by omega)
  have h3 := hnd 3 (by decide) (by omega)
  have h5 := hnd 5 (by decide) (by omega)
  have hq30 : q = 30 * (q / 30) + q % 30 := (Nat.div_add_mod q 30).symm
  have hlt30 : q % 30 < 30 := Nat.mod_lt q (by omega)
  set r := q % 30
  interval_cases r <;> omega

private lemma prime_mod3_eq_one_of_not_nine_dvd {q S : ℕ} (hq : q.Prime) (h31 : 31 ≤ q)
    (hS3 : S % 3 = 0) (hnot9 : ¬ 9 ∣ S * (q + 1)) : q % 3 = 1 := by
  have h3_ne0 : q % 3 ≠ 0 := by
    intro h0
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  by_contra hne1
  have h3_q : 3 ∣ q + 1 := Nat.dvd_of_mod_eq_zero (by omega)
  have h3_S : 3 ∣ S := Nat.dvd_of_mod_eq_zero hS3
  rcases h3_S with ⟨a, ha⟩; rcases h3_q with ⟨b, hb⟩
  exact hnot9 ⟨a * b, by rw [ha, hb]; ring⟩

private def checkWheel30 (stop f : ℕ → Bool) (depth lo hi : ℕ) : Bool :=
  if hi < lo then true
  else
    let b0 := (lo / 30) * 30
    let cnt := hi / 30 - lo / 30 + 1
    checkStepSplitStop 30 stop
      (fun b =>
        (if b + 1 < lo then true else f (b + 1)) &&
        (if b + 7 < lo then true else f (b + 7)) &&
        (if b + 11 < lo then true else f (b + 11)) &&
        (if b + 13 < lo then true else f (b + 13)) &&
        (if b + 17 < lo then true else f (b + 17)) &&
        (if b + 19 < lo then true else f (b + 19)) &&
        (if b + 23 < lo then true else f (b + 23)) &&
        (if b + 29 < lo then true else f (b + 29)))
      depth b0 cnt

private lemma checkWheel30_sound {stop f : ℕ → Bool}
    (hmono : ∀ a b, a ≤ b → stop a = true → stop b = true)
    {depth lo hi q : ℕ}
    (hchk : checkWheel30 stop f depth lo hi = true)
    (hqp : q.Prime) (h31 : 31 ≤ q) (hlo : lo ≤ q) (hhi : q ≤ hi)
    (hns : stop q = false) : f q = true := by
  have hnot : ¬ hi < lo := by omega
  simp only [checkWheel30, if_neg hnot] at hchk
  set i := q / 30 - lo / 30
  have hi_lt : i < hi / 30 - lo / 30 + 1 := by dsimp [i]; omega
  have hb_eq : lo / 30 * 30 + 30 * i = (q / 30) * 30 := by dsimp [i]; omega
  have hns_b : stop (lo / 30 * 30 + 30 * i) = false := by
    cases hs : stop (lo / 30 * 30 + 30 * i)
    · rfl
    · exfalso
      have hle : lo / 30 * 30 + 30 * i ≤ q := by rw [hb_eq]; omega
      have := hmono _ _ hle hs
      rw [this] at hns; cases hns
  have hblk := checkStepSplitStop_sound hmono hchk hi_lt hns_b
  rw [hb_eq] at hblk
  simp only [Bool.and_eq_true] at hblk
  rcases prime_mod30_cases hqp h31 with hr | hr | hr | hr | hr | hr | hr | hr
  · have hq_eq : q / 30 * 30 + 1 = q := by omega
    have h1 := hblk.1.1.1.1.1.1.1; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 7 = q := by omega
    have h1 := hblk.1.1.1.1.1.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 11 = q := by omega
    have h1 := hblk.1.1.1.1.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 13 = q := by omega
    have h1 := hblk.1.1.1.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 17 = q := by omega
    have h1 := hblk.1.1.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 19 = q := by omega
    have h1 := hblk.1.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 23 = q := by omega
    have h1 := hblk.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 29 = q := by omega
    have h1 := hblk.2; rwa [hq_eq, if_neg (by omega)] at h1

private def checkWheel30_6 (stop f : ℕ → Bool) (depth lo hi : ℕ) : Bool :=
  if hi < lo then true
  else
    let b0 := (lo / 30) * 30
    let cnt := hi / 30 - lo / 30 + 1
    checkStepSplitStop 30 stop
      (fun b =>
        (if b + 1 < lo then true else f (b + 1)) &&
        (if b + 7 < lo then true else f (b + 7)) &&
        (if b + 13 < lo then true else f (b + 13)) &&
        (if b + 19 < lo then true else f (b + 19)))
      depth b0 cnt

private lemma checkWheel30_6_sound {stop f : ℕ → Bool}
    (hmono : ∀ a b, a ≤ b → stop a = true → stop b = true)
    {depth lo hi q : ℕ}
    (hchk : checkWheel30_6 stop f depth lo hi = true)
    (hqp : q.Prime) (h31 : 31 ≤ q) (hq3 : q % 3 = 1) (hlo : lo ≤ q) (hhi : q ≤ hi)
    (hns : stop q = false) : f q = true := by
  have hnot : ¬ hi < lo := by omega
  simp only [checkWheel30_6, if_neg hnot] at hchk
  set i := q / 30 - lo / 30
  have hi_lt : i < hi / 30 - lo / 30 + 1 := by dsimp [i]; omega
  have hb_eq : lo / 30 * 30 + 30 * i = (q / 30) * 30 := by dsimp [i]; omega
  have hns_b : stop (lo / 30 * 30 + 30 * i) = false := by
    cases hs : stop (lo / 30 * 30 + 30 * i)
    · rfl
    · exfalso
      have hle : lo / 30 * 30 + 30 * i ≤ q := by rw [hb_eq]; omega
      have := hmono _ _ hle hs
      rw [this] at hns; cases hns
  have hblk := checkStepSplitStop_sound hmono hchk hi_lt hns_b
  rw [hb_eq] at hblk
  simp only [Bool.and_eq_true] at hblk
  have hcases : q % 30 = 1 ∨ q % 30 = 7 ∨ q % 30 = 13 ∨ q % 30 = 19 := by
    have := prime_mod30_cases hqp h31; omega
  rcases hcases with hr | hr | hr | hr
  · have hq_eq : q / 30 * 30 + 1 = q := by omega
    have h1 := hblk.1.1.1; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 7 = q := by omega
    have h1 := hblk.1.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 13 = q := by omega
    have h1 := hblk.1.2; rwa [hq_eq, if_neg (by omega)] at h1
  · have hq_eq : q / 30 * 30 + 19 = q := by omega
    have h1 := hblk.2; rwa [hq_eq, if_neg (by omega)] at h1

private def fastKill0 (S : ℕ) : Bool :=
  (S % 9 == 0) || (Nat.gcd S 77 != 1)

private def fastKill1 (q1 S : ℕ) : Bool :=
  fastKill0 S || (S % q1 == 0)

private def fastKill2 (q1 q2 S : ℕ) : Bool :=
  fastKill1 q1 S || (S % q2 == 0)

private def fastKill3 (q1 q2 q3 S : ℕ) : Bool :=
  fastKill2 q1 q2 S || (S % q3 == 0)

private def fastKill4 (q1 q2 q3 q4 S : ℕ) : Bool :=
  fastKill3 q1 q2 q3 S || (S % q4 == 0)

private def checkLastCore (q4 m S : ℕ) : Bool :=
  if 2 * m ≤ S then true
  else
    let D := 2 * m - S
    if D < C0 then false
    else if limit < m * (q4 + 2) || S * (q4 + 2) ≤ 2 * m * (q4 + 1) then true
    else
      let r := S % D
      let k := S / D
      (if r == 2 || r == 6 || r == 26 then
        !(decide (q4 + 2 ≤ k) && decide (m * k ≤ limit) && adm k)
      else true) &&
      (if r * (k + 2) < D + C0 && m * (k + 1) * (k + 1) ≤ limit &&
          q4 + 2 ≤ k + 1 && adm (k + 1) then false
      else true)

private def checkLast (q1 q2 q3 q4 m S : ℕ) : Bool :=
  if fastKill4 q1 q2 q3 q4 S then true else checkLastCore q4 m S

private def checkQ3 (q1 q2 q3 m3 S3 : ℕ) : Bool :=
  if 2 * m3 ≤ S3 || S3 * (q3 + 2) * (q3 + 4) ≤ 2 * m3 * (q3 + 1) * (q3 + 3) ||
      fastKill3 q1 q2 q3 S3 then true
  else
    let D3 := 2 * m3 - S3
    let lo := max (q3 + 2) (S3 / D3 + 1)
    let hi1 := (2 * S3) / D3 + 1
    let hi := fastSqrtHi (limit / m3) hi1
    let hi2 := fastCbrtHi (limit / m3) hi1
    let f2ok := checkWheel30
      (fun b => decide (limit < m3 * b * b * (b + 2)))
      (fun q4 =>
        if adm30 q4 && 2 * m3 * (q4 - 1) * (q4 + 1) < S3 * q4 * (q4 + 2) then
          scanPowers 6 q4 m3 S3 (limit / (q4 + 2)) 2 (checkLast q1 q2 q3 q4)
        else true)
      16 lo hi2
    let f1body := fun q4 =>
      if adm30 q4 then
        if (S3 % 3 != 0 && (q4 + 1) % 9 == 0) || Nat.gcd (q4 + 1) 77 != 1 ||
           (q4 + 1) % q1 == 0 || (q4 + 1) % q2 == 0 || (q4 + 1) % q3 == 0 || S3 % q4 == 0 then true
        else if 2 * m3 * (q4 - 1) * (q4 + 1) < S3 * q4 * (q4 + 2) then
          checkLastCore q4 (m3 * q4) (S3 * (q4 + 1))
        else true
      else true
    let f1ok :=
      if S3 % 3 == 0 then
        checkWheel30_6 (fun b => decide (limit < m3 * b * (b + 2))) f1body 16 lo hi
      else
        checkWheel30 (fun b => decide (limit < m3 * b * (b + 2))) f1body 16 lo hi
    f2ok && f1ok

private def checkQ2 (q1 q2 m2 S2 : ℕ) : Bool :=
  if 2 * m2 ≤ S2 || S2 * (q2 + 2) * (q2 + 4) * (q2 + 6) ≤ 2 * m2 * (q2 + 1) * (q2 + 3) * (q2 + 5) ||
      fastKill2 q1 q2 S2 then true
  else
    let D2 := 2 * m2 - S2
    let lo := max (q2 + 2) (S2 / D2 + 1)
    let hi1 := (3 * S2) / D2 + 1
    let hi := fastCbrtHi (limit / m2) hi1
    let f2ok := checkWheel30
      (fun b => decide (limit < m2 * b * b * (b + 2) * (b + 4)))
      (fun q3 =>
        if adm30 q3 && 2 * m2 * (q3 - 1) * (q3 + 1) * (q3 + 3) < S2 * q3 * (q3 + 2) * (q3 + 4) then
          scanPowers 6 q3 m2 S2 (limit / ((q3 + 2) * (q3 + 4))) 2 (checkQ3 q1 q2 q3)
        else true)
      11 lo hi
    let f1body := fun q3 =>
      if adm30 q3 then
        if (S2 % 3 != 0 && (q3 + 1) % 9 == 0) || Nat.gcd (q3 + 1) 77 != 1 ||
           (q3 + 1) % q1 == 0 || (q3 + 1) % q2 == 0 || S2 % q3 == 0 then true
        else if 2 * m2 * (q3 - 1) * (q3 + 1) * (q3 + 3) < S2 * q3 * (q3 + 2) * (q3 + 4) then
          checkQ3 q1 q2 q3 (m2 * q3) (S2 * (q3 + 1))
        else true
      else true
    let f1ok :=
      if S2 % 3 == 0 then
        checkWheel30_6 (fun b => decide (limit < m2 * b * (b + 2) * (b + 4))) f1body 11 lo hi
      else
        checkWheel30 (fun b => decide (limit < m2 * b * (b + 2) * (b + 4))) f1body 11 lo hi
    f2ok && f1ok

private def checkQ1 (q1 m1 S1 : ℕ) : Bool :=
  if 2 * m1 ≤ S1 ||
      S1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) ≤ 2 * m1 * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7) ||
      fastKill1 q1 S1 then true
  else
    let D1 := 2 * m1 - S1
    let lo := max (q1 + 2) (S1 / D1 + 1)
    let hi := (4 * S1) / D1 + 1
    let f2ok := checkWheel30
      (fun b => decide (limit < m1 * b * b * (b + 2) * (b + 4) * (b + 6)))
      (fun q2 =>
        if adm30 q2 &&
            2 * m1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (q2 + 5) < S1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) then
          scanPowers 6 q2 m1 S1 (limit / ((q2 + 2) * (q2 + 4) * (q2 + 6))) 2 (checkQ2 q1 q2)
        else true)
      8 lo hi
    let f1body := fun q2 =>
      if adm30 q2 then
        if (S1 % 3 != 0 && (q2 + 1) % 9 == 0) || Nat.gcd (q2 + 1) 77 != 1 ||
           (q2 + 1) % q1 == 0 || S1 % q2 == 0 then true
        else if 2 * m1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (q2 + 5) < S1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) then
          checkQ2 q1 q2 (m1 * q2) (S1 * (q2 + 1))
        else true
      else true
    let f1ok :=
      if S1 % 3 == 0 then
        checkWheel30_6 (fun b => decide (limit < m1 * b * (b + 2) * (b + 4) * (b + 6))) f1body 8 lo hi
      else
        checkWheel30 (fun b => decide (limit < m1 * b * (b + 2) * (b + 4) * (b + 6))) f1body 8 lo hi
    f2ok && f1ok

private def checkSlot (m0 S0 : ℕ) : Bool :=
  if 2 * m0 ≤ S0 ||
      S0 * 53 * 55 * 57 * 59 * 61 ≤
        2 * m0 * 52 * 54 * 56 * 58 * 60 ||
      fastKill0 S0 then true
  else
    let D0 := 2 * m0 - S0
    let lo := max 53 (S0 / D0 + 1)
    let hi := (5 * S0) / D0 + 1
    let f2ok := checkWheel30
      (fun b => decide (limit < m0 * b * b * (b + 2) * (b + 4) * (b + 6) * (b + 8)))
      (fun q1 =>
        if adm30 q1 &&
            2 * m0 * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7) <
              S0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) then
          scanPowers 6 q1 m0 S0 (limit / ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8))) 2 (checkQ1 q1)
        else true)
      8 lo hi
    let f1body := fun q1 =>
      if adm30 q1 then
        if (S0 % 3 != 0 && (q1 + 1) % 9 == 0) || Nat.gcd (q1 + 1) 77 != 1 || S0 % q1 == 0 then true
        else if 2 * m0 * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7) <
            S0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) then
          checkQ1 q1 (m0 * q1) (S0 * (q1 + 1))
        else true
      else true
    let f1ok :=
      if S0 % 3 == 0 then
        checkWheel30_6 (fun b => decide (limit < m0 * b * (b + 2) * (b + 4) * (b + 6) * (b + 8))) f1body 8 lo hi
      else
        checkWheel30 (fun b => decide (limit < m0 * b * (b + 2) * (b + 4) * (b + 6) * (b + 8))) f1body 8 lo hi
    f2ok && f1ok

private def checkFromSlot1 (m S : ℕ) : Bool :=
  let b := 1672263607541
  scanPowers 14 11 m S b 1 checkSlot

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma baseCover : Covered B0.properDivisors C0 T0 := by
  have h : checkDivSet [(3, 3), (7, 1), (11, 1)] B0 9 C0 1761 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma res_3 : Residues B0 3 8 :=
  checkResidues_sound (ds := [1, 7]) (by decide +kernel)

private lemma res_11 : Residues B0 11 17 :=
  checkResidues_sound (ds := [1, 3, 7, 9]) (by decide +kernel)

private lemma sigma_3_3 : sigma 1 (3 ^ 3) = 40 := by
  rw [sigma_one_apply_prime_pow (by decide)]; decide

private lemma sigma_3_4 : sigma 1 (3 ^ 4) = 121 := by
  rw [sigma_one_apply_prime_pow (by decide)]; decide

private lemma sigma_7_1 : sigma 1 (7 ^ 1) = 8 := by
  rw [sigma_one_apply_prime_pow (by decide)]; decide

private lemma sigma_11_1 : sigma 1 (11 ^ 1) = 12 := by
  rw [sigma_one_apply_prime_pow (by decide)]; decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma cert_ok_e3 : checkFromSlot1 (7 * 3 ^ 3) (8 * powerSum 3 3) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma cert_ok_e4 : checkFromSlot1 (7 * 3 ^ 4) (8 * powerSum 3 4) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma cert_ok_e5 : checkFromSlot1 (7 * 3 ^ 5) (8 * powerSum 3 5) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma cert_ok_e6 : checkFromSlot1 (7 * 3 ^ 6) (8 * powerSum 3 6) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma cert_ok_e7 : checkFromSlot1 (7 * 3 ^ 7) (8 * powerSum 3 7) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 4096 in
private lemma cert_ok_e8 :
    scanPowers 23 3 7 8 (1672263607541 / 11) 8 checkFromSlot1 = true := by
  decide +kernel

private lemma not_dvd_missing {E d : ℕ} (h : E = 2 ∨ E = 6 ∨ E = 26) (hd : d ∣ E)
    (hd_ok : d = 7 ∨ d = 9 ∨ d = 11 ∨ 27 ≤ d) : False := by
  rcases hd with ⟨k, hk⟩
  rcases hd_ok with rfl | rfl | rfl | h27
  · omega
  · omega
  · omega
  · have : k = 0 ∨ 1 ≤ k := by omega
    rcases this with rfl | hk1
    · omega
    · have := Nat.mul_le_mul h27 hk1; omega

private def GoodSig (q1 q2 q3 q4 S : ℕ) : Prop :=
  9 ∣ S ∨ 7 ∣ S ∨ 11 ∣ S ∨ q1 ∣ S ∨ q2 ∣ S ∨ q3 ∣ S ∨ q4 ∣ S

private lemma not_coprime_prime_mul {S p b : ℕ} (hp : p.Prime)
    (h : ¬ S.Coprime (p * b)) : p ∣ S ∨ ¬ S.Coprime b := by
  by_cases hd : p ∣ S
  · exact Or.inl hd
  · right
    intro hcb
    exact h (((hp.coprime_iff_not_dvd.mpr hd).symm).mul_right hcb)

private lemma dvd_of_gcd_ne_one {q1 q2 q3 q4 S : ℕ} (h : Nat.gcd S 77 ≠ 1) :
    GoodSig q1 q2 q3 q4 S := by
  have hnc : ¬ S.Coprime (7 * 11) := by
    change Nat.gcd S (7 * 11) ≠ 1
    simpa using h
  rcases not_coprime_prime_mul (by decide : Nat.Prime 7) hnc with h7 | hnc
  · exact Or.inr (Or.inl h7)
  have h11 : 11 ∣ S := by
    by_contra hnd
    exact hnc ((Nat.Prime.coprime_iff_not_dvd (by decide)).mpr hnd).symm
  exact Or.inr (Or.inr (Or.inl h11))

private lemma goodSig_of_fastKill0 {q1 q2 q3 q4 S : ℕ} (h : fastKill0 S = true) :
    GoodSig q1 q2 q3 q4 S := by
  simp only [fastKill0, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
  rcases h with h | h
  · exact Or.inl (Nat.dvd_of_mod_eq_zero h)
  · exact dvd_of_gcd_ne_one h

private lemma goodSig_of_fastKill1 {q1 q2 q3 q4 S : ℕ} (h : fastKill1 q1 S = true) :
    GoodSig q1 q2 q3 q4 S := by
  simp only [fastKill1, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact goodSig_of_fastKill0 h
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h))))

private lemma goodSig_of_fastKill2 {q1 q2 q3 q4 S : ℕ} (h : fastKill2 q1 q2 S = true) :
    GoodSig q1 q2 q3 q4 S := by
  simp only [fastKill2, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact goodSig_of_fastKill1 h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h)))))

private lemma goodSig_of_fastKill3 {q1 q2 q3 q4 S : ℕ} (h : fastKill3 q1 q2 q3 S = true) :
    GoodSig q1 q2 q3 q4 S := by
  simp only [fastKill3, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact goodSig_of_fastKill2 h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Nat.dvd_of_mod_eq_zero h))))))

private lemma goodSig_of_fastKill4 {q1 q2 q3 q4 S : ℕ} (h : fastKill4 q1 q2 q3 q4 S = true) :
    GoodSig q1 q2 q3 q4 S := by
  simp only [fastKill4, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact goodSig_of_fastKill3 h
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero h))))))

private lemma goodSig_mul {q1 q2 q3 q4 S k : ℕ} (h : GoodSig q1 q2 q3 q4 S) :
    GoodSig q1 q2 q3 q4 (S * k) := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl (dvd_mul_of_dvd_left h k)
  · exact Or.inr (Or.inl (dvd_mul_of_dvd_left h k))
  · exact Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left h k)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left h k))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left h k)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left h k))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dvd_mul_of_dvd_left h k))))))

private lemma goodSig_mul_left {q1 q2 q3 q4 S k : ℕ} (h : GoodSig q1 q2 q3 q4 S) :
    GoodSig q1 q2 q3 q4 (k * S) := by
  rcases h with h | h | h | h | h | h | h
  · exact Or.inl (dvd_mul_of_dvd_right h k)
  · exact Or.inr (Or.inl (dvd_mul_of_dvd_right h k))
  · exact Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right h k)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right h k))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right h k)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right h k))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dvd_mul_of_dvd_right h k))))))

private lemma checkLastCore_sound {q4 q5 f5 m4 S4 : ℕ}
    (hchk : checkLastCore q4 m4 S4 = true)
    (hdef4 : S4 < 2 * m4)
    (hq5p : q5.Prime) (hq5_3 : 3 ≤ q5) (hq5_lo : q4 + 2 ≤ q5) (hq5_adm : adm q5 = true)
    (hf5 : 1 ≤ f5)
    (hsize : m4 * q5 ^ f5 ≤ limit)
    (habund : 2 * (m4 * q5 ^ f5) < S4 * powerSum q5 f5)
    (hprim5 : 2 ≤ f5 → S4 * (q5 + 1) < 2 * (m4 * q5)) :
    S4 * powerSum q5 f5 - 2 * (m4 * q5 ^ f5) ≠ 2 ∧
      S4 * powerSum q5 f5 - 2 * (m4 * q5 ^ f5) ≠ 6 ∧
      S4 * powerSum q5 f5 - 2 * (m4 * q5 ^ f5) ≠ 26 := by
  have hnot_ge : ¬ 2 * m4 ≤ S4 := by omega
  simp only [checkLastCore, if_neg hnot_ge] at hchk
  set D4 := 2 * m4 - S4
  have hD4_ge : C0 ≤ D4 := by
    by_contra! hlt
    simp [hlt] at hchk
  simp only [if_neg (not_lt_of_ge hD4_ge)] at hchk
  have hm4_lim : ¬ limit < m4 * (q4 + 2) := by
    have : m4 * (q4 + 2) ≤ m4 * q5 ^ f5 :=
      Nat.mul_le_mul_left m4 (le_trans hq5_lo (Nat.le_self_pow (by omega) q5))
    omega
  have hab4 : ¬ S4 * (q4 + 2) ≤ 2 * m4 * (q4 + 1) := by
    have hb5 := sigma_bound q5 f5 (q4 + 2) hq5p (by omega) hq5_lo
    rw [powerSum_eq_sigma hq5p] at hb5
    have hmul : 2 * (m4 * q5 ^ f5) * (q4 + 1) < S4 * powerSum q5 f5 * (q4 + 1) :=
      Nat.mul_lt_mul_of_pos_right habund (by omega)
    have hmul2 : S4 * powerSum q5 f5 * (q4 + 1) ≤ S4 * (q5 ^ f5 * (q4 + 2)) := by
      have hq4_sub : q4 + 2 - 1 = q4 + 1 := by omega
      rw [hq4_sub] at hb5
      rw [mul_assoc]; exact Nat.mul_le_mul_left S4 hb5
    have : 2 * m4 * (q4 + 1) * q5 ^ f5 < S4 * (q4 + 2) * q5 ^ f5 := by nlinarith
    have := Nat.lt_of_mul_lt_mul_right this
    omega
  simp only [hm4_lim, hab4, decide_false, Bool.or_false, Bool.false_eq_true, if_false,
    Bool.and_eq_true] at hchk
  rcases hchk with ⟨hchk1, hchk2⟩
  set r := S4 % D4
  set k := S4 / D4
  dsimp [C0] at hD4_ge
  have hD4_pos : 0 < D4 := by omega
  have h2m4 : 2 * m4 = S4 + D4 := by omega
  have hdiv_mod : D4 * k + r = S4 := Nat.div_add_mod S4 D4
  have hr_lt : r < D4 := Nat.mod_lt S4 hD4_pos
  rcases (show f5 = 1 ∨ 2 ≤ f5 by omega) with rfl | hf5_2
  · have hps1 : powerSum q5 1 = q5 + 1 := by simp [powerSum]
    rw [pow_one, hps1] at habund ⊢
    have hS_eq : S4 * (q5 + 1) - 2 * (m4 * q5) = S4 - D4 * q5 := by
      have h1 : 2 * (m4 * q5) = S4 * q5 + D4 * q5 := by
        calc 2 * (m4 * q5) = (2 * m4) * q5 := by ring
          _ = (S4 + D4) * q5 := by rw [h2m4]
          _ = S4 * q5 + D4 * q5 := by ring
      have h2 : S4 * (q5 + 1) = S4 * q5 + S4 := by ring
      omega
    rw [hS_eq] at ⊢
    have hDq5_lt : D4 * q5 < S4 := by
      have h1 : 2 * (m4 * q5) = S4 * q5 + D4 * q5 := by
        calc 2 * (m4 * q5) = (2 * m4) * q5 := by ring
          _ = (S4 + D4) * q5 := by rw [h2m4]
          _ = S4 * q5 + D4 * q5 := by ring
      have h2 : S4 * (q5 + 1) = S4 * q5 + S4 := by ring
      omega
    refine ⟨?_, ?_, ?_⟩
    · intro hE2
      have hr2 : r = 2 := by
        have h1 : S4 = D4 * q5 + 2 := by omega
        have := congrArg (· % D4) h1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 2 < D4)] at this
        exact this
      have hk_eq : k = q5 := by
        have h1 : S4 = D4 * q5 + 2 := by omega
        have h2 : D4 * k + 2 = D4 * q5 + 2 := by rw [← h1, ← hdiv_mod, hr2]
        exact Nat.eq_of_mul_eq_mul_left hD4_pos (by omega)
      simp only [hr2, beq_self_eq_true, Bool.true_or, if_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hchk1
      rw [hk_eq] at hchk1
      rcases hchk1 with (h | h) | h
      · exact h hq5_lo
      · exact h (by simpa [pow_one] using hsize)
      · rw [hq5_adm] at h; cases h
    · intro hE6
      have hr6 : r = 6 := by
        have h1 : S4 = D4 * q5 + 6 := by omega
        have := congrArg (· % D4) h1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 6 < D4)] at this
        exact this
      have hk_eq : k = q5 := by
        have h1 : S4 = D4 * q5 + 6 := by omega
        have h2 : D4 * k + 6 = D4 * q5 + 6 := by rw [← h1, ← hdiv_mod, hr6]
        exact Nat.eq_of_mul_eq_mul_left hD4_pos (by omega)
      simp only [hr6, beq_self_eq_true, Bool.true_or, Bool.or_true, if_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hchk1
      rw [hk_eq] at hchk1
      rcases hchk1 with (h | h) | h
      · exact h hq5_lo
      · exact h (by simpa [pow_one] using hsize)
      · rw [hq5_adm] at h; cases h
    · intro hE26
      have hr26 : r = 26 := by
        have h1 : S4 = D4 * q5 + 26 := by omega
        have := congrArg (· % D4) h1
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 26 < D4)] at this
        exact this
      have hk_eq : k = q5 := by
        have h1 : S4 = D4 * q5 + 26 := by omega
        have h2 : D4 * k + 26 = D4 * q5 + 26 := by rw [← h1, ← hdiv_mod, hr26]
        exact Nat.eq_of_mul_eq_mul_left hD4_pos (by omega)
      simp only [hr26, beq_self_eq_true, Bool.or_true, if_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at hchk1
      rw [hk_eq] at hchk1
      rcases hchk1 with (h | h) | h
      · exact h hq5_lo
      · exact h (by simpa [pow_one] using hsize)
      · rw [hq5_adm] at h; cases h
  · have hdef_q5 := hprim5 hf5_2
    have hDq5_gt : S4 < D4 * q5 := by
      have h1 : 2 * (m4 * q5) = S4 * q5 + D4 * q5 := by
        calc 2 * (m4 * q5) = (2 * m4) * q5 := by ring
          _ = (S4 + D4) * q5 := by rw [h2m4]
          _ = S4 * q5 + D4 * q5 := by ring
      have h2 : S4 * (q5 + 1) = S4 * q5 + S4 := by ring
      omega
    have hq5_ge : k + 1 ≤ q5 := by
      by_contra! hlt
      have : D4 * q5 ≤ D4 * k := Nat.mul_le_mul_left D4 (by omega)
      omega
    have hq5_le : q5 ≤ k + 1 := by
      by_contra! hgt
      have hdef' := deficit_of_gt_near hdef4 hq5_3 (by dsimp only [k, D4] at hgt; omega) hf5
      omega
    have hq5_eq : q5 = k + 1 := by omega
    subst hq5_eq
    have hq5sq : m4 * (k + 1) * (k + 1) ≤ limit := by
      have h1 : (k + 1) * (k + 1) ≤ (k + 1) ^ f5 := by
        calc (k + 1) * (k + 1) = (k + 1) ^ 2 := by ring
          _ ≤ (k + 1) ^ f5 := Nat.pow_le_pow_right (by omega) hf5_2
      calc m4 * (k + 1) * (k + 1) = m4 * ((k + 1) * (k + 1)) := by ring
        _ ≤ m4 * (k + 1) ^ f5 := Nat.mul_le_mul_left m4 h1
        _ ≤ limit := hsize
    have hrk_ge : D4 + C0 ≤ r * (k + 2) := by
      by_contra! hlt
      simp [hlt, hq5sq, hq5_lo, hq5_adm] at hchk2
    have hpow2 : 2 * (m4 * (k + 1) ^ 2) + C0 ≤ S4 * powerSum (k + 1) 2 := by
      have hps2 : powerSum (k + 1) 2 = (k + 1) ^ 2 + (k + 2) := by simp [powerSum]; ring
      rw [hps2]
      have h1 : S4 * ((k + 1) ^ 2 + (k + 2)) = S4 * (k + 1) ^ 2 + S4 * (k + 2) := by ring
      have h2 : 2 * (m4 * (k + 1) ^ 2) = S4 * (k + 1) ^ 2 + D4 * (k + 1) ^ 2 := by
        calc 2 * (m4 * (k + 1) ^ 2) = (2 * m4) * (k + 1) ^ 2 := by ring
          _ = (S4 + D4) * (k + 1) ^ 2 := by rw [h2m4]
          _ = S4 * (k + 1) ^ 2 + D4 * (k + 1) ^ 2 := by ring
      have h3 : S4 * (k + 2) = D4 * (k + 1) ^ 2 + r * (k + 2) - D4 := by
        have : S4 * (k + 2) + D4 = D4 * (k + 1) ^ 2 + r * (k + 2) := by
          rw [← hdiv_mod]; ring
        omega
      have : D4 ≤ D4 * (k + 1) ^ 2 := Nat.le_mul_of_pos_right D4 (by positivity)
      omega
    have hbig := excess_ge_of_ge_pow2 (by omega) hf5_2 hpow2
    dsimp [C0] at hbig
    refine ⟨by omega, by omega, by omega⟩

private lemma checkLast_sound {q1 q2 q3 q4 q5 f5 m4 S4 : ℕ}
    (hchk : checkLast q1 q2 q3 q4 m4 S4 = true)
    (hdef4 : S4 < 2 * m4)
    (hq5p : q5.Prime) (hq5_3 : 3 ≤ q5) (hq5_lo : q4 + 2 ≤ q5) (hq5_adm : adm q5 = true)
    (hf5 : 1 ≤ f5)
    (hsize : m4 * q5 ^ f5 ≤ limit)
    (habund : 2 * (m4 * q5 ^ f5) < S4 * powerSum q5 f5)
    (hprim5 : 2 ≤ f5 → S4 * (q5 + 1) < 2 * (m4 * q5)) :
    (S4 * powerSum q5 f5 - 2 * (m4 * q5 ^ f5) ≠ 2 ∧
      S4 * powerSum q5 f5 - 2 * (m4 * q5 ^ f5) ≠ 6 ∧
      S4 * powerSum q5 f5 - 2 * (m4 * q5 ^ f5) ≠ 26) ∨
      GoodSig q1 q2 q3 q4 S4 := by
  unfold checkLast at hchk
  by_cases hfk : fastKill4 q1 q2 q3 q4 S4 = true
  · exact Or.inr (goodSig_of_fastKill4 hfk)
  · rw [if_neg hfk] at hchk
    exact Or.inl (checkLastCore_sound hchk hdef4 hq5p hq5_3 hq5_lo hq5_adm hf5 hsize habund hprim5)

set_option maxHeartbeats 1000000 in
private lemma navigate_cert_contra {m0 S0 q1 f1 q2 f2 q3 f3 q4 f4 q5 f5 n : ℕ}
    (hchk_slot : checkSlot m0 S0 = true)
    (hm0_pos : 0 < m0)
    (hq1p : q1.Prime) (hq2p : q2.Prime) (hq3p : q3.Prime) (hq4p : q4.Prime) (hq5p : q5.Prime)
    (_hq1o : Odd q1) (_hq2o : Odd q2) (_hq3o : Odd q3) (_hq4o : Odd q4) (_hq5o : Odd q5)
    (hq1_lo : 53 ≤ q1) (hq2_lo : q1 + 2 ≤ q2) (hq3_lo : q2 + 2 ≤ q3) (hq4_lo : q3 + 2 ≤ q4) (hq5_lo : q4 + 2 ≤ q5)
    (hf1 : 1 ≤ f1) (hf2 : 1 ≤ f2) (hf3 : 1 ≤ f3) (hf4 : 1 ≤ f4) (hf5 : 1 ≤ f5)
    (hn_eq' : n = m0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5))
    (hsig_eq' : sigma 1 n = S0 * (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)))
    (hn_le_lim : n ≤ limit)
    (habund : 2 * n < sigma 1 n)
    (hE_bad : sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 6 ∨ sigma 1 n - 2 * n = 26)
    (hdef0 : S0 < 2 * m0)
    (hdef1 : S0 * sigma 1 (q1 ^ f1) < 2 * (m0 * q1 ^ f1))
    (hdef2 : S0 * sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) < 2 * (m0 * q1 ^ f1 * q2 ^ f2))
    (hdef3 : S0 * sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) < 2 * (m0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3))
    (hdef4 : S0 * sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) <
      2 * (m0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4))
    (hdef_m0q1 : S0 * (q1 + 1) < 2 * (m0 * q1))
    (hdef_m1q2 : S0 * sigma 1 (q1 ^ f1) * (q2 + 1) < 2 * (m0 * q1 ^ f1 * q2))
    (hdef_m2q3 : S0 * sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * (q3 + 1) < 2 * (m0 * q1 ^ f1 * q2 ^ f2 * q3))
    (hdef_m3q4 : S0 * sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (q4 + 1) <
      2 * (m0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4))
    (hprim5 : 2 ≤ f5 → S0 * sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * (q5 + 1) <
      2 * (m0 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5))
    (hgs_contra : GoodSig q1 q2 q3 q4 (S0 * sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4)) → False) :
    False := by
  have hq1_le_pow : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
  have hq2_le_pow : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
  have hq3_le_pow : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
  have hq4_le_pow : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
  have hq5_le_pow : q5 ≤ q5 ^ f5 := Nat.le_self_pow (by omega) q5
  set m1 := m0 * q1 ^ f1
  set m2 := m1 * q2 ^ f2
  set m3 := m2 * q3 ^ f3
  set m4 := m3 * q4 ^ f4
  set S1 := S0 * sigma 1 (q1 ^ f1)
  set S2 := S1 * sigma 1 (q2 ^ f2)
  set S3 := S2 * sigma 1 (q3 ^ f3)
  set S4 := S3 * sigma 1 (q4 ^ f4)
  have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (Nat.pow_pos hq1p.pos)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
  have hab_q1 : 2 * m0 * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7) <
      S0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) := by
    have hb1 := sigma_bound q1 f1 q1 hq1p (by omega) le_rfl
    have hb2 := sigma_bound q2 f2 (q1 + 2) hq2p (by omega) hq2_lo
    have hb3 := sigma_bound q3 f3 (q1 + 4) hq3p (by omega) (by omega)
    have hb4 := sigma_bound q4 f4 (q1 + 6) hq4p (by omega) (by omega)
    have hb5 := sigma_bound q5 f5 (q1 + 8) hq5p (by omega) (by omega)
    have hbm := bound_mul (bound_mul (bound_mul hb1 hb2) hb3) (bound_mul hb4 hb5)
    have hsc : (2 * m0 * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7)) *
        (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) <
        (S0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) *
        (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by
      have h1 : 2 * n * ((q1 - 1) * (q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) <
          sigma 1 n * ((q1 - 1) * (q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) :=
        Nat.mul_lt_mul_of_pos_right habund (by have : 0 < q1 - 1 := (by omega); positivity)
      have h2 : sigma 1 n * ((q1 - 1) * (q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) =
          S0 * ((sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
            ((q1 - 1) * (q1 + 2 - 1) * (q1 + 4 - 1) * ((q1 + 6 - 1) * (q1 + 8 - 1)))) := by
        rw [hsig_eq']
        rw [show q1 + 2 - 1 = q1 + 1 by omega, show q1 + 4 - 1 = q1 + 3 by omega,
          show q1 + 6 - 1 = q1 + 5 by omega, show q1 + 8 - 1 = q1 + 7 by omega]; ring
      have h3 := Nat.mul_le_mul_left S0 hbm
      calc (2 * m0 * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7)) * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5))
          = 2 * n * ((q1 - 1) * (q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) := by rw [hn_eq']; ring
        _ < sigma 1 n * ((q1 - 1) * (q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) := h1
        _ = S0 * ((sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
              ((q1 - 1) * (q1 + 2 - 1) * (q1 + 4 - 1) * ((q1 + 6 - 1) * (q1 + 8 - 1)))) := h2
        _ ≤ S0 * ((q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) * (q1 * (q1 + 2) * (q1 + 4) * ((q1 + 6) * (q1 + 8)))) := h3
        _ = (S0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hsc
  have hab_nxt : 2 * m0 * 52 * 54 * 56 * 58 * 60 <
      S0 * 53 * 55 * 57 * 59 * 61 := by
    have hb1 := sigma_bound q1 f1 53 hq1p (by omega) hq1_lo
    have hb2 := sigma_bound q2 f2 55 hq2p (by omega) (by omega)
    have hb3 := sigma_bound q3 f3 57 hq3p (by omega) (by omega)
    have hb4 := sigma_bound q4 f4 59 hq4p (by omega) (by omega)
    have hb5 := sigma_bound q5 f5 61 hq5p (by omega) (by omega)
    have hbm := bound_mul (bound_mul (bound_mul hb1 hb2) hb3) (bound_mul hb4 hb5)
    have hsc : (2 * m0 * 52 * 54 * 56 * 58 * 60) *
        (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) <
        (S0 * 53 * 55 * 57 * 59 * 61) *
        (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by
      have h1 : 2 * n * (52 * 54 * 56 * (58 * 60)) <
          sigma 1 n * (52 * 54 * 56 * (58 * 60)) :=
        Nat.mul_lt_mul_of_pos_right habund (by positivity)
      have h2 : sigma 1 n * (52 * 54 * 56 * (58 * 60)) =
          S0 * ((sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
            ((53 - 1) * (55 - 1) * (57 - 1) * ((59 - 1) * (61 - 1)))) := by
        rw [hsig_eq']; ring
      have h3 := Nat.mul_le_mul_left S0 hbm
      calc (2 * m0 * 52 * 54 * 56 * 58 * 60) * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5))
          = 2 * n * (52 * 54 * 56 * (58 * 60)) := by rw [hn_eq']; ring
        _ < sigma 1 n * (52 * 54 * 56 * (58 * 60)) := h1
        _ = S0 * ((sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
              ((53 - 1) * (55 - 1) * (57 - 1) * ((59 - 1) * (61 - 1)))) := h2
        _ ≤ S0 * ((q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) * (53 * 55 * 57 * (59 * 61))) := h3
        _ = (S0 * 53 * 55 * 57 * 59 * 61) * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by ring
    exact Nat.lt_of_mul_lt_mul_right hsc
  by_cases hfk0 : fastKill0 S0 = true
  · exact hgs_contra (goodSig_mul (goodSig_mul (goodSig_mul (goodSig_mul (goodSig_of_fastKill0 hfk0)))))
  · have hq1_def_lo : S0 / (2 * m0 - S0) + 1 ≤ q1 := by
      set D0 := 2 * m0 - S0
      have h2m : 2 * m0 = S0 + D0 := by omega
      have hDq : S0 < D0 * q1 := by
        have : 2 * (m0 * q1) = S0 * q1 + D0 * q1 := by
          have h := congrArg (· * q1) h2m; rw [Nat.add_mul] at h; linarith
        have : S0 * (q1 + 1) = S0 * q1 + S0 := by ring
        omega
      have hD0_pos : 0 < D0 := by omega
      have : S0 / D0 < q1 := by
        by_contra! hle
        have := Nat.mul_le_mul_left D0 hle
        have := Nat.mul_div_le S0 D0
        omega
      omega
    have hq1_hi : q1 ≤ (5 * S0) / (2 * m0 - S0) + 1 := q_ub_of_ab5 hdef0 (by omega) hab_q1
    simp only [checkSlot, show ¬ 2 * m0 ≤ S0 by omega,
      show ¬ S0 * 53 * 55 * 57 * 59 * 61 ≤
        2 * m0 * 52 * 54 * 56 * 58 * 60 by omega,
      Bool.eq_false_iff.mpr hfk0, decide_false, Bool.or_false, Bool.false_eq_true, if_false,
      Bool.and_eq_true] at hchk_slot
    rcases hchk_slot with ⟨hf2_0, hf1_0⟩
    have hchk_q1 : checkQ1 q1 m1 S1 = true := by
      rcases (show f1 = 1 ∨ 2 ≤ f1 by omega) with hf1_1 | hf1_2
      · have hS1_eq : S1 = S0 * (q1 + 1) := by
          dsimp [S1]; rw [hf1_1, powerSum_eq_sigma hq1p]; simp [powerSum]
        have hm1_eq : m1 = m0 * q1 := by dsimp [m1]; rw [hf1_1, pow_one]
        have hq1_sz : m0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) ≤ limit := by
          calc m0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)
              ≤ m0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
                rw [show m0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) = m0 * (q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) by ring]
                exact Nat.mul_le_mul_left m0 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1_le_pow
                  (le_trans hq2_lo hq2_le_pow)) (le_trans (by omega) hq3_le_pow)) (le_trans (by omega) hq4_le_pow))
                  (le_trans (by omega) hq5_le_pow))
            _ = n := hn_eq'.symm
            _ ≤ limit := hn_le_lim
        have hmono1 : ∀ a b, a ≤ b →
            decide (limit < m0 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8)) = true →
            decide (limit < m0 * b * (b + 2) * (b + 4) * (b + 6) * (b + 8)) = true := by
          intro a b hab h
          simp only [decide_eq_true_eq] at h ⊢
          have : m0 * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) ≤ m0 * b * (b + 2) * (b + 4) * (b + 6) * (b + 8) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab)
              (by omega)) (by omega)) (by omega)) (by omega)
          omega
        have hq1_f1 : (if adm30 q1 = true then
            if ((S0 % 3 != 0 && (q1 + 1) % 9 == 0) || Nat.gcd (q1 + 1) 77 != 1 || S0 % q1 == 0) = true then true
            else if 2 * m0 * (q1 - 1) * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7) <
                S0 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) then
              checkQ1 q1 (m0 * q1) (S0 * (q1 + 1))
            else true else true) = true := by
          by_cases hS0_3 : (S0 % 3 == 0) = true
          · rw [if_pos hS0_3] at hf1_0
            have hq1_m3 : q1 % 3 = 1 := prime_mod3_eq_one_of_not_nine_dvd hq1p (by omega) (beq_iff_eq.mp hS0_3)
              (fun h9 => hgs_contra (goodSig_mul (goodSig_mul (goodSig_mul (Or.inl (hS1_eq.symm ▸ h9))))))
            exact checkWheel30_6_sound hmono1 hf1_0 hq1p (by omega) hq1_m3 (max_le hq1_lo hq1_def_lo) hq1_hi
              (by simp only [decide_eq_false_iff_not]; omega)
          · rw [if_neg hS0_3] at hf1_0
            exact checkWheel30_sound hmono1 hf1_0 hq1p (by omega) (max_le hq1_lo hq1_def_lo) hq1_hi
              (by simp only [decide_eq_false_iff_not]; omega)
        rw [if_pos (adm30_of_prime_ge31 hq1p (by omega))] at hq1_f1
        by_cases hkill : ((S0 % 3 != 0 && (q1 + 1) % 9 == 0) || Nat.gcd (q1 + 1) 77 != 1 || S0 % q1 == 0) = true
        · exfalso
          simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hkill
          rcases hkill with (⟨_, h9⟩ | hgcd) | hq1d
          · exact hgs_contra (goodSig_mul (goodSig_mul (goodSig_mul (hS1_eq.symm ▸ Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h9) S0)))))
          · exact hgs_contra (goodSig_mul (goodSig_mul (goodSig_mul (hS1_eq.symm ▸ goodSig_mul_left (dvd_of_gcd_ne_one hgcd)))))
          · exact hgs_contra (goodSig_mul (goodSig_mul (goodSig_mul (hS1_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq1d) (q1 + 1)))))))))
        · rw [if_neg hkill, if_pos hab_q1] at hq1_f1
          rwa [← hm1_eq, ← hS1_eq] at hq1_f1
      · have hq1_sz2 : m0 * q1 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) ≤ limit := by
          have hq1sq : q1 * q1 ≤ q1 ^ f1 := by
            calc q1 * q1 = q1 ^ 2 := by ring
              _ ≤ q1 ^ f1 := Nat.pow_le_pow_right hq1p.pos hf1_2
          calc m0 * q1 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)
              ≤ m0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
                rw [show m0 * q1 * q1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) = m0 * ((q1 * q1) * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) by ring]
                exact Nat.mul_le_mul_left m0 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq1sq
                  (le_trans hq2_lo hq2_le_pow)) (le_trans (by omega) hq3_le_pow)) (le_trans (by omega) hq4_le_pow))
                  (le_trans (by omega) hq5_le_pow))
            _ = n := hn_eq'.symm
            _ ≤ limit := hn_le_lim
        have hq1_cb := checkWheel30_sound
          (fun a b hab h => by
            simp only [decide_eq_true_eq] at h ⊢
            have : m0 * a * a * (a + 2) * (a + 4) * (a + 6) * (a + 8) ≤ m0 * b * b * (b + 2) * (b + 4) * (b + 6) * (b + 8) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) hab)
                (by omega)) (by omega)) (by omega)) (by omega)
            omega)
          hf2_0 hq1p (by omega) (max_le hq1_lo hq1_def_lo) hq1_hi
          (by simp only [decide_eq_false_iff_not]; omega)
        rw [if_pos (by simp [adm30_of_prime_ge31 hq1p (by omega), hab_q1])] at hq1_cb
        have hraw := scanPowers_sound hq1p.pos hf1_2 (e := f1)
          (by
            have h1 : m1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) ≤ limit := by
              calc m1 * ((q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8))
                  ≤ m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
                    Nat.mul_le_mul_left m1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq2_lo hq2_le_pow)
                      (le_trans (by omega) hq3_le_pow)) (le_trans (by omega) hq4_le_pow)) (le_trans (by omega) hq5_le_pow))
                _ = n := by rw [hn_eq']; dsimp [m1]; ring
                _ ≤ limit := hn_le_lim
            exact (Nat.le_div_iff_mul_le (by positivity)).mpr h1)
          hq1_cb
        rwa [show S0 * powerSum q1 f1 = S1 by dsimp [S1]; rw [powerSum_eq_sigma hq1p]] at hraw
    clear hf2_0 hf1_0
    have hab_q2 : 2 * m1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (q2 + 5) < S1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) := by
      have hb2 := sigma_bound q2 f2 q2 hq2p (by omega) le_rfl
      have hb3 := sigma_bound q3 f3 (q2 + 2) hq3p (by omega) hq3_lo
      have hb4 := sigma_bound q4 f4 (q2 + 4) hq4p (by omega) (by omega)
      have hb5 := sigma_bound q5 f5 (q2 + 6) hq5p (by omega) (by omega)
      have hbm := bound_mul (bound_mul hb2 hb3) (bound_mul hb4 hb5)
      have hsc : (2 * m1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (q2 + 5)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) <
          (S1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by
        have h1 : 2 * n * ((q2 - 1) * (q2 + 1) * ((q2 + 3) * (q2 + 5))) <
            sigma 1 n * ((q2 - 1) * (q2 + 1) * ((q2 + 3) * (q2 + 5))) :=
          Nat.mul_lt_mul_of_pos_right habund (by have : 0 < q2 - 1 := (by omega); positivity)
        have h2 : sigma 1 n * ((q2 - 1) * (q2 + 1) * ((q2 + 3) * (q2 + 5))) =
            S1 * ((sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
              ((q2 - 1) * (q2 + 2 - 1) * ((q2 + 4 - 1) * (q2 + 6 - 1)))) := by
          rw [hsig_eq']; dsimp only [S1]
          rw [show q2 + 2 - 1 = q2 + 1 by omega, show q2 + 4 - 1 = q2 + 3 by omega,
            show q2 + 6 - 1 = q2 + 5 by omega]; ring
        have h3 := Nat.mul_le_mul_left S1 hbm
        calc (2 * m1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (q2 + 5)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5))
            = 2 * n * ((q2 - 1) * (q2 + 1) * ((q2 + 3) * (q2 + 5))) := by rw [hn_eq']; dsimp [m1]; ring
          _ < sigma 1 n * ((q2 - 1) * (q2 + 1) * ((q2 + 3) * (q2 + 5))) := h1
          _ = S1 * ((sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
                ((q2 - 1) * (q2 + 2 - 1) * ((q2 + 4 - 1) * (q2 + 6 - 1)))) := h2
          _ ≤ S1 * ((q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) * (q2 * (q2 + 2) * ((q2 + 4) * (q2 + 6)))) := h3
          _ = (S1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by ring
      exact Nat.lt_of_mul_lt_mul_right hsc
    have hab_q1_lo : 2 * m1 * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7) < S1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) := by
      have hb2 := sigma_bound q2 f2 (q1 + 2) hq2p (by omega) hq2_lo
      have hb3 := sigma_bound q3 f3 (q1 + 4) hq3p (by omega) (by omega)
      have hb4 := sigma_bound q4 f4 (q1 + 6) hq4p (by omega) (by omega)
      have hb5 := sigma_bound q5 f5 (q1 + 8) hq5p (by omega) (by omega)
      have hbm := bound_mul (bound_mul hb2 hb3) (bound_mul hb4 hb5)
      have hsc : (2 * m1 * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) <
          (S1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by
        have h1 : 2 * n * ((q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) <
            sigma 1 n * ((q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) :=
          Nat.mul_lt_mul_of_pos_right habund (by positivity)
        have h2 : sigma 1 n * ((q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) =
            S1 * ((sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
              ((q1 + 2 - 1) * (q1 + 4 - 1) * ((q1 + 6 - 1) * (q1 + 8 - 1)))) := by
          rw [hsig_eq']; dsimp only [S1]
          rw [show q1 + 2 - 1 = q1 + 1 by omega, show q1 + 4 - 1 = q1 + 3 by omega,
            show q1 + 6 - 1 = q1 + 5 by omega, show q1 + 8 - 1 = q1 + 7 by omega]; ring
        have h3 := Nat.mul_le_mul_left S1 hbm
        calc (2 * m1 * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5))
            = 2 * n * ((q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) := by rw [hn_eq']; dsimp [m1]; ring
          _ < sigma 1 n * ((q1 + 1) * (q1 + 3) * ((q1 + 5) * (q1 + 7))) := h1
          _ = S1 * ((sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) *
                ((q1 + 2 - 1) * (q1 + 4 - 1) * ((q1 + 6 - 1) * (q1 + 8 - 1)))) := h2
          _ ≤ S1 * ((q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) * ((q1 + 2) * (q1 + 4) * ((q1 + 6) * (q1 + 8)))) := h3
          _ = (S1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8)) * (q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := by ring
      exact Nat.lt_of_mul_lt_mul_right hsc
    by_cases hfk1 : fastKill1 q1 S1 = true
    · exact hgs_contra (goodSig_mul (goodSig_mul (goodSig_mul (goodSig_of_fastKill1 hfk1))))
    · have hq2_def_lo : S1 / (2 * m1 - S1) + 1 ≤ q2 := by
        set D1 := 2 * m1 - S1
        have h2m : 2 * m1 = S1 + D1 := by omega
        have hDq : S1 < D1 * q2 := by
          have : 2 * (m1 * q2) = S1 * q2 + D1 * q2 := by
            have h := congrArg (· * q2) h2m; rw [Nat.add_mul] at h; linarith
          have : S1 * (q2 + 1) = S1 * q2 + S1 := by ring
          omega
        have hD1_pos : 0 < D1 := by omega
        have : S1 / D1 < q2 := by
          by_contra! hle
          have := Nat.mul_le_mul_left D1 hle
          have := Nat.mul_div_le S1 D1
          omega
        omega
      have hq2_hi : q2 ≤ (4 * S1) / (2 * m1 - S1) + 1 := q_ub_of_ab4 hdef1 (by omega) hab_q2
      simp only [checkQ1, show ¬ 2 * m1 ≤ S1 by omega,
        show ¬ S1 * (q1 + 2) * (q1 + 4) * (q1 + 6) * (q1 + 8) ≤ 2 * m1 * (q1 + 1) * (q1 + 3) * (q1 + 5) * (q1 + 7) by omega,
        Bool.eq_false_iff.mpr hfk1, decide_false, Bool.or_false, Bool.false_eq_true, if_false,
        Bool.and_eq_true] at hchk_q1
      rcases hchk_q1 with ⟨hf2_1, hf1_1⟩
      have hchk_q2 : checkQ2 q1 q2 m2 S2 = true := by
        rcases (show f2 = 1 ∨ 2 ≤ f2 by omega) with hf2_1eq | hf2_2
        · have hS2_eq : S2 = S1 * (q2 + 1) := by
            dsimp [S2]; rw [hf2_1eq, powerSum_eq_sigma hq2p]; simp [powerSum]
          have hm2_eq : m2 = m1 * q2 := by dsimp [m2]; rw [hf2_1eq, pow_one]
          have hq2_sz : m1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) ≤ limit := by
            calc m1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6)
                ≤ m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
                  rw [show m1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) = m1 * (q2 * (q2 + 2) * (q2 + 4) * (q2 + 6)) by ring]
                  exact Nat.mul_le_mul_left m1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq2_le_pow
                    (le_trans hq3_lo hq3_le_pow)) (le_trans (by omega) hq4_le_pow)) (le_trans (by omega) hq5_le_pow))
              _ = n := by rw [hn_eq']; dsimp [m1]; ring
              _ ≤ limit := hn_le_lim
          have hmono1 : ∀ a b, a ≤ b →
              decide (limit < m1 * a * (a + 2) * (a + 4) * (a + 6)) = true →
              decide (limit < m1 * b * (b + 2) * (b + 4) * (b + 6)) = true := by
            intro a b hab h
            simp only [decide_eq_true_eq] at h ⊢
            have : m1 * a * (a + 2) * (a + 4) * (a + 6) ≤ m1 * b * (b + 2) * (b + 4) * (b + 6) :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)) (by omega)) (by omega)
            omega
          have hq2_f1 : (if adm30 q2 = true then
              if ((S1 % 3 != 0 && (q2 + 1) % 9 == 0) || Nat.gcd (q2 + 1) 77 != 1 ||
                  (q2 + 1) % q1 == 0 || S1 % q2 == 0) = true then true
              else if 2 * m1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (q2 + 5) < S1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) then
                checkQ2 q1 q2 (m1 * q2) (S1 * (q2 + 1))
              else true else true) = true := by
            by_cases hS1_3 : (S1 % 3 == 0) = true
            · rw [if_pos hS1_3] at hf1_1
              have hq2_m3 : q2 % 3 = 1 := prime_mod3_eq_one_of_not_nine_dvd hq2p (by omega) (beq_iff_eq.mp hS1_3)
                (fun h9 => hgs_contra (goodSig_mul (goodSig_mul (Or.inl (hS2_eq.symm ▸ h9)))))
              exact checkWheel30_6_sound hmono1 hf1_1 hq2p (by omega) hq2_m3 (max_le hq2_lo hq2_def_lo) hq2_hi
                (by simp only [decide_eq_false_iff_not]; omega)
            · rw [if_neg hS1_3] at hf1_1
              exact checkWheel30_sound hmono1 hf1_1 hq2p (by omega) (max_le hq2_lo hq2_def_lo) hq2_hi
                (by simp only [decide_eq_false_iff_not]; omega)
          rw [if_pos (adm30_of_prime_ge31 hq2p (by omega))] at hq2_f1
          by_cases hkill : ((S1 % 3 != 0 && (q2 + 1) % 9 == 0) || Nat.gcd (q2 + 1) 77 != 1 ||
              (q2 + 1) % q1 == 0 || S1 % q2 == 0) = true
          · exfalso
            simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hkill
            rcases hkill with ((⟨_, h9⟩ | hgcd) | hq1d) | hq2d
            · exact hgs_contra (goodSig_mul (goodSig_mul (hS2_eq.symm ▸ Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h9) S1))))
            · exact hgs_contra (goodSig_mul (goodSig_mul (hS2_eq.symm ▸ goodSig_mul_left (dvd_of_gcd_ne_one hgcd))))
            · exact hgs_contra (goodSig_mul (goodSig_mul (hS2_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hq1d) S1)))))))
            · exact hgs_contra (goodSig_mul (goodSig_mul (hS2_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq2d) (q2 + 1)))))))))
          · rw [if_neg hkill, if_pos hab_q2] at hq2_f1
            rwa [← hm2_eq, ← hS2_eq] at hq2_f1
        · have hq2_sz2 : m1 * q2 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) ≤ limit := by
            have hq2sq : q2 * q2 ≤ q2 ^ f2 := by
              calc q2 * q2 = q2 ^ 2 := by ring
                _ ≤ q2 ^ f2 := Nat.pow_le_pow_right hq2p.pos hf2_2
            calc m1 * q2 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6)
                ≤ m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
                  rw [show m1 * q2 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) = m1 * ((q2 * q2) * (q2 + 2) * (q2 + 4) * (q2 + 6)) by ring]
                  exact Nat.mul_le_mul_left m1 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hq2sq
                    (le_trans hq3_lo hq3_le_pow)) (le_trans (by omega) hq4_le_pow)) (le_trans (by omega) hq5_le_pow))
              _ = n := by rw [hn_eq']; dsimp [m1]; ring
              _ ≤ limit := hn_le_lim
          have hq2_cb := checkWheel30_sound
            (fun a b hab h => by
              simp only [decide_eq_true_eq] at h ⊢
              have : m1 * a * a * (a + 2) * (a + 4) * (a + 6) ≤ m1 * b * b * (b + 2) * (b + 4) * (b + 6) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) hab) (by omega)) (by omega)) (by omega)
              omega)
            hf2_1 hq2p (by omega) (max_le hq2_lo hq2_def_lo) hq2_hi
            (by simp only [decide_eq_false_iff_not]; omega)
          rw [if_pos (by simp [adm30_of_prime_ge31 hq2p (by omega), hab_q2])] at hq2_cb
          have hraw := scanPowers_sound hq2p.pos hf2_2 (e := f2)
            (by
              have h1 : m2 * ((q2 + 2) * (q2 + 4) * (q2 + 6)) ≤ limit := by
                calc m2 * ((q2 + 2) * (q2 + 4) * (q2 + 6))
                    ≤ m2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
                      Nat.mul_le_mul_left m2 (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq3_lo hq3_le_pow)
                        (le_trans (by omega) hq4_le_pow)) (le_trans (by omega) hq5_le_pow))
                  _ = n := by rw [hn_eq']; dsimp [m2, m1]; ring
                  _ ≤ limit := hn_le_lim
              exact (Nat.le_div_iff_mul_le (by positivity)).mpr h1)
            hq2_cb
          rwa [show S1 * powerSum q2 f2 = S2 by dsimp [S2]; rw [powerSum_eq_sigma hq2p]] at hraw
      clear hf2_1 hf1_1
      have hab_q3 : 2 * m2 * (q3 - 1) * (q3 + 1) * (q3 + 3) < S2 * q3 * (q3 + 2) * (q3 + 4) := by
        have hb3 := sigma_bound q3 f3 q3 hq3p (by omega) le_rfl
        have hb4 := sigma_bound q4 f4 (q3 + 2) hq4p (by omega) hq4_lo
        have hb5 := sigma_bound q5 f5 (q3 + 4) hq5p (by omega) (by omega)
        have hbm := bound_mul (bound_mul hb3 hb4) hb5
        have hsc : (2 * m2 * (q3 - 1) * (q3 + 1) * (q3 + 3)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) <
            (S2 * q3 * (q3 + 2) * (q3 + 4)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
          have h1 : 2 * n * ((q3 - 1) * (q3 + 1) * (q3 + 3)) < sigma 1 n * ((q3 - 1) * (q3 + 1) * (q3 + 3)) :=
            Nat.mul_lt_mul_of_pos_right habund (by have : 0 < q3 - 1 := (by omega); positivity)
          have h2 : sigma 1 n * ((q3 - 1) * (q3 + 1) * (q3 + 3)) =
              S2 * ((sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) *
                ((q3 - 1) * (q3 + 2 - 1) * (q3 + 4 - 1))) := by
            rw [hsig_eq']; dsimp only [S2, S1]
            rw [show q3 + 2 - 1 = q3 + 1 by omega, show q3 + 4 - 1 = q3 + 3 by omega]; ring
          have h3 := Nat.mul_le_mul_left S2 hbm
          calc (2 * m2 * (q3 - 1) * (q3 + 1) * (q3 + 3)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5)
              = 2 * n * ((q3 - 1) * (q3 + 1) * (q3 + 3)) := by rw [hn_eq']; dsimp [m2, m1]; ring
            _ < sigma 1 n * ((q3 - 1) * (q3 + 1) * (q3 + 3)) := h1
            _ = S2 * ((sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) *
                  ((q3 - 1) * (q3 + 2 - 1) * (q3 + 4 - 1))) := h2
            _ ≤ S2 * ((q3 ^ f3 * q4 ^ f4 * q5 ^ f5) * (q3 * (q3 + 2) * (q3 + 4))) := h3
            _ = (S2 * q3 * (q3 + 2) * (q3 + 4)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
        exact Nat.lt_of_mul_lt_mul_right hsc
      have hab_q2_lo : 2 * m2 * (q2 + 1) * (q2 + 3) * (q2 + 5) < S2 * (q2 + 2) * (q2 + 4) * (q2 + 6) := by
        have hb3 := sigma_bound q3 f3 (q2 + 2) hq3p (by omega) hq3_lo
        have hb4 := sigma_bound q4 f4 (q2 + 4) hq4p (by omega) (by omega)
        have hb5 := sigma_bound q5 f5 (q2 + 6) hq5p (by omega) (by omega)
        have hbm := bound_mul (bound_mul hb3 hb4) hb5
        have hsc : (2 * m2 * (q2 + 1) * (q2 + 3) * (q2 + 5)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) <
            (S2 * (q2 + 2) * (q2 + 4) * (q2 + 6)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
          have h1 : 2 * n * ((q2 + 1) * (q2 + 3) * (q2 + 5)) < sigma 1 n * ((q2 + 1) * (q2 + 3) * (q2 + 5)) :=
            Nat.mul_lt_mul_of_pos_right habund (by positivity)
          have h2 : sigma 1 n * ((q2 + 1) * (q2 + 3) * (q2 + 5)) =
              S2 * ((sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) *
                ((q2 + 2 - 1) * (q2 + 4 - 1) * (q2 + 6 - 1))) := by
            rw [hsig_eq']; dsimp only [S2, S1]
            rw [show q2 + 2 - 1 = q2 + 1 by omega, show q2 + 4 - 1 = q2 + 3 by omega,
              show q2 + 6 - 1 = q2 + 5 by omega]; ring
          have h3 := Nat.mul_le_mul_left S2 hbm
          calc (2 * m2 * (q2 + 1) * (q2 + 3) * (q2 + 5)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5)
              = 2 * n * ((q2 + 1) * (q2 + 3) * (q2 + 5)) := by rw [hn_eq']; dsimp [m2, m1]; ring
            _ < sigma 1 n * ((q2 + 1) * (q2 + 3) * (q2 + 5)) := h1
            _ = S2 * ((sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) *
                  ((q2 + 2 - 1) * (q2 + 4 - 1) * (q2 + 6 - 1))) := h2
            _ ≤ S2 * ((q3 ^ f3 * q4 ^ f4 * q5 ^ f5) * ((q2 + 2) * (q2 + 4) * (q2 + 6))) := h3
            _ = (S2 * (q2 + 2) * (q2 + 4) * (q2 + 6)) * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by ring
        exact Nat.lt_of_mul_lt_mul_right hsc
      by_cases hfk2 : fastKill2 q1 q2 S2 = true
      · exact hgs_contra (goodSig_mul (goodSig_mul (goodSig_of_fastKill2 hfk2)))
      · have hq3_def_lo : S2 / (2 * m2 - S2) + 1 ≤ q3 := by
          set D2 := 2 * m2 - S2
          have h2m : 2 * m2 = S2 + D2 := by omega
          have hDq : S2 < D2 * q3 := by
            have : 2 * (m2 * q3) = S2 * q3 + D2 * q3 := by
              have h := congrArg (· * q3) h2m; rw [Nat.add_mul] at h; linarith
            have : S2 * (q3 + 1) = S2 * q3 + S2 := by ring
            omega
          have hD2_pos : 0 < D2 := by omega
          have : S2 / D2 < q3 := by
            by_contra! hle
            have := Nat.mul_le_mul_left D2 hle
            have := Nat.mul_div_le S2 D2
            omega
          omega
        have hq3_hi1 : q3 ≤ (3 * S2) / (2 * m2 - S2) + 1 := q_ub_of_ab3 hdef2 (by omega) hab_q3
        have hq3_sz : m2 * q3 * (q3 + 2) * (q3 + 4) ≤ limit := by
          calc m2 * q3 * (q3 + 2) * (q3 + 4)
              ≤ m2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
                rw [show m2 * q3 * (q3 + 2) * (q3 + 4) = m2 * (q3 * (q3 + 2) * (q3 + 4)) by ring]
                exact Nat.mul_le_mul_left m2 (Nat.mul_le_mul (Nat.mul_le_mul hq3_le_pow
                  (le_trans hq4_lo hq4_le_pow)) (le_trans (by omega) hq5_le_pow))
            _ = n := by rw [hn_eq']; dsimp [m2, m1]; ring
            _ ≤ limit := hn_le_lim
        have hq3_hi : q3 ≤ fastCbrtHi (limit / m2) ((3 * S2) / (2 * m2 - S2) + 1) := by
          apply le_fastCbrtHi _ hq3_hi1
          apply (Nat.le_div_iff_mul_le hm2_pos).mpr
          calc q3 * q3 * q3 * m2 = m2 * q3 * q3 * q3 := by ring
            _ ≤ m2 * q3 * (q3 + 2) * (q3 + 4) := Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)
            _ ≤ limit := hq3_sz
        simp only [checkQ2, show ¬ 2 * m2 ≤ S2 by omega,
          show ¬ S2 * (q2 + 2) * (q2 + 4) * (q2 + 6) ≤ 2 * m2 * (q2 + 1) * (q2 + 3) * (q2 + 5) by omega,
          Bool.eq_false_iff.mpr hfk2, decide_false, Bool.or_false, Bool.false_eq_true, if_false,
          Bool.and_eq_true] at hchk_q2
        rcases hchk_q2 with ⟨hf2_2, hf1_2⟩
        have hchk_q3 : checkQ3 q1 q2 q3 m3 S3 = true := by
          rcases (show f3 = 1 ∨ 2 ≤ f3 by omega) with hf3_1 | hf3_2
          · have hS3_eq : S3 = S2 * (q3 + 1) := by
              dsimp [S3]; rw [hf3_1, powerSum_eq_sigma hq3p]; simp [powerSum]
            have hm3_eq : m3 = m2 * q3 := by dsimp [m3]; rw [hf3_1, pow_one]
            have hmono1 : ∀ a b, a ≤ b →
                decide (limit < m2 * a * (a + 2) * (a + 4)) = true →
                decide (limit < m2 * b * (b + 2) * (b + 4)) = true := by
              intro a b hab h
              simp only [decide_eq_true_eq] at h ⊢
              have : m2 * a * (a + 2) * (a + 4) ≤ m2 * b * (b + 2) * (b + 4) :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)) (by omega)
              omega
            have hq3_f1 : (if adm30 q3 = true then
                if ((S2 % 3 != 0 && (q3 + 1) % 9 == 0) || Nat.gcd (q3 + 1) 77 != 1 ||
                    (q3 + 1) % q1 == 0 || (q3 + 1) % q2 == 0 || S2 % q3 == 0) = true then true
                else if 2 * m2 * (q3 - 1) * (q3 + 1) * (q3 + 3) < S2 * q3 * (q3 + 2) * (q3 + 4) then
                  checkQ3 q1 q2 q3 (m2 * q3) (S2 * (q3 + 1))
                else true else true) = true := by
              by_cases hS2_3 : (S2 % 3 == 0) = true
              · rw [if_pos hS2_3] at hf1_2
                have hq3_m3 : q3 % 3 = 1 := prime_mod3_eq_one_of_not_nine_dvd hq3p (by omega) (beq_iff_eq.mp hS2_3)
                  (fun h9 => hgs_contra (goodSig_mul (Or.inl (hS3_eq.symm ▸ h9))))
                exact checkWheel30_6_sound hmono1 hf1_2 hq3p (by omega) hq3_m3 (max_le hq3_lo hq3_def_lo) hq3_hi
                  (by simp only [decide_eq_false_iff_not]; omega)
              · rw [if_neg hS2_3] at hf1_2
                exact checkWheel30_sound hmono1 hf1_2 hq3p (by omega) (max_le hq3_lo hq3_def_lo) hq3_hi
                  (by simp only [decide_eq_false_iff_not]; omega)
            rw [if_pos (adm30_of_prime_ge31 hq3p (by omega))] at hq3_f1
            by_cases hkill : ((S2 % 3 != 0 && (q3 + 1) % 9 == 0) || Nat.gcd (q3 + 1) 77 != 1 ||
                (q3 + 1) % q1 == 0 || (q3 + 1) % q2 == 0 || S2 % q3 == 0) = true
            · exfalso
              simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hkill
              rcases hkill with (((⟨_, h9⟩ | hgcd) | hq1d) | hq2d) | hq3d
              · exact hgs_contra (goodSig_mul (hS3_eq.symm ▸ Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h9) S2)))
              · exact hgs_contra (goodSig_mul (hS3_eq.symm ▸ goodSig_mul_left (dvd_of_gcd_ne_one hgcd)))
              · exact hgs_contra (goodSig_mul (hS3_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hq1d) S2))))))
              · exact hgs_contra (goodSig_mul (hS3_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hq2d) S2)))))))
              · exact hgs_contra (goodSig_mul (hS3_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq3d) (q3 + 1)))))))))
            · rw [if_neg hkill, if_pos hab_q3] at hq3_f1
              rwa [← hm3_eq, ← hS3_eq] at hq3_f1
          · have hq3_sz2 : m2 * q3 * q3 * (q3 + 2) * (q3 + 4) ≤ limit := by
              have hq3sq : q3 * q3 ≤ q3 ^ f3 := by
                calc q3 * q3 = q3 ^ 2 := by ring
                  _ ≤ q3 ^ f3 := Nat.pow_le_pow_right hq3p.pos hf3_2
              calc m2 * q3 * q3 * (q3 + 2) * (q3 + 4)
                  ≤ m2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
                    rw [show m2 * q3 * q3 * (q3 + 2) * (q3 + 4) = m2 * ((q3 * q3) * (q3 + 2) * (q3 + 4)) by ring]
                    exact Nat.mul_le_mul_left m2 (Nat.mul_le_mul (Nat.mul_le_mul hq3sq
                      (le_trans hq4_lo hq4_le_pow)) (le_trans (by omega) hq5_le_pow))
                _ = n := by rw [hn_eq']; dsimp [m2, m1]; ring
                _ ≤ limit := hn_le_lim
            have hq3_cb := checkWheel30_sound
              (fun a b hab h => by
                simp only [decide_eq_true_eq] at h ⊢
                have : m2 * a * a * (a + 2) * (a + 4) ≤ m2 * b * b * (b + 2) * (b + 4) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) hab) (by omega)) (by omega)
                omega)
              hf2_2 hq3p (by omega) (max_le hq3_lo hq3_def_lo) hq3_hi
              (by simp only [decide_eq_false_iff_not]; omega)
            rw [if_pos (by simp [adm30_of_prime_ge31 hq3p (by omega), hab_q3])] at hq3_cb
            have hraw := scanPowers_sound hq3p.pos hf3_2 (e := f3)
              (by
                have h1 : m3 * ((q3 + 2) * (q3 + 4)) ≤ limit := by
                  calc m3 * ((q3 + 2) * (q3 + 4))
                      ≤ m3 * (q4 ^ f4 * q5 ^ f5) :=
                        Nat.mul_le_mul_left m3 (Nat.mul_le_mul (le_trans hq4_lo hq4_le_pow) (le_trans (by omega) hq5_le_pow))
                    _ = n := by rw [hn_eq']; dsimp [m3, m2, m1]; ring
                    _ ≤ limit := hn_le_lim
                exact (Nat.le_div_iff_mul_le (by positivity)).mpr h1)
              hq3_cb
            rwa [show S2 * powerSum q3 f3 = S3 by dsimp [S3]; rw [powerSum_eq_sigma hq3p]] at hraw
        clear hf2_2 hf1_2
        have hab_q4 : 2 * m3 * (q4 - 1) * (q4 + 1) < S3 * q4 * (q4 + 2) := by
          have hb4 := sigma_bound q4 f4 q4 hq4p (by omega) le_rfl
          have hb5 := sigma_bound q5 f5 (q4 + 2) hq5p (by omega) hq5_lo
          have hbm := bound_mul hb4 hb5
          have hsc : (2 * m3 * (q4 - 1) * (q4 + 1)) * (q4 ^ f4 * q5 ^ f5) <
              (S3 * q4 * (q4 + 2)) * (q4 ^ f4 * q5 ^ f5) := by
            have h1 : 2 * n * ((q4 - 1) * (q4 + 1)) < sigma 1 n * ((q4 - 1) * (q4 + 1)) :=
              Nat.mul_lt_mul_of_pos_right habund (by have : 0 < q4 - 1 := (by omega); positivity)
            have h2 : sigma 1 n * ((q4 - 1) * (q4 + 1)) =
                S3 * ((sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) * ((q4 - 1) * (q4 + 2 - 1))) := by
              rw [hsig_eq']; dsimp only [S3, S2, S1]
              rw [show q4 + 2 - 1 = q4 + 1 by omega]; ring
            have h3 := Nat.mul_le_mul_left S3 hbm
            calc (2 * m3 * (q4 - 1) * (q4 + 1)) * (q4 ^ f4 * q5 ^ f5)
                = 2 * n * ((q4 - 1) * (q4 + 1)) := by rw [hn_eq']; dsimp [m3, m2, m1]; ring
              _ < sigma 1 n * ((q4 - 1) * (q4 + 1)) := h1
              _ = S3 * ((sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) * ((q4 - 1) * (q4 + 2 - 1))) := h2
              _ ≤ S3 * ((q4 ^ f4 * q5 ^ f5) * (q4 * (q4 + 2))) := h3
              _ = (S3 * q4 * (q4 + 2)) * (q4 ^ f4 * q5 ^ f5) := by ring
          exact Nat.lt_of_mul_lt_mul_right hsc
        have hab_q3_lo : 2 * m3 * (q3 + 1) * (q3 + 3) < S3 * (q3 + 2) * (q3 + 4) := by
          have hb4 := sigma_bound q4 f4 (q3 + 2) hq4p (by omega) hq4_lo
          have hb5 := sigma_bound q5 f5 (q3 + 4) hq5p (by omega) (by omega)
          have hbm := bound_mul hb4 hb5
          have hsc : (2 * m3 * (q3 + 1) * (q3 + 3)) * (q4 ^ f4 * q5 ^ f5) <
              (S3 * (q3 + 2) * (q3 + 4)) * (q4 ^ f4 * q5 ^ f5) := by
            have h1 : 2 * n * ((q3 + 1) * (q3 + 3)) < sigma 1 n * ((q3 + 1) * (q3 + 3)) :=
              Nat.mul_lt_mul_of_pos_right habund (by positivity)
            have h2 : sigma 1 n * ((q3 + 1) * (q3 + 3)) =
                S3 * ((sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) * ((q3 + 2 - 1) * (q3 + 4 - 1))) := by
              rw [hsig_eq']; dsimp only [S3, S2, S1]
              rw [show q3 + 2 - 1 = q3 + 1 by omega, show q3 + 4 - 1 = q3 + 3 by omega]; ring
            have h3 := Nat.mul_le_mul_left S3 hbm
            calc (2 * m3 * (q3 + 1) * (q3 + 3)) * (q4 ^ f4 * q5 ^ f5)
                = 2 * n * ((q3 + 1) * (q3 + 3)) := by rw [hn_eq']; dsimp [m3, m2, m1]; ring
              _ < sigma 1 n * ((q3 + 1) * (q3 + 3)) := h1
              _ = S3 * ((sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) * ((q3 + 2 - 1) * (q3 + 4 - 1))) := h2
              _ ≤ S3 * ((q4 ^ f4 * q5 ^ f5) * ((q3 + 2) * (q3 + 4))) := h3
              _ = (S3 * (q3 + 2) * (q3 + 4)) * (q4 ^ f4 * q5 ^ f5) := by ring
          exact Nat.lt_of_mul_lt_mul_right hsc
        by_cases hfk3 : fastKill3 q1 q2 q3 S3 = true
        · exact hgs_contra (goodSig_mul (goodSig_of_fastKill3 hfk3))
        · have hq4_def_lo : S3 / (2 * m3 - S3) + 1 ≤ q4 := by
            set D3 := 2 * m3 - S3
            have h2m : 2 * m3 = S3 + D3 := by omega
            have hDq : S3 < D3 * q4 := by
              have : 2 * (m3 * q4) = S3 * q4 + D3 * q4 := by
                have h := congrArg (· * q4) h2m; rw [Nat.add_mul] at h; linarith
              have : S3 * (q4 + 1) = S3 * q4 + S3 := by ring
              omega
            have hD3_pos : 0 < D3 := by omega
            have : S3 / D3 < q4 := by
              by_contra! hle
              have := Nat.mul_le_mul_left D3 hle
              have := Nat.mul_div_le S3 D3
              omega
            omega
          have hq4_hi1 : q4 ≤ (2 * S3) / (2 * m3 - S3) + 1 := q_ub_of_ab2 hdef3 (by omega) hab_q4
          simp only [checkQ3, show ¬ 2 * m3 ≤ S3 by omega,
            show ¬ S3 * (q3 + 2) * (q3 + 4) ≤ 2 * m3 * (q3 + 1) * (q3 + 3) by omega,
            Bool.eq_false_iff.mpr hfk3, decide_false, Bool.or_false, Bool.false_eq_true, if_false,
            Bool.and_eq_true] at hchk_q3
          rcases hchk_q3 with ⟨hf2_3, hf1_3⟩
          have hm4q5 : m4 * q5 ^ f5 = n := by rw [hn_eq']; dsimp [m4, m3, m2, m1]; ring
          have hsig_m4q5 : S4 * powerSum q5 f5 = sigma 1 n := by
            rw [← powerSum_eq_sigma hq5p, hsig_eq']; dsimp only [S4, S3, S2, S1]; ring
          rcases (show f4 = 1 ∨ 2 ≤ f4 by omega) with hf4_1 | hf4_2
          · have hS4_eq : S4 = S3 * (q4 + 1) := by
              dsimp [S4]; rw [hf4_1, powerSum_eq_sigma hq4p]; simp [powerSum]
            have hm4_eq : m4 = m3 * q4 := by dsimp [m4]; rw [hf4_1, pow_one]
            have hq4_sz : m3 * q4 * (q4 + 2) ≤ limit := by
              calc m3 * q4 * (q4 + 2)
                  ≤ m3 * (q4 ^ f4 * q5 ^ f5) := by
                    rw [show m3 * q4 * (q4 + 2) = m3 * (q4 * (q4 + 2)) by ring]
                    exact Nat.mul_le_mul_left m3 (Nat.mul_le_mul hq4_le_pow (le_trans hq5_lo hq5_le_pow))
                _ = n := by rw [hn_eq']; dsimp [m3, m2, m1]; ring
                _ ≤ limit := hn_le_lim
            have hq4_hi : q4 ≤ fastSqrtHi (limit / m3) ((2 * S3) / (2 * m3 - S3) + 1) := by
              apply le_fastSqrtHi _ hq4_hi1
              apply (Nat.le_div_iff_mul_le hm3_pos).mpr
              calc q4 * q4 * m3 = m3 * q4 * q4 := by ring
                _ ≤ m3 * q4 * (q4 + 2) := Nat.mul_le_mul_left _ (by omega)
                _ ≤ limit := hq4_sz
            have hmono1 : ∀ a b, a ≤ b →
                decide (limit < m3 * a * (a + 2)) = true →
                decide (limit < m3 * b * (b + 2)) = true := by
              intro a b hab h
              simp only [decide_eq_true_eq] at h ⊢
              have : m3 * a * (a + 2) ≤ m3 * b * (b + 2) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) (by omega)
              omega
            have hq4_f1 : (if adm30 q4 = true then
                if ((S3 % 3 != 0 && (q4 + 1) % 9 == 0) || Nat.gcd (q4 + 1) 77 != 1 ||
                    (q4 + 1) % q1 == 0 || (q4 + 1) % q2 == 0 || (q4 + 1) % q3 == 0 || S3 % q4 == 0) = true then true
                else if 2 * m3 * (q4 - 1) * (q4 + 1) < S3 * q4 * (q4 + 2) then
                  checkLastCore q4 (m3 * q4) (S3 * (q4 + 1))
                else true else true) = true := by
              by_cases hS3_3 : (S3 % 3 == 0) = true
              · rw [if_pos hS3_3] at hf1_3
                have hq4_m3 : q4 % 3 = 1 := prime_mod3_eq_one_of_not_nine_dvd hq4p (by omega) (beq_iff_eq.mp hS3_3)
                  (fun h9 => hgs_contra (Or.inl (hS4_eq.symm ▸ h9)))
                exact checkWheel30_6_sound hmono1 hf1_3 hq4p (by omega) hq4_m3 (max_le hq4_lo hq4_def_lo) hq4_hi
                  (by simp only [decide_eq_false_iff_not]; omega)
              · rw [if_neg hS3_3] at hf1_3
                exact checkWheel30_sound hmono1 hf1_3 hq4p (by omega) (max_le hq4_lo hq4_def_lo) hq4_hi
                  (by simp only [decide_eq_false_iff_not]; omega)
            rw [if_pos (adm30_of_prime_ge31 hq4p (by omega))] at hq4_f1
            by_cases hkill : ((S3 % 3 != 0 && (q4 + 1) % 9 == 0) || Nat.gcd (q4 + 1) 77 != 1 ||
                (q4 + 1) % q1 == 0 || (q4 + 1) % q2 == 0 || (q4 + 1) % q3 == 0 || S3 % q4 == 0) = true
            · simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hkill
              rcases hkill with ((((⟨_, h9⟩ | hgcd) | hq1d) | hq2d) | hq3d) | hq4d
              · exact hgs_contra (hS4_eq.symm ▸ Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h9) S3))
              · exact hgs_contra (hS4_eq.symm ▸ goodSig_mul_left (dvd_of_gcd_ne_one hgcd))
              · exact hgs_contra (hS4_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hq1d) S3)))))
              · exact hgs_contra (hS4_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hq2d) S3))))))
              · exact hgs_contra (hS4_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hq3d) S3)))))))
              · exact hgs_contra (hS4_eq.symm ▸ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hq4d) (q4 + 1))))))))
            · rw [if_neg hkill, if_pos hab_q4] at hq4_f1
              rw [← hm4_eq, ← hS4_eq] at hq4_f1
              have hlast := checkLastCore_sound hq4_f1 hdef4 hq5p (by omega) hq5_lo
                (adm_of_prime_ge31 hq5p (by omega)) hf5
                (by rw [hm4q5]; exact hn_le_lim)
                (by rw [hm4q5, hsig_m4q5]; exact habund) hprim5
              rcases hE_bad with h | h | h <;>
                [exact hlast.1 (by rwa [hsig_m4q5, hm4q5]);
                 exact hlast.2.1 (by rwa [hsig_m4q5, hm4q5]);
                 exact hlast.2.2 (by rwa [hsig_m4q5, hm4q5])]
          · have hq4_sz2 : m3 * q4 * q4 * (q4 + 2) ≤ limit := by
              have hq4sq : q4 * q4 ≤ q4 ^ f4 := by
                calc q4 * q4 = q4 ^ 2 := by ring
                  _ ≤ q4 ^ f4 := Nat.pow_le_pow_right hq4p.pos hf4_2
              calc m3 * q4 * q4 * (q4 + 2)
                  ≤ m3 * (q4 ^ f4 * q5 ^ f5) := by
                    rw [show m3 * q4 * q4 * (q4 + 2) = m3 * ((q4 * q4) * (q4 + 2)) by ring]
                    exact Nat.mul_le_mul_left m3 (Nat.mul_le_mul hq4sq (le_trans hq5_lo hq5_le_pow))
                _ = n := by rw [hn_eq']; dsimp [m3, m2, m1]; ring
                _ ≤ limit := hn_le_lim
            have hq4_hi2 : q4 ≤ fastCbrtHi (limit / m3) ((2 * S3) / (2 * m3 - S3) + 1) := by
              apply le_fastCbrtHi _ hq4_hi1
              apply (Nat.le_div_iff_mul_le hm3_pos).mpr
              calc q4 * q4 * q4 * m3 = m3 * q4 * q4 * q4 := by ring
                _ ≤ m3 * q4 * q4 * (q4 + 2) := Nat.mul_le_mul_left _ (by omega)
                _ ≤ limit := hq4_sz2
            have hq4_cb := checkWheel30_sound
              (fun a b hab h => by
                simp only [decide_eq_true_eq] at h ⊢
                have : m3 * a * a * (a + 2) ≤ m3 * b * b * (b + 2) :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hab) hab) (by omega)
                omega)
              hf2_3 hq4p (by omega) (max_le hq4_lo hq4_def_lo) hq4_hi2
              (by simp only [decide_eq_false_iff_not]; omega)
            rw [if_pos (by simp [adm30_of_prime_ge31 hq4p (by omega), hab_q4])] at hq4_cb
            have hchk_last_raw := scanPowers_sound hq4p.pos hf4_2 (e := f4)
              (by
                have h1 : m4 * (q4 + 2) ≤ limit := by
                  calc m4 * (q4 + 2) ≤ m4 * q5 ^ f5 := Nat.mul_le_mul_left m4 (le_trans hq5_lo hq5_le_pow)
                    _ = n := by rw [hn_eq']; dsimp [m4, m3, m2, m1]; ring
                    _ ≤ limit := hn_le_lim
                exact (Nat.le_div_iff_mul_le (by omega)).mpr h1)
              hq4_cb
            have hchk_last : checkLast q1 q2 q3 q4 m4 S4 = true := by
              rwa [show S3 * powerSum q4 f4 = S4 by dsimp [S4]; rw [powerSum_eq_sigma hq4p]] at hchk_last_raw
            have hlast := checkLast_sound hchk_last hdef4 hq5p (by omega) hq5_lo
              (adm_of_prime_ge31 hq5p (by omega)) hf5
              (by rw [hm4q5]; exact hn_le_lim)
              (by rw [hm4q5, hsig_m4q5]; exact habund) hprim5
            rcases hlast with ⟨hne2, hne6, hne26⟩ | hgs
            · rcases hE_bad with h | h | h <;>
                [exact hne2 (by rwa [hsig_m4q5, hm4q5]);
                 exact hne6 (by rwa [hsig_m4q5, hm4q5]);
                 exact hne26 (by rwa [hsig_m4q5, hm4q5])]
            · exact hgs_contra hgs

set_option maxHeartbeats 1200000 in
theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | _⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, _⟩
    rcases x0 with ⟨p0', e0⟩; rcases x1 with ⟨p1', e1⟩; rcases x2 with ⟨p2', e2⟩
    have hp0 : p0' = 3 := h0.2.1.symm
    have he0 : 3 ≤ e0 := h0.2.2.1
    have hp1 : p1' = 7 := h1.2.1.symm
    have he1 : e1 = 1 := (h1.2.2.2 rfl).symm
    have hp2 : p2' = 11 := h2.2.1.symm
    have he2 : 1 ≤ e2 := h2.2.2.1
    subst hp0; subst hp1; subst he1; subst hp2
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | ⟨y4, _ | ⟨y5, _ | _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y1 with ⟨q1, f1⟩; rcases y2 with ⟨q2, f2⟩; rcases y3 with ⟨q3, f3⟩
      rcases y4 with ⟨q4, f4⟩; rcases y5 with ⟨q5, f5⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨hq1_lo, _, hq1p, hq1o, hf1,
        hq2_lo, _, hq2p, hq2o, hf2,
        hq3_lo, _, hq3p, hq3o, hf3,
        hq4_lo, _, hq4p, hq4o, hf4,
        hq5_lo, _, hq5p, hq5o, hf5, _⟩
      have hq1_min : 53 ≤ q1 := by omega
      have hq2_min : 59 ≤ q2 := by
        have hlo : 55 ≤ q2 := by omega
        by_contra! hlt_p
        interval_cases q2 <;> exact absurd hq2p (by norm_num)
      have hq3_min : 61 ≤ q3 := by omega
      have hq4_min : 67 ≤ q4 := by
        have hlo : 63 ≤ q4 := by omega
        by_contra! hlt_p
        interval_cases q4 <;> exact absurd hq4p (by norm_num)
      have hq5_min : 71 ≤ q5 := by
        have hlo : 69 ≤ q5 := by omega
        by_contra! hlt_p
        interval_cases q5 <;> exact absurd hq5p (by norm_num)
      have hn_eq : n = 3 ^ e0 * 7 ^ 1 * 11 ^ e2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
        dsimp only [n]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      have hsig_eq : sigma 1 n = sigma 1 (3 ^ e0) * sigma 1 (7 ^ 1) * sigma 1 (11 ^ e2) *
          (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)) := by
        dsimp only [n]
        rw [sigma_list _ hprimes hpw]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      let K_slot : ℕ := 3 ^ (e0 - 3) * 11 ^ (e2 - 1)
      let m_s0 : ℕ := B0 * 3 ^ (e0 - 3)
      let m_s2 : ℕ := m_s0 * 11 ^ (e2 - 1)
      let m1 : ℕ := m_s2 * q1 ^ f1
      let m2 : ℕ := m1 * q2 ^ f2
      let m3 : ℕ := m2 * q3 ^ f3
      let m4 : ℕ := m3 * q4 ^ f4
      let m5 : ℕ := m4 * q5 ^ f5
      have hms_last_eq : m_s2 = 3 ^ e0 * 7 ^ 1 * 11 ^ e2 := by
        dsimp [m_s2, m_s0, B0]
        have hpow0 : 27 * 3 ^ (e0 - 3) = 3 ^ e0 := by
          calc 27 * 3 ^ (e0 - 3) = 3 ^ 3 * 3 ^ (e0 - 3) := by norm_num
            _ = 3 ^ (3 + (e0 - 3)) := (pow_add 3 3 (e0 - 3)).symm
            _ = 3 ^ e0 := by rw [show 3 + (e0 - 3) = e0 by omega]
        have hpow2 : 11 * 11 ^ (e2 - 1) = 11 ^ e2 := by
          rw [← pow_succ', show e2 - 1 + 1 = e2 by omega]
        calc 2079 * 3 ^ (e0 - 3) * 11 ^ (e2 - 1)
            = (27 * 3 ^ (e0 - 3)) * 7 ^ 1 * (11 * 11 ^ (e2 - 1)) := by ring
          _ = 3 ^ e0 * 7 ^ 1 * 11 ^ e2 := by rw [hpow0, hpow2]
      have hm5_eq : n = m5 := by
        rw [hn_eq, ← hms_last_eq]; dsimp [m5, m4, m3, m2, m1]; ring
      have hK_slot_pos : 0 < K_slot := by positivity
      have hm_s0_pos : 0 < m_s0 := by dsimp [m_s0, B0]; positivity
      have hm_s2_pos : 0 < m_s2 := Nat.mul_pos hm_s0_pos (by positivity)
      have hm1_pos : 0 < m1 := Nat.mul_pos hm_s2_pos (Nat.pow_pos hq1p.pos)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
      have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hq4p.pos)
      have hq1_le_pow : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
      have hq2_le_pow : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
      have hq3_le_pow : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
      have hq4_le_pow : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
      have hq5_le_pow : q5 ≤ q5 ^ f5 := Nat.le_self_pow (by omega) q5
      have hcov_s0 : Covered m_s0.properDivisors C0 (T0 * 3 ^ (e0 - 3)) :=
        cover_mul_pow (by dsimp [B0]; omega) (by omega) res_3 baseCover (by dsimp [T0, C0]; omega) (e0 - 3)
      have hcov_slot : Covered m_s2.properDivisors C0 (T0 * K_slot) := by
        have hres : Residues m_s0 11 17 := residues_mono (dvd_mul_right B0 _) hm_s0_pos res_11
        have hTle : T0 ≤ T0 * 3 ^ (e0 - 3) := Nat.le_mul_of_pos_right T0 (by positivity)
        simpa only [K_slot, mul_assoc] using
          cover_mul_pow hm_s0_pos (by omega) hres hcov_s0 (by dsimp [T0, C0] at hTle ⊢; omega) (e2 - 1)
      have hnd_ms : ∀ {q : ℕ}, q.Prime → 53 ≤ q → ¬ q ∣ m_s2 := by
        intro q hqp hqlo
        rw [hms_last_eq, not_dvd_mul_iff hqp, not_dvd_mul_iff hqp]
        exact ⟨⟨not_dvd_prime_pow_of_ne hqp (by decide) (by omega),
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩,
          not_dvd_prime_pow_of_ne hqp (by decide) (by omega)⟩
      have hn_le_lim : n ≤ limit := by dsimp [limit]; omega
      have habund_pre : 2 * n < sigma 1 n := by
        simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp hweird.1
      have hq1_step : q1 * (C0 + 1) + C0 ≤ T0 * K_slot + 2 := by
        by_cases hK1 : K_slot = 1
        · have he0_3 : e0 = 3 := by
            by_contra hne
            have h3 : 3 ≤ 3 ^ (e0 - 3) := Nat.le_self_pow (by omega) 3
            have h11 : 1 ≤ 11 ^ (e2 - 1) := Nat.one_le_pow _ _ (by omega)
            have : 3 ≤ K_slot := by dsimp [K_slot]; exact le_trans (by omega) (Nat.mul_le_mul h3 h11)
            omega
          have he2_1 : e2 = 1 := by
            by_contra hne
            have h3 : 1 ≤ 3 ^ (e0 - 3) := Nat.one_le_pow _ _ (by omega)
            have h11 : 11 ≤ 11 ^ (e2 - 1) := Nat.le_self_pow (by omega) 11
            have : 11 ≤ K_slot := by dsimp [K_slot]; exact le_trans (by omega) (Nat.mul_le_mul h3 h11)
            omega
          have hq1_le61 : q1 ≤ 61 := by
            by_contra! hgt
            have hq1_63 : 63 ≤ q1 := by rcases hq1o with ⟨u, hu⟩; omega
            have hb_s0 : sigma 1 (3 ^ e0) * 27 ≤ 3 ^ e0 * 40 := by rw [he0_3, sigma_3_3]; norm_num
            have hb_s1 : sigma 1 (7 ^ 1) * 7 ≤ 7 ^ 1 * 8 := by rw [sigma_7_1]; norm_num
            have hb_s2 : sigma 1 (11 ^ e2) * 11 ≤ 11 ^ e2 * 12 := by rw [he2_1, sigma_11_1]; norm_num
            have hbq1 := sigma_bound q1 f1 63 hq1p (by omega) hq1_63
            have hbq2 := sigma_bound q2 f2 65 hq2p (by omega) (by omega)
            have hbq3 := sigma_bound q3 f3 67 hq3p (by omega) (by omega)
            have hbq4 := sigma_bound q4 f4 69 hq4p (by omega) (by omega)
            have hbq5 := sigma_bound q5 f5 71 hq5p (by omega) (by omega)
            have hbm := bound_mul (bound_mul (bound_mul hb_s0 hb_s1) hb_s2)
              (bound_mul (bound_mul (bound_mul hbq1 hbq2) hbq3) (bound_mul hbq4 hbq5))
            have hsr : sigma 1 (3 ^ e0) * sigma 1 (7 ^ 1) * sigma 1 (11 ^ e2) *
                (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) =
                sigma 1 n := by rw [hsig_eq]; ring
            have hnr : 3 ^ e0 * 7 ^ 1 * 11 ^ e2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) = n := by
              rw [hn_eq]; ring
            rw [hsr, hnr] at hbm
            have h2n : 2 * n * (27 * 7 * 11 * (62 * 64 * 66 * (68 * 70))) <
                sigma 1 n * (27 * 7 * 11 * (62 * 64 * 66 * (68 * 70))) :=
              Nat.mul_lt_mul_of_pos_right habund_pre (by norm_num)
            have hcmp : 40 * 8 * 12 * (63 * 65 * 67 * (69 * 71)) <
                2 * (27 * 7 * 11 * (62 * 64 * 66 * (68 * 70))) := by norm_num
            have hle : sigma 1 n * (27 * 7 * 11 * (62 * 64 * 66 * (68 * 70))) ≤
                n * (40 * 8 * 12 * (63 * 65 * 67 * (69 * 71))) := hbm
            have hlt2 : n * (40 * 8 * 12 * (63 * 65 * 67 * (69 * 71))) <
                n * (2 * (27 * 7 * 11 * (62 * 64 * 66 * (68 * 70)))) :=
              Nat.mul_lt_mul_of_pos_left hcmp (by rw [hm5_eq]; dsimp [m5]; positivity)
            linarith
          dsimp [T0, C0]; rw [hK1]; omega
        · have hK3 : 3 ≤ K_slot := by
            by_cases he0_3 : e0 = 3
            · have he2_2 : 2 ≤ e2 := by
                by_contra hlt2
                have : e2 = 1 := by omega
                dsimp [K_slot] at hK1
                rw [he0_3, this] at hK1
                simp at hK1
              have h11 : 11 ≤ 11 ^ (e2 - 1) := Nat.le_self_pow (by omega) 11
              have h3 : 1 ≤ 3 ^ (e0 - 3) := Nat.one_le_pow _ _ (by omega)
              dsimp [K_slot]; exact le_trans (by omega) (Nat.mul_le_mul h3 h11)
            · have h3 : 3 ≤ 3 ^ (e0 - 3) := Nat.le_self_pow (by omega) 3
              have h11 : 1 ≤ 11 ^ (e2 - 1) := Nat.one_le_pow _ _ (by omega)
              dsimp [K_slot]; exact le_trans (by omega) (Nat.mul_le_mul h3 h11)
          have hq1_le81 : q1 ≤ 81 := by
            by_contra! hgt
            have hq1_83 : 83 ≤ q1 := by rcases hq1o with ⟨u, hu⟩; omega
            have hb_s0 := sigma_bound 3 e0 3 (by decide) (by omega) le_rfl
            have hb_s1 : sigma 1 (7 ^ 1) * 7 ≤ 7 ^ 1 * 8 := by rw [sigma_7_1]; norm_num
            have hb_s2 := sigma_bound 11 e2 11 (by decide) (by omega) le_rfl
            have hbq1 := sigma_bound q1 f1 83 hq1p (by omega) hq1_83
            have hbq2 := sigma_bound q2 f2 85 hq2p (by omega) (by omega)
            have hbq3 := sigma_bound q3 f3 87 hq3p (by omega) (by omega)
            have hbq4 := sigma_bound q4 f4 89 hq4p (by omega) (by omega)
            have hbq5 := sigma_bound q5 f5 91 hq5p (by omega) (by omega)
            have hbm := bound_mul (bound_mul (bound_mul hb_s0 hb_s1) hb_s2)
              (bound_mul (bound_mul (bound_mul hbq1 hbq2) hbq3) (bound_mul hbq4 hbq5))
            have hsr : sigma 1 (3 ^ e0) * sigma 1 (7 ^ 1) * sigma 1 (11 ^ e2) *
                (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) =
                sigma 1 n := by rw [hsig_eq]; ring
            have hnr : 3 ^ e0 * 7 ^ 1 * 11 ^ e2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) = n := by
              rw [hn_eq]; ring
            rw [hsr, hnr] at hbm
            have h2n : 2 * n * (2 * 7 * 10 * (82 * 84 * 86 * (88 * 90))) <
                sigma 1 n * (2 * 7 * 10 * (82 * 84 * 86 * (88 * 90))) :=
              Nat.mul_lt_mul_of_pos_right habund_pre (by norm_num)
            have hcmp : 3 * 8 * 11 * (83 * 85 * 87 * (89 * 91)) <
                2 * (2 * 7 * 10 * (82 * 84 * 86 * (88 * 90))) := by norm_num
            have hle : sigma 1 n * (2 * 7 * 10 * (82 * 84 * 86 * (88 * 90))) ≤
                n * (3 * 8 * 11 * (83 * 85 * 87 * (89 * 91))) := hbm
            have hlt2 : n * (3 * 8 * 11 * (83 * 85 * 87 * (89 * 91))) <
                n * (2 * (2 * 7 * 10 * (82 * 84 * 86 * (88 * 90)))) :=
              Nat.mul_lt_mul_of_pos_left hcmp (by rw [hm5_eq]; dsimp [m5]; positivity)
            linarith
          dsimp [T0, C0]; omega
      have hq2_step : q2 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1) + 2 := by
        have hq2_le97 : q2 ≤ 97 := by
          by_contra! hgt
          have hq2_99 : 99 ≤ q2 := by rcases hq2o with ⟨u, hu⟩; omega
          have hb_s0 := sigma_bound 3 e0 3 (by decide) (by omega) le_rfl
          have hb_s1 : sigma 1 (7 ^ 1) * 7 ≤ 7 ^ 1 * 8 := by rw [sigma_7_1]; norm_num
          have hb_s2 := sigma_bound 11 e2 11 (by decide) (by omega) le_rfl
          have hbq1 := sigma_bound q1 f1 53 hq1p (by omega) hq1_min
          have hbq2 := sigma_bound q2 f2 99 hq2p (by omega) hq2_99
          have hbq3 := sigma_bound q3 f3 101 hq3p (by omega) (by omega)
          have hbq4 := sigma_bound q4 f4 103 hq4p (by omega) (by omega)
          have hbq5 := sigma_bound q5 f5 105 hq5p (by omega) (by omega)
          have hbm := bound_mul (bound_mul (bound_mul hb_s0 hb_s1) hb_s2)
            (bound_mul (bound_mul (bound_mul hbq1 hbq2) hbq3) (bound_mul hbq4 hbq5))
          have hsr : sigma 1 (3 ^ e0) * sigma 1 (7 ^ 1) * sigma 1 (11 ^ e2) *
              (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) =
              sigma 1 n := by rw [hsig_eq]; ring
          have hnr : 3 ^ e0 * 7 ^ 1 * 11 ^ e2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) = n := by
            rw [hn_eq]; ring
          rw [hsr, hnr] at hbm
          have h2n : 2 * n * (2 * 7 * 10 * (52 * 98 * 100 * (102 * 104))) <
              sigma 1 n * (2 * 7 * 10 * (52 * 98 * 100 * (102 * 104))) :=
            Nat.mul_lt_mul_of_pos_right habund_pre (by norm_num)
          have hcmp : 3 * 8 * 11 * (53 * 99 * 101 * (103 * 105)) <
              2 * (2 * 7 * 10 * (52 * 98 * 100 * (102 * 104))) := by norm_num
          have hle : sigma 1 n * (2 * 7 * 10 * (52 * 98 * 100 * (102 * 104))) ≤
              n * (3 * 8 * 11 * (53 * 99 * 101 * (103 * 105))) := hbm
          have hlt2 : n * (3 * 8 * 11 * (53 * 99 * 101 * (103 * 105))) <
              n * (2 * (2 * 7 * 10 * (52 * 98 * 100 * (102 * 104)))) :=
            Nat.mul_lt_mul_of_pos_left hcmp (by rw [hm5_eq]; dsimp [m5]; positivity)
          linarith
        have hX1 : 53 ≤ K_slot * q1 ^ f1 := by
          calc 53 = 1 * 53 := by norm_num
            _ ≤ K_slot * q1 ^ f1 := Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow)
        dsimp [T0, C0]; omega
      have hq3_step : q3 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1 * q2 ^ f2) (q := q3) (rem := 3) (mp := 3127) (lim := limit)
        · calc 3127 = 1 * 53 * 59 := by norm_num
            _ ≤ K_slot * q1 ^ f1 * q2 ^ f2 :=
              Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2) * q3 ^ 3
              = m2 * (q3 * q3 * q3) := by dsimp [m2, m1, m_s2, m_s0, K_slot]; ring
            _ ≤ m2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
                apply Nat.mul_le_mul_left
                exact Nat.mul_le_mul (Nat.mul_le_mul hq3_le_pow (le_trans (by omega) hq4_le_pow))
                  (le_trans (by omega) hq5_le_pow)
            _ = n := by rw [hm5_eq]; dsimp [m5, m4, m3]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq4_step : q4 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) + 2 := by
        apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) (q := q4) (rem := 2) (mp := 190747) (lim := limit)
        · calc 190747 = 1 * 53 * 59 * 61 := by norm_num
            _ ≤ K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hK_slot_pos (le_trans hq1_min hq1_le_pow))
                (le_trans hq2_min hq2_le_pow)) (le_trans hq3_min hq3_le_pow)
        · omega
        · dsimp [T0, C0]; omega
        · omega
        · calc B0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) * q4 ^ 2
              = m3 * (q4 * q4) := by dsimp [m3, m2, m1, m_s2, m_s0, K_slot]; ring
            _ ≤ m3 * (q4 ^ f4 * q5 ^ f5) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul hq4_le_pow (le_trans (by omega) hq5_le_pow))
            _ = n := by rw [hm5_eq]; dsimp [m5, m4]; ring
            _ ≤ limit := hn_le_lim
        · dsimp [B0, T0, C0, limit]; norm_num
      have hq5_step : q5 * (C0 + 1) + C0 ≤ T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) + 2 := by
        set X4 := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4
        by_cases hX4 : 88825000 ≤ X4
        · apply step_bound_of_pow (B := B0) (T := T0) (C := C0) (X := X4) (q := q5) (rem := 1) (mp := 88825000) (lim := limit)
            hX4 (by omega) (by dsimp [T0, C0]; omega) (by omega)
          · calc B0 * X4 * q5 ^ 1
                = m4 * q5 := by dsimp [X4, m4, m3, m2, m1, m_s2, m_s0, K_slot]; ring
              _ ≤ m4 * q5 ^ f5 := Nat.mul_le_mul_left _ hq5_le_pow
              _ = n := hm5_eq.symm
              _ ≤ limit := hn_le_lim
          · dsimp [B0, T0, C0, limit]; norm_num
        · have hq14 : 12780049 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
            calc 12780049 = 53 * 59 * 61 * 67 := by norm_num
              _ ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 :=
                Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq1_min hq1_le_pow)
                  (le_trans hq2_min hq2_le_pow)) (le_trans hq3_min hq3_le_pow))
                  (le_trans hq4_min hq4_le_pow)
          have hK_le6 : K_slot ≤ 6 := by
            have hmul : K_slot * 12780049 ≤ X4 := by
              rw [show X4 = K_slot * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) by dsimp [X4]; ring]
              exact Nat.mul_le_mul_left K_slot hq14
            omega
          have he2_1 : e2 = 1 := by
            by_contra hne
            have h11 : 11 ≤ 11 ^ (e2 - 1) := Nat.le_self_pow (by omega) 11
            have h3 : 1 ≤ 3 ^ (e0 - 3) := Nat.one_le_pow _ _ (by omega)
            have : 11 ≤ K_slot := by dsimp [K_slot]; exact le_trans (by omega) (Nat.mul_le_mul h3 h11)
            omega
          have he0_le4 : e0 ≤ 4 := by
            by_contra! hgt
            have h9 : 9 ≤ 3 ^ (e0 - 3) := by
              calc 9 = 3 ^ 2 := by norm_num
                _ ≤ 3 ^ (e0 - 3) := Nat.pow_le_pow_right (by omega) (by omega)
            have h11 : 1 ≤ 11 ^ (e2 - 1) := Nat.one_le_pow _ _ (by omega)
            have : 9 ≤ K_slot := by dsimp [K_slot]; exact le_trans (by omega) (Nat.mul_le_mul h9 h11)
            omega
          have hq5_le284 : q5 ≤ 284 := by
            by_contra! hgt
            have hb_s0 : sigma 1 (3 ^ e0) * 81 ≤ 3 ^ e0 * 121 := by
              have : e0 = 3 ∨ e0 = 4 := by omega
              rcases this with h3 | h4
              · rw [h3, sigma_3_3]; norm_num
              · rw [h4, sigma_3_4]; norm_num
            have hb_s1 : sigma 1 (7 ^ 1) * 7 ≤ 7 ^ 1 * 8 := by rw [sigma_7_1]; norm_num
            have hb_s2 : sigma 1 (11 ^ e2) * 11 ≤ 11 ^ e2 * 12 := by rw [he2_1, sigma_11_1]; norm_num
            have hbq1 := sigma_bound q1 f1 53 hq1p (by omega) hq1_min
            have hbq2 := sigma_bound q2 f2 59 hq2p (by omega) hq2_min
            have hbq3 := sigma_bound q3 f3 61 hq3p (by omega) hq3_min
            have hbq4 := sigma_bound q4 f4 67 hq4p (by omega) hq4_min
            have hbq5 := sigma_bound q5 f5 285 hq5p (by omega) (by omega)
            have hbm := bound_mul (bound_mul (bound_mul hb_s0 hb_s1) hb_s2)
              (bound_mul (bound_mul (bound_mul hbq1 hbq2) hbq3) (bound_mul hbq4 hbq5))
            have hsr : sigma 1 (3 ^ e0) * sigma 1 (7 ^ 1) * sigma 1 (11 ^ e2) *
                (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) =
                sigma 1 n := by rw [hsig_eq]; ring
            have hnr : 3 ^ e0 * 7 ^ 1 * 11 ^ e2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) = n := by
              rw [hn_eq]; ring
            rw [hsr, hnr] at hbm
            have h2n : 2 * n * (81 * 7 * 11 * (52 * 58 * 60 * (66 * 284))) <
                sigma 1 n * (81 * 7 * 11 * (52 * 58 * 60 * (66 * 284))) :=
              Nat.mul_lt_mul_of_pos_right habund_pre (by norm_num)
            have hcmp : 121 * 8 * 12 * (53 * 59 * 61 * (67 * 285)) <
                2 * (81 * 7 * 11 * (52 * 58 * 60 * (66 * 284))) := by norm_num
            have hle : sigma 1 n * (81 * 7 * 11 * (52 * 58 * 60 * (66 * 284))) ≤
                n * (121 * 8 * 12 * (53 * 59 * 61 * (67 * 285))) := hbm
            have hlt2 : n * (121 * 8 * 12 * (53 * 59 * 61 * (67 * 285))) <
                n * (2 * (81 * 7 * 11 * (52 * 58 * 60 * (66 * 284)))) :=
              Nat.mul_lt_mul_of_pos_left hcmp (by rw [hm5_eq]; dsimp [m5]; positivity)
            linarith
          have hX4_ge : 12780049 ≤ X4 := by
            rw [show X4 = K_slot * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) by dsimp [X4]; ring]
            exact le_trans (by omega) (Nat.mul_le_mul hK_slot_pos hq14)
          dsimp [T0, C0]; omega
      have hcov1 : Covered m1.properDivisors C0 (T0 * (K_slot * q1 ^ f1)) := by
        simpa only [mul_assoc] using
          cover_mul_fresh_pow hm_s2_pos hq1p.pos (by dsimp [C0]; omega) (hnd_ms hq1p hq1_lo) hcov_slot hq1_step f1
      have hcov2 : Covered m2.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2)) := by
        have hnd2 : ¬ q2 ∣ m1 := by
          dsimp [m1]; rw [not_dvd_mul_iff hq2p]
          exact ⟨hnd_ms hq2p (by omega), not_dvd_prime_pow_of_ne hq2p hq1p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm1_pos hq2p.pos (by dsimp [C0]; omega) hnd2 hcov1 hq2_step f2
      have hcov3 : Covered m3.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3)) := by
        have hnd3 : ¬ q3 ∣ m2 := by
          dsimp [m2, m1]; rw [not_dvd_mul_iff hq3p, not_dvd_mul_iff hq3p]
          exact ⟨⟨hnd_ms hq3p (by omega), not_dvd_prime_pow_of_ne hq3p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq3p hq2p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm2_pos hq3p.pos (by dsimp [C0]; omega) hnd3 hcov2 hq3_step f3
      have hcov4 : Covered m4.properDivisors C0 (T0 * (K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := by
        have hnd4 : ¬ q4 ∣ m3 := by
          dsimp [m3, m2, m1]
          rw [not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p]
          exact ⟨⟨⟨hnd_ms hq4p (by omega), not_dvd_prime_pow_of_ne hq4p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq2p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq4p hq3p (by omega)⟩
        simpa only [mul_assoc] using cover_mul_fresh_pow hm3_pos hq4p.pos (by dsimp [C0]; omega) hnd4 hcov3 hq4_step f4
      let K_all : ℕ := K_slot * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5
      have hcov5 : Covered n.properDivisors C0 (T0 * K_all) := by
        have hnd5 : ¬ q5 ∣ m4 := by
          dsimp [m4, m3, m2, m1]
          rw [not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p]
          exact ⟨⟨⟨⟨hnd_ms hq5p (by omega), not_dvd_prime_pow_of_ne hq5p hq1p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq5p hq2p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq5p hq3p (by omega)⟩,
            not_dvd_prime_pow_of_ne hq5p hq4p (by omega)⟩
        rw [hm5_eq]
        simpa only [K_all, mul_assoc] using cover_mul_fresh_pow hm4_pos hq5p.pos (by dsimp [C0]; omega) hnd5 hcov4 hq5_step f5
      have hn_B0K : n = B0 * K_all := by
        rw [hm5_eq]; dsimp [m5, m4, m3, m2, m1, m_s2, m_s0, K_all, K_slot]; ring
      have hE_upper : sigma 1 n - 2 * n ≤ T0 * K_all := by
        have hb_s0 : sigma 1 (3 ^ e0) * 2 ≤ 3 ^ e0 * 3 := sigma_bound 3 e0 3 (by decide) (by omega) (by omega)
        have hb_s1 : sigma 1 (7 ^ 1) * 7 ≤ 7 ^ 1 * 8 := by rw [sigma_7_1]; norm_num
        have hb_s2 : sigma 1 (11 ^ e2) * 10 ≤ 11 ^ e2 * 11 := sigma_bound 11 e2 11 (by decide) (by omega) (by omega)
        have hbq1 : sigma 1 (q1 ^ f1) * 52 ≤ q1 ^ f1 * 53 := sigma_bound q1 f1 53 hq1p (by omega) hq1_min
        have hbq2 : sigma 1 (q2 ^ f2) * 58 ≤ q2 ^ f2 * 59 := sigma_bound q2 f2 59 hq2p (by omega) hq2_min
        have hbq3 : sigma 1 (q3 ^ f3) * 60 ≤ q3 ^ f3 * 61 := sigma_bound q3 f3 61 hq3p (by omega) hq3_min
        have hbq4 : sigma 1 (q4 ^ f4) * 66 ≤ q4 ^ f4 * 67 := sigma_bound q4 f4 67 hq4p (by omega) hq4_min
        have hbq5 : sigma 1 (q5 ^ f5) * 70 ≤ q5 ^ f5 * 71 := sigma_bound q5 f5 71 hq5p (by omega) hq5_min
        have hball := bound_mul (bound_mul (bound_mul hb_s0 hb_s1) hb_s2)
          (bound_mul (bound_mul (bound_mul hbq1 hbq2) hbq3) (bound_mul hbq4 hbq5))
        have hsig_re : (sigma 1 (3 ^ e0) * sigma 1 (7 ^ 1) * sigma 1 (11 ^ e2)) *
            (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * (sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5))) = sigma 1 n := by
          rw [hsig_eq]; ring
        have hn_re : (3 ^ e0 * 7 ^ 1 * 11 ^ e2) * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) = n := by
          rw [hn_eq]; ring
        rw [hsig_re, hn_re] at hball
        have hcoeff : B0 * 239549238456 ≤ (2 * B0 + T0) * 117044928000 := by dsimp [B0, T0]; norm_num
        have hsig_le : sigma 1 n * 117044928000 ≤ (2 * B0 + T0) * K_all * 117044928000 := by
          calc sigma 1 n * 117044928000
              = sigma 1 n * ((2 * 7 * 10) * (52 * 58 * 60 * (66 * 70))) := by norm_num
            _ ≤ n * ((3 * 8 * 11) * (53 * 59 * 61 * (67 * 71))) := hball
            _ = B0 * 239549238456 * K_all := by rw [hn_B0K]; ring
            _ ≤ (2 * B0 + T0) * 117044928000 * K_all := Nat.mul_le_mul_right K_all hcoeff
            _ = (2 * B0 + T0) * K_all * 117044928000 := by ring
        have hsig_le' : sigma 1 n ≤ (2 * B0 + T0) * K_all := Nat.le_of_mul_le_mul_right hsig_le (by omega)
        have hsig_le'' : sigma 1 n ≤ T0 * K_all + 2 * n := by
          rw [show (2 * B0 + T0) * K_all = T0 * K_all + 2 * n by rw [hn_B0K]; ring] at hsig_le'
          exact hsig_le'
        exact Nat.sub_le_of_le_add hsig_le''
      have habund : 2 * n < sigma 1 n := habund_pre
      by_cases hE_big : C0 ≤ sigma 1 n - 2 * n
      · exact hweird.2 (pp_of_sum hweird.1 (hcov5 (sigma 1 n - 2 * n) hE_big hE_upper))
      ·
        have h4_sig : 4 ∣ sigma 1 n := by
          rw [hsig_eq, sigma_7_1]
          exact ⟨2 * sigma 1 (3 ^ e0) * sigma 1 (11 ^ e2) *
            (sigma 1 (q1 ^ f1) * sigma 1 (q2 ^ f2) * sigma 1 (q3 ^ f3) * sigma 1 (q4 ^ f4) * sigma 1 (q5 ^ f5)), by ring⟩
        have hn_odd : Odd n := by
          rw [hn_eq]
          exact (((odd_pow_of_odd (by decide : Odd 3)).mul (odd_pow_of_odd (by decide : Odd 7))).mul
            (odd_pow_of_odd (by decide : Odd 11))).mul
            (((((odd_pow_of_odd hq1o).mul (odd_pow_of_odd hq2o)).mul (odd_pow_of_odd hq3o)).mul
              (odd_pow_of_odd hq4o)).mul (odd_pow_of_odd hq5o))
        have hE_small : sigma 1 n - 2 * n = 10 ∨ sigma 1 n - 2 * n = 14 ∨ sigma 1 n - 2 * n = 18 ∨
            sigma 1 n - 2 * n = 22 ∨ (sigma 1 n - 2 * n = 2 ∨ sigma 1 n - 2 * n = 6 ∨ sigma 1 n - 2 * n = 26) := by
          rcases h4_sig with ⟨a, ha⟩
          rcases hn_odd with ⟨k, hk⟩
          dsimp [C0] at hE_big
          omega
        have hK_all_pos : 0 < K_all := by dsimp [K_all]; positivity
        have hn_gt40 : 40 < n := by
          rw [hn_B0K]; dsimp [B0]
          have : 2079 * 1 ≤ 2079 * K_all := Nat.mul_le_mul_left _ hK_all_pos
          omega
        have hdvd_pair : ∀ a b : ℕ, a ∣ B0 → b ∣ B0 → a < 40 → b < 40 → a ≠ b →
            sigma 1 n - 2 * n = a + b → False := by
          intro a b ha hb ha40 hb40 hab hEeq
          apply hweird.2
          apply pp_of_sum hweird.1
          refine ⟨{a, b}, ?_, by rw [Finset.sum_pair hab, hEeq]⟩
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with rfl | rfl
          · exact Nat.mem_properDivisors.mpr ⟨dvd_trans ha (by rw [hn_B0K]; exact dvd_mul_right B0 K_all), by omega⟩
          · exact Nat.mem_properDivisors.mpr ⟨dvd_trans hb (by rw [hn_B0K]; exact dvd_mul_right B0 K_all), by omega⟩
        rcases hE_small with hE_10 | hE_14 | hE_18 | hE_22 | hE_bad
        · exact hdvd_pair 1 9 (by decide) (by decide) (by omega) (by omega) (by omega) hE_10
        · exact hdvd_pair 3 11 (by decide) (by decide) (by omega) (by omega) (by omega) hE_14
        · exact hdvd_pair 7 11 (by decide) (by decide) (by omega) (by omega) (by omega) hE_18
        · exact hdvd_pair 1 21 (by decide) (by decide) (by omega) (by omega) (by omega) hE_22
        · -- Navigate cert_ok down to checkLast
          clear hcov_slot hcov1 hcov2 hcov3 hcov4 hcov5 hq1_step hq2_step hq3_step hq4_step hq5_step
            hE_upper hE_big h4_sig hn_odd hweird hdvd_pair hn_gt40 hK_all_pos
          set S_slot := sigma 1 (3 ^ e0) * sigma 1 (7 ^ 1) * sigma 1 (11 ^ e2)
          have hS_slot_ps : S_slot = 8 * powerSum 3 e0 * powerSum 11 e2 := by
            dsimp only [S_slot]
            rw [sigma_7_1, powerSum_eq_sigma (by decide : Nat.Prime 3) e0,
              powerSum_eq_sigma (by decide : Nat.Prime 11) e2]; ring
          have hms_le_b : m_s2 ≤ 1672263607541 := by
            have htail_ge : 597991845 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
              calc 597991845 = 53 * 55 * 57 * 59 * 61 := by norm_num
                _ ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 :=
                  Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (le_trans hq1_lo hq1_le_pow)
                    (le_trans (by omega) hq2_le_pow)) (le_trans (by omega) hq3_le_pow))
                    (le_trans (by omega) hq4_le_pow)) (le_trans (by omega) hq5_le_pow)
            have h1 : m_s2 * 597991845 ≤ limit := by
              calc m_s2 * 597991845 ≤ m_s2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
                    Nat.mul_le_mul_left _ htail_ge
                _ = n := by rw [hm5_eq]; dsimp [m5, m4, m3, m2, m1]; ring
                _ ≤ limit := hn_le_lim
            dsimp [limit] at h1; omega
          have hsp0 : checkFromSlot1 (7 * 3 ^ e0) (8 * powerSum 3 e0) = true := by
            by_cases h3 : e0 = 3
            · subst h3; exact cert_ok_e3
            · by_cases h4 : e0 = 4
              · subst h4; exact cert_ok_e4
              · by_cases h5 : e0 = 5
                · subst h5; exact cert_ok_e5
                · by_cases h6 : e0 = 6
                  · subst h6; exact cert_ok_e6
                  · by_cases h7 : e0 = 7
                    · subst h7; exact cert_ok_e7
                    · exact scanPowers_sound (by omega : 0 < 3) (show 8 ≤ e0 by omega) (e := e0)
                        (by
                          have h1 : (7 * 3 ^ e0) * 11 ≤ m_s2 := by
                            rw [hms_last_eq]
                            have htail : 11 ≤ 11 ^ e2 := Nat.le_self_pow (by omega) 11
                            have hm := Nat.mul_le_mul_left (7 * 3 ^ e0) htail
                            have hleft : 7 * 3 ^ e0 * 11 ^ e2 = 3 ^ e0 * 7 ^ 1 * 11 ^ e2 := by ring
                            linarith
                          exact (Nat.le_div_iff_mul_le (by norm_num)).mpr (h1.trans hms_le_b))
                        cert_ok_e8
          have hsp1 := scanPowers_sound (by omega : 0 < 11) he2 (e := e2)
            (by
              have h1 : 7 * 3 ^ e0 * 11 ^ e2 = m_s2 := by rw [hms_last_eq]; ring
              rw [h1]; exact hms_le_b)
            hsp0
          have hchk_slot : checkSlot m_s2 S_slot = true := by
            have hm_eq_s : 7 * 3 ^ e0 * 11 ^ e2 = m_s2 := by rw [hms_last_eq]; ring
            have hS_eq_s : 8 * powerSum 3 e0 * powerSum 11 e2 = S_slot := by rw [hS_slot_ps]
            rwa [hm_eq_s, hS_eq_s] at hsp1
          set S1 := S_slot * sigma 1 (q1 ^ f1)
          set S2 := S1 * sigma 1 (q2 ^ f2)
          set S3 := S2 * sigma 1 (q3 ^ f3)
          set S4 := S3 * sigma 1 (q4 ^ f4)
          have hS4_dvd : S4 ∣ sigma 1 n := by
            rw [hsig_eq]; dsimp [S4, S3, S2, S1, S_slot]; exact ⟨sigma 1 (q5 ^ f5), by ring⟩
          have hsig_ms : sigma 1 m_s2 = S_slot := by
            let xs' : List (ℕ × ℕ) := [(3, e0), (7, 1), (11, e2)]
            let ys' : List (ℕ × ℕ) := [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)]
            have hxs_p : ∀ x ∈ xs', x.1.Prime := fun x hx => hprimes x (List.mem_append_left ys' hx)
            have hxs_pw : xs'.Pairwise (fun x y => x.1 < y.1) := (List.pairwise_append.mp hpw).1
            have h1 := sigma_list xs' hxs_p hxs_pw
            simp only [xs', List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
            have hp_eq : 3 ^ e0 * (7 ^ 1 * 11 ^ e2) = m_s2 := by rw [hms_last_eq]; ring
            rw [hp_eq] at h1; rw [h1]; dsimp [S_slot]; ring
          have hsig_m1 : sigma 1 m1 = S1 := by
            have hcop : m_s2.Coprime (q1 ^ f1) :=
              ((hq1p.coprime_iff_not_dvd.mpr (hnd_ms hq1p hq1_lo)).symm).pow_right f1
            dsimp [m1, S1]; rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_ms]
          have hnd2 : ¬ q2 ∣ m1 := by
            dsimp [m1]; rw [not_dvd_mul_iff hq2p]
            exact ⟨hnd_ms hq2p (by omega), not_dvd_prime_pow_of_ne hq2p hq1p (by omega)⟩
          have hsig_m2 : sigma 1 m2 = S2 := by
            have hcop : m1.Coprime (q2 ^ f2) := ((hq2p.coprime_iff_not_dvd.mpr hnd2).symm).pow_right f2
            dsimp [m2, S2]; rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_m1]
          have hnd3 : ¬ q3 ∣ m2 := by
            dsimp [m2, m1]; rw [not_dvd_mul_iff hq3p, not_dvd_mul_iff hq3p]
            exact ⟨⟨hnd_ms hq3p (by omega), not_dvd_prime_pow_of_ne hq3p hq1p (by omega)⟩,
              not_dvd_prime_pow_of_ne hq3p hq2p (by omega)⟩
          have hsig_m3 : sigma 1 m3 = S3 := by
            have hcop : m2.Coprime (q3 ^ f3) := ((hq3p.coprime_iff_not_dvd.mpr hnd3).symm).pow_right f3
            dsimp [m3, S3]; rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_m2]
          have hnd4 : ¬ q4 ∣ m3 := by
            dsimp [m3, m2, m1]
            rw [not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p]
            exact ⟨⟨⟨hnd_ms hq4p (by omega), not_dvd_prime_pow_of_ne hq4p hq1p (by omega)⟩,
              not_dvd_prime_pow_of_ne hq4p hq2p (by omega)⟩,
              not_dvd_prime_pow_of_ne hq4p hq3p (by omega)⟩
          have hsig_m4 : sigma 1 m4 = S4 := by
            have hcop : m3.Coprime (q4 ^ f4) := ((hq4p.coprime_iff_not_dvd.mpr hnd4).symm).pow_right f4
            dsimp [m4, S4]; rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_m3]
          have hdef0 : S_slot < 2 * m_s2 := by
            have hdvd : m_s2 ∣ n := by rw [hm5_eq]; dsimp [m5, m4, m3, m2, m1]; exact ⟨q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩
            have hlt' : m_s2 < n := by
              have : n = m_s2 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by rw [hm5_eq]; dsimp [m5, m4, m3, m2, m1]; ring
              rw [this]
              exact lt_mul_of_one_lt_right hm_s2_pos
                (one_lt_mul_pos (one_lt_mul_pos (one_lt_mul_pos (one_lt_mul_pos (lt_of_lt_of_le hq1p.one_lt hq1_le_pow) (Nat.pow_pos hq2p.pos)) (Nat.pow_pos hq3p.pos)) (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos))
            have := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt'⟩))
            rwa [hsig_ms] at this
          have hdef1 : S1 < 2 * m1 := by
            have hdvd : m1 ∣ n := by rw [hm5_eq]; dsimp [m5, m4, m3, m2]; exact ⟨q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩
            have hlt' : m1 < n := by
              have : n = m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by rw [hm5_eq]; dsimp [m5, m4, m3, m2]; ring
              rw [this]
              exact lt_mul_of_one_lt_right hm1_pos
                (one_lt_mul_pos (one_lt_mul_pos (one_lt_mul_pos (lt_of_lt_of_le hq2p.one_lt hq2_le_pow) (Nat.pow_pos hq3p.pos)) (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos))
            have := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt'⟩))
            rwa [hsig_m1] at this
          have hdef2 : S2 < 2 * m2 := by
            have hdvd : m2 ∣ n := by rw [hm5_eq]; dsimp [m5, m4, m3]; exact ⟨q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩
            have hlt' : m2 < n := by
              have : n = m2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by rw [hm5_eq]; dsimp [m5, m4, m3]; ring
              rw [this]
              exact lt_mul_of_one_lt_right hm2_pos
                (one_lt_mul_pos (one_lt_mul_pos (lt_of_lt_of_le hq3p.one_lt hq3_le_pow) (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos))
            have := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt'⟩))
            rwa [hsig_m2] at this
          have hdef3 : S3 < 2 * m3 := by
            have hdvd : m3 ∣ n := by rw [hm5_eq]; dsimp [m5, m4]; exact ⟨q4 ^ f4 * q5 ^ f5, by ring⟩
            have hlt' : m3 < n := by
              have : n = m3 * (q4 ^ f4 * q5 ^ f5) := by rw [hm5_eq]; dsimp [m5, m4]; ring
              rw [this]
              exact lt_mul_of_one_lt_right hm3_pos
                (one_lt_mul_pos (lt_of_lt_of_le hq4p.one_lt hq4_le_pow) (Nat.pow_pos hq5p.pos))
            have := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt'⟩))
            rwa [hsig_m3] at this
          have hdef4 : S4 < 2 * m4 := by
            have hdvd : m4 ∣ n := by rw [hm5_eq]; dsimp [m5]; exact dvd_mul_right m4 _
            have hlt' : m4 < n := by
              rw [hm5_eq]; dsimp [m5]
              exact lt_mul_of_one_lt_right hm4_pos (lt_of_lt_of_le hq5p.one_lt hq5_le_pow)
            have := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt'⟩))
            rwa [hsig_m4] at this
          have hdef_m0q1 : S_slot * (q1 + 1) < 2 * (m_s2 * q1) := by
            have h1 : m_s2 * q1 ∣ n := by
              rw [hm5_eq]; dsimp [m5, m4, m3, m2, m1]
              rcases dvd_pow_self q1 (by omega : f1 ≠ 0) with ⟨c, hc⟩
              rw [hc]; exact ⟨c * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩
            have h2 : m_s2 * q1 < n := by
              have ha : m_s2 * q1 ≤ m1 := Nat.mul_le_mul_left _ hq1_le_pow
              have : n = m1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by rw [hm5_eq]; dsimp [m5, m4, m3, m2]; ring
              rw [this]
              exact lt_of_le_of_lt ha (lt_mul_of_one_lt_right hm1_pos
                (one_lt_mul_pos (one_lt_mul_pos (one_lt_mul_pos (lt_of_lt_of_le hq2p.one_lt hq2_le_pow) (Nat.pow_pos hq3p.pos)) (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos)))
            have h3 := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨h1, h2⟩))
            have hcop : m_s2.Coprime q1 := (hq1p.coprime_iff_not_dvd.mpr (hnd_ms hq1p hq1_lo)).symm
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_ms,
              show sigma 1 q1 = q1 + 1 by rw [← pow_one q1, powerSum_eq_sigma hq1p]; simp [powerSum]] at h3
            exact h3
          have hdef_m1q2 : S1 * (q2 + 1) < 2 * (m1 * q2) := by
            have h1 : m1 * q2 ∣ n := by
              rw [hm5_eq]; dsimp [m5, m4, m3, m2]
              rcases dvd_pow_self q2 (by omega : f2 ≠ 0) with ⟨c, hc⟩
              rw [hc]; exact ⟨c * q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩
            have h2 : m1 * q2 < n := by
              have ha : m1 * q2 ≤ m2 := Nat.mul_le_mul_left _ hq2_le_pow
              have : n = m2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by rw [hm5_eq]; dsimp [m5, m4, m3]; ring
              rw [this]
              exact lt_of_le_of_lt ha (lt_mul_of_one_lt_right hm2_pos
                (one_lt_mul_pos (one_lt_mul_pos (lt_of_lt_of_le hq3p.one_lt hq3_le_pow) (Nat.pow_pos hq4p.pos)) (Nat.pow_pos hq5p.pos)))
            have h3 := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨h1, h2⟩))
            have hcop : m1.Coprime q2 := (hq2p.coprime_iff_not_dvd.mpr hnd2).symm
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_m1,
              show sigma 1 q2 = q2 + 1 by rw [← pow_one q2, powerSum_eq_sigma hq2p]; simp [powerSum]] at h3
            exact h3
          have hdef_m2q3 : S2 * (q3 + 1) < 2 * (m2 * q3) := by
            have h1 : m2 * q3 ∣ n := by
              rw [hm5_eq]; dsimp [m5, m4, m3]
              rcases dvd_pow_self q3 (by omega : f3 ≠ 0) with ⟨c, hc⟩
              rw [hc]; exact ⟨c * q4 ^ f4 * q5 ^ f5, by ring⟩
            have h2 : m2 * q3 < n := by
              have ha : m2 * q3 ≤ m3 := Nat.mul_le_mul_left _ hq3_le_pow
              have : n = m3 * (q4 ^ f4 * q5 ^ f5) := by rw [hm5_eq]; dsimp [m5, m4]; ring
              rw [this]
              exact lt_of_le_of_lt ha (lt_mul_of_one_lt_right hm3_pos
                (one_lt_mul_pos (lt_of_lt_of_le hq4p.one_lt hq4_le_pow) (Nat.pow_pos hq5p.pos)))
            have h3 := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨h1, h2⟩))
            have hcop : m2.Coprime q3 := (hq3p.coprime_iff_not_dvd.mpr hnd3).symm
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_m2,
              show sigma 1 q3 = q3 + 1 by rw [← pow_one q3, powerSum_eq_sigma hq3p]; simp [powerSum]] at h3
            exact h3
          have hdef_m3q4 : S3 * (q4 + 1) < 2 * (m3 * q4) := by
            have h1 : m3 * q4 ∣ n := by
              rw [hm5_eq]; dsimp [m5, m4]
              rcases dvd_pow_self q4 (by omega : f4 ≠ 0) with ⟨c, hc⟩
              rw [hc]; exact ⟨c * q5 ^ f5, by ring⟩
            have h2 : m3 * q4 < n := by
              have ha : m3 * q4 ≤ m4 := Nat.mul_le_mul_left _ hq4_le_pow
              rw [hm5_eq]; dsimp [m5]
              exact lt_of_le_of_lt ha (lt_mul_of_one_lt_right hm4_pos (lt_of_lt_of_le hq5p.one_lt hq5_le_pow))
            have h3 := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨h1, h2⟩))
            have hcop : m3.Coprime q4 := (hq4p.coprime_iff_not_dvd.mpr hnd4).symm
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_m3,
              show sigma 1 q4 = q4 + 1 by rw [← pow_one q4, powerSum_eq_sigma hq4p]; simp [powerSum]] at h3
            exact h3
          have hprim5 : 2 ≤ f5 → S4 * (q5 + 1) < 2 * (m4 * q5) := by
            intro hf5_2
            have hm4q5 : m4 * q5 ^ f5 = n := hm5_eq.symm
            have hdvd : m4 * q5 ∣ n := by
              rw [← hm4q5]
              rcases dvd_pow_self q5 (by omega : f5 ≠ 0) with ⟨c, hc⟩
              rw [hc]; exact ⟨c, by ring⟩
            have hlt' : m4 * q5 < n := by
              rw [← hm4q5]
              have hq5_lt : q5 < q5 ^ f5 := by
                calc q5 = q5 ^ 1 := (pow_one q5).symm
                  _ < q5 ^ f5 := Nat.pow_lt_pow_right hq5p.one_lt (by omega)
              exact Nat.mul_lt_mul_of_pos_left hq5_lt hm4_pos
            have h3 := deficient_sigma_lt (hprim _ (Nat.mem_properDivisors.mpr ⟨hdvd, hlt'⟩))
            have hnd5 : ¬ q5 ∣ m4 := by
              dsimp [m4, m3, m2, m1]
              rw [not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p]
              exact ⟨⟨⟨⟨hnd_ms hq5p (by omega), not_dvd_prime_pow_of_ne hq5p hq1p (by omega)⟩,
                not_dvd_prime_pow_of_ne hq5p hq2p (by omega)⟩,
                not_dvd_prime_pow_of_ne hq5p hq3p (by omega)⟩,
                not_dvd_prime_pow_of_ne hq5p hq4p (by omega)⟩
            have hcop : m4.Coprime q5 := (hq5p.coprime_iff_not_dvd.mpr hnd5).symm
            rw [isMultiplicative_sigma.map_mul_of_coprime hcop, hsig_m4,
              show sigma 1 q5 = q5 + 1 by rw [← pow_one q5, powerSum_eq_sigma hq5p]; simp [powerSum]] at h3
            exact h3
          have hgs_contra : GoodSig q1 q2 q3 q4 S4 → False := by
            intro hgs
            rcases hgs with h | h | h | h | h | h | h
            · have hd_n : 9 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨231 * K_all, by ring⟩
              exact not_dvd_missing hE_bad (dvd_excess hd_n (dvd_trans h hS4_dvd) habund.le) (Or.inr (Or.inl rfl))
            · have hd_n : 7 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨297 * K_all, by ring⟩
              exact not_dvd_missing hE_bad (dvd_excess hd_n (dvd_trans h hS4_dvd) habund.le) (Or.inl rfl)
            · have hd_n : 11 ∣ n := by rw [hn_B0K]; dsimp [B0]; exact ⟨189 * K_all, by ring⟩
              exact not_dvd_missing hE_bad (dvd_excess hd_n (dvd_trans h hS4_dvd) habund.le) (Or.inr (Or.inr (Or.inl rfl)))
            · have hd_n : q1 ∣ n := by
                rw [hn_eq]; rcases dvd_pow_self q1 (by omega : f1 ≠ 0) with ⟨c, hc⟩
                rw [hc]; exact ⟨(3 ^ e0 * 7 ^ 1 * 11 ^ e2) * (c * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5)), by ring⟩
              exact not_dvd_missing hE_bad (dvd_excess hd_n (dvd_trans h hS4_dvd) habund.le) (Or.inr (Or.inr (Or.inr (le_trans (by decide : 27 ≤ _) hq1_min))))
            · have hd_n : q2 ∣ n := by
                rw [hn_eq]; rcases dvd_pow_self q2 (by omega : f2 ≠ 0) with ⟨c, hc⟩
                rw [hc]; exact ⟨(3 ^ e0 * 7 ^ 1 * 11 ^ e2) * (c * (q1 ^ f1 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5)), by ring⟩
              exact not_dvd_missing hE_bad (dvd_excess hd_n (dvd_trans h hS4_dvd) habund.le) (Or.inr (Or.inr (Or.inr (le_trans (by decide : 27 ≤ _) hq2_min))))
            · have hd_n : q3 ∣ n := by
                rw [hn_eq]; rcases dvd_pow_self q3 (by omega : f3 ≠ 0) with ⟨c, hc⟩
                rw [hc]; exact ⟨(3 ^ e0 * 7 ^ 1 * 11 ^ e2) * (c * (q1 ^ f1 * q2 ^ f2 * q4 ^ f4 * q5 ^ f5)), by ring⟩
              exact not_dvd_missing hE_bad (dvd_excess hd_n (dvd_trans h hS4_dvd) habund.le) (Or.inr (Or.inr (Or.inr (le_trans (by decide : 27 ≤ _) hq3_min))))
            · have hd_n : q4 ∣ n := by
                rw [hn_eq]; rcases dvd_pow_self q4 (by omega : f4 ≠ 0) with ⟨c, hc⟩
                rw [hc]; exact ⟨(3 ^ e0 * 7 ^ 1 * 11 ^ e2) * (c * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q5 ^ f5)), by ring⟩
              exact not_dvd_missing hE_bad (dvd_excess hd_n (dvd_trans h hS4_dvd) habund.le) (Or.inr (Or.inr (Or.inr (le_trans (by decide : 27 ≤ _) hq4_min))))
          exact navigate_cert_contra hchk_slot hm_s2_pos hq1p hq2p hq3p hq4p hq5p
            hq1o hq2o hq3o hq4o hq5o hq1_lo hq2_lo hq3_lo hq4_lo hq5_lo hf1 hf2 hf3 hf4 hf5
            (by rw [hm5_eq]; dsimp [m5, m4, m3, m2, m1]; ring) hsig_eq
            hn_le_lim habund hE_bad hdef0 hdef1 hdef2 hdef3 hdef4 hdef_m0q1 hdef_m1q2 hdef_m2q3 hdef_m3q4 hprim5 hgs_contra
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470S15T4

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 :=
  OMA.Erdos470S15T4.solve
