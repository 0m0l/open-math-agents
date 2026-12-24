import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H4_R1
import Mathlib

namespace OMA.E470T9

open Finset ArithmeticFunction

private def NB : ℕ := 10 ^ 21

/- ### Part 1: Divisor subset-sum covering -/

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

private def checkRes (ds : List ℕ) (m p A : ℕ) : Bool :=
  let bits := subsetMask ds
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m) && (d % p != 0)) &&
  (List.range p).all (fun r =>
    (List.range (A + 1)).any (fun d => (d % p == r) && bits.testBit d))

private lemma checkRes_sound {ds : List ℕ} {m p A : ℕ}
    (hchk : checkRes ds m p A = true) : Residues m p A := by
  unfold checkRes at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hchk
  obtain ⟨⟨hinc, hdvd⟩, hres⟩ := hchk
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  intro r hr
  obtain ⟨d, hdA, hrem, htb⟩ := hres r hr
  obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit hnd htb
  refine ⟨d, by omega, hrem, t, ?_, ?_, hsum⟩
  · intro a ha
    have h1 := hdvd a (List.mem_toFinset.mp (ht ha))
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1.1, h1.1.2⟩
  · intro a ha hpa
    have h1 := hdvd a (List.mem_toFinset.mp (ht ha))
    exact h1.2 (Nat.mod_eq_zero_of_dvd hpa)

private lemma residues_mono {m n p A : ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : Residues m p A) : Residues n p A := by
  intro r hr
  obtain ⟨d, hd, he, t, ht, hp, hsum⟩ := h r hr
  exact ⟨d, hd, he, t, ht.trans (properDivisors_mono hmn hn), hp, hsum⟩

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
  have hpC : p * (C + 1) = p * C + p := by ring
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

/- ### Part 2: Power sums and sigma inequalities -/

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

private lemma powerSum_succ_eq (p e : ℕ) :
    powerSum p (e + 1) = powerSum p e + p ^ (e + 1) := by
  rw [powerSum_eq_sum, powerSum_eq_sum, Finset.sum_range_succ]

private lemma powerSum_ge_pow (p e : ℕ) : p ^ e ≤ powerSum p e := by
  cases e with
  | zero => simp [powerSum]
  | succ e => rw [powerSum_succ_eq]; exact Nat.le_add_left _ _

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

private lemma powerSum_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) < p * p ^ e := by
  have h := powerSum_mul_sub p e hp
  rw [pow_succ'] at h
  omega

private lemma powerSum_bound (p e a : ℕ) (hp : 1 ≤ p) (ha : 1 ≤ a) (hap : a ≤ p) :
    powerSum p e * (a - 1) ≤ p ^ e * a := by
  have hx := powerSum_mul_sub p e hp
  have hh := powerSum_ge_pow p e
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

private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

private lemma one_lt_mul_of_gt {a b : ℕ} (ha : 1 < a) (hb : 0 < b) : 1 < a * b :=
  lt_of_lt_of_le ha (Nat.le_mul_of_pos_right a hb)

/- ### Part 3: Generic near-perfect verifier -/

private def tailNum : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, k + 1 => q * tailNum (q + 2) k

private def tailDen : ℕ → ℕ → ℕ
  | _, 0 => 1
  | q, k + 1 => (q - 1) * tailDen (q + 2) k

private lemma tailDen_pos : ∀ (q k : ℕ), 2 ≤ q → 0 < tailDen q k
  | _, 0, _ => by simp [tailDen]
  | q, k + 1, hq => Nat.mul_pos (by omega) (tailDen_pos (q + 2) k (by omega))

private def slotMinProd : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, _) :: rest => p ^ e * slotMinProd rest

private def slotMaxNum : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, exact) :: rest => (if exact then powerSum p e else p) * slotMaxNum rest

private def slotMaxDen : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, exact) :: rest => (if exact then p ^ e else p - 1) * slotMaxDen rest

private lemma slotMaxDen_pos : ∀ (slots : List (ℕ × ℕ × Bool)),
    (∀ s ∈ slots, 2 ≤ s.1) → 0 < slotMaxDen slots
  | [], _ => by simp [slotMaxDen]
  | (p, e, exact) :: rest, h => by
    have hp : 2 ≤ p := h (p, e, exact) (by simp)
    have hr := slotMaxDen_pos rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
    simp only [slotMaxDen]
    cases exact
    · simp only [Bool.false_eq_true, ite_false]
      exact Nat.mul_pos (by omega) hr
    · simp only [ite_true]
      exact Nat.mul_pos (pow_pos (by omega) e) hr

private def Sol (D : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Prop
  | m, s, _, [] => s = 2 * m + D ∧ m < NB
  | m, s, lo, (q, e) :: ys => lo ≤ q ∧ q.Prime ∧ 1 ≤ e ∧
      (ys ≠ [] → s * powerSum q e < 2 * (m * q ^ e)) ∧
      Sol D (m * q ^ e) (s * powerSum q e) (q + 2) ys

private lemma sol_total (D : ℕ) : ∀ (ys : List (ℕ × ℕ)) (m s lo : ℕ), Sol D m s lo ys →
    ∃ W T, s * W = 2 * (m * T) + D ∧ m * T < NB ∧
      (∀ b, 2 ≤ b → b ≤ lo → tailNum b ys.length ≤ T ∧
        W * tailDen b ys.length ≤ T * tailNum b ys.length) ∧ 0 < T
  | [], m, s, _, h => by
    refine ⟨1, 1, by simpa using h.1, by simpa using h.2, ?_, by norm_num⟩
    intro b _ _; simp [tailNum, tailDen]
  | (q, e) :: ys, m, s, lo, h => by
    obtain ⟨hlo, hq, he, _, hrest⟩ := h
    obtain ⟨W, T, hW, hsz, hbd, hT⟩ := sol_total D ys _ _ _ hrest
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hqe : q ≤ q ^ e := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ e := Nat.pow_le_pow_right hq1 he
    refine ⟨powerSum q e * W, q ^ e * T, ?_, ?_, ?_, Nat.mul_pos (pow_pos hq.pos e) hT⟩
    · calc s * (powerSum q e * W) = s * powerSum q e * W := by ring
        _ = 2 * (m * q ^ e * T) + D := hW
        _ = 2 * (m * (q ^ e * T)) + D := by ring
    · calc m * (q ^ e * T) = m * q ^ e * T := by ring
        _ < NB := hsz
    · intro b hb hblo
      obtain ⟨hnum, hrat⟩ := hbd (b + 2) (by omega) (by omega)
      simp only [List.length_cons, tailNum, tailDen]
      constructor
      · exact Nat.mul_le_mul (le_trans hblo (le_trans hlo hqe)) hnum
      · have hA : powerSum q e * (b - 1) ≤ q ^ e * b :=
          powerSum_bound q e b hq1 (by omega) (by omega)
        exact bound_mul hA hrat

private lemma sol_cond {D m s lo q : ℕ} {ys : List (ℕ × ℕ)} (hD : 0 < D) (hq : 2 ≤ q) (hql : q ≤ lo)
    (h : Sol D m s lo ys) :
    2 * m * tailDen q ys.length < s * tailNum q ys.length ∧ m * tailNum q ys.length < NB := by
  obtain ⟨W, T, hW, hsz, hbd, hT⟩ := sol_total D ys m s lo h
  obtain ⟨hnum, hrat⟩ := hbd q hq hql
  constructor
  · have hpos : 0 < tailDen q ys.length := tailDen_pos q ys.length hq
    have h1 : 2 * (m * T) * tailDen q ys.length < s * W * tailDen q ys.length :=
      Nat.mul_lt_mul_of_pos_right (by omega) hpos
    have h2 : s * W * tailDen q ys.length ≤ s * (T * tailNum q ys.length) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left s hrat
    have h3 : T * (2 * m * tailDen q ys.length) < T * (s * tailNum q ys.length) := by
      calc T * (2 * m * tailDen q ys.length)
          = 2 * (m * T) * tailDen q ys.length := by ring
        _ < s * (T * tailNum q ys.length) := lt_of_lt_of_le h1 h2
        _ = T * (s * tailNum q ys.length) := by ring
    exact Nat.lt_of_mul_lt_mul_left h3
  · exact lt_of_le_of_lt (Nat.mul_le_mul_left m hnum) hsz

private def Ds9 : List ℕ := [2, 6, 26]

private lemma Ds9_pos (D : ℕ) (hD : D ∈ Ds9) : 0 < D := by
  simp only [Ds9, List.mem_cons, List.mem_nil_iff, or_false] at hD
  rcases hD with rfl | rfl | rfl <;> decide

private def okB (Ds : List ℕ) (m s : ℕ) : Bool :=
  Nat.blt s (2 * m) &&
  let g := Nat.gcd s m
  Ds.any (fun D => Nat.beq (D % g) 0)

private lemma okB_of {Ds : List ℕ} {D m s W T : ℕ} (hD : D ∈ Ds)
    (hdef : s < 2 * m) (hW : s * W = 2 * (m * T) + D) : okB Ds m s = true := by
  simp only [okB, Bool.and_eq_true, Nat.blt_eq, List.any_eq_true, Nat.beq_eq]
  refine ⟨hdef, D, hD, ?_⟩
  set g := Nat.gcd s m
  have hgs : g ∣ s * W := dvd_mul_of_dvd_left (Nat.gcd_dvd_left s m) W
  rw [hW] at hgs
  have hgm : g ∣ 2 * (m * T) := dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (Nat.gcd_dvd_right s m) T) 2
  have hgD : g ∣ D := (Nat.dvd_add_right hgm).mp hgs
  exact Nat.mod_eq_zero_of_dvd hgD

private def wheel53 (q : ℕ) : Bool :=
  !(Nat.beq (q % 3) 0) && !(Nat.beq (q % 5) 0) && !(Nat.beq (q % 7) 0) &&
    !(Nat.beq (q % 11) 0) && !(Nat.beq (q % 13) 0) && !(Nat.beq (q % 17) 0) &&
    !(Nat.beq (q % 19) 0) && !(Nat.beq (q % 23) 0) && !(Nat.beq (q % 29) 0) &&
    !(Nat.beq (q % 31) 0) && !(Nat.beq (q % 37) 0) && !(Nat.beq (q % 41) 0) &&
    !(Nat.beq (q % 43) 0) && !(Nat.beq (q % 47) 0)

private lemma beqF {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases h' : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true h') h

private lemma wheel53_of {q : ℕ} (hq : q.Prime) (h53 : 53 ≤ q) : wheel53 q = true := by
  have hne : ∀ p, p.Prime → p ≤ 47 → q % p ≠ 0 := by
    intro p hp hp47 h0
    have := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have h3 := hne 3 (by decide) (by omega)
  have h5 := hne 5 (by decide) (by omega)
  have h7 := hne 7 (by decide) (by omega)
  have h11 := hne 11 (by decide) (by omega)
  have h13 := hne 13 (by decide) (by omega)
  have h17 := hne 17 (by decide) (by omega)
  have h19 := hne 19 (by decide) (by omega)
  have h23 := hne 23 (by decide) (by omega)
  have h29 := hne 29 (by decide) (by omega)
  have h31 := hne 31 (by decide) (by omega)
  have h37 := hne 37 (by decide) (by omega)
  have h41 := hne 41 (by decide) (by omega)
  have h43 := hne 43 (by decide) (by omega)
  have h47 := hne 47 (by decide) (by omega)
  simp only [wheel53, beqF h3, beqF h5, beqF h7, beqF h11, beqF h13, beqF h17,
    beqF h19, beqF h23, beqF h29, beqF h31, beqF h37, beqF h41, beqF h43, beqF h47]
  rfl

private def lastE (m s D q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe) NB then
      !(Nat.beq (s * se) (2 * m * pe + D)) && lastE m s D q f (pe * q) (se + pe * q)
    else true

private def lastQ (m s D qhi : ℕ) : ℕ → ℕ → Bool
  | 0, q => Nat.blt qhi q
  | f + 1, q => if Nat.ble q qhi then lastE m s D q 80 q (1 + q) && lastQ m s D qhi f (q + 1) else true

private def lastD (m s lo g D : ℕ) : Bool :=
  if !(Nat.beq (D % g) 0) then true
  else
    let d := 2 * m - s
    let q0 := (s - D + d - 1) / d
    let qlo := if Nat.ble lo q0 then q0 else lo
    let qhi := (s - 1) / d + 1
    lastQ m s D qhi (qhi + 2 - qlo) qlo

private def leafB (Ds : List ℕ) (m s lo : ℕ) : Bool :=
  let g := Nat.gcd s m
  Ds.all (fun D => lastD m s lo g D)

private def condB (k m s q : ℕ) : Bool :=
  let tn := tailNum q k
  let td := tailDen q k
  Nat.blt (m * tn) NB && Nat.blt (2 * m * td) (s * tn)

private def eLoop (Ds : List ℕ) (k m s : ℕ) (next : ℕ → ℕ → ℕ → Bool) (q : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    let rn := tailNum (q + 2) (k - 1)
    let rd := tailDen (q + 2) (k - 1)
    if Nat.blt (m * pe * rn) NB then
      let m2 := m * pe
      let s2 := s * se
      (if Nat.blt s2 (2 * m2) && Nat.blt (2 * m2 * rd) (s2 * rn) && okB Ds m2 s2 then next m2 s2 (q + 2) else true) &&
        eLoop Ds k m s next q f (pe * q) (se + pe * q)
    else true

private def qLoop (Ds : List ℕ) (k m s : ℕ) (next : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q =>
    if condB k m s q then
      (if wheel53 q then eLoop Ds k m s next q 80 q (1 + q) else true) &&
        qLoop Ds k m s next f (q + 2)
    else true

private def chkTail (Ds : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | 1, m, s, lo => leafB Ds m s lo
  | k + 2, m, s, lo =>
    let qmin := s / (2 * m - s) + 1
    let qminOdd := if Nat.beq (qmin % 2) 0 then qmin + 1 else qmin
    let lo' := if Nat.ble lo qminOdd then qminOdd else lo
    qLoop Ds (k + 2) m s (fun m' s' lo'' => chkTail Ds (k + 1) m' s' lo'') 1000000 lo'

private lemma sol_q_ge_div {D m s lo q e : ℕ} {ys : List (ℕ × ℕ)}
    (hs : s < 2 * m) (hne : ys ≠ []) (hsol : Sol D m s lo ((q, e) :: ys)) :
    s / (2 * m - s) + 1 ≤ q := by
  obtain ⟨_, hq, he, hdef, _⟩ := hsol
  have hdef' := hdef hne
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  have hps : q ^ e' * (1 + q) ≤ powerSum q (e' + 1) := by
    have hge := powerSum_ge_pow q e'
    rw [powerSum_succ_eq, pow_succ]
    have : q ^ e' * (1 + q) = q ^ e' + q ^ e' * q := by ring
    omega
  have h1 : q ^ e' * (s * (1 + q)) < q ^ e' * (2 * m * q) := by
    calc q ^ e' * (s * (1 + q)) = s * (q ^ e' * (1 + q)) := by ring
      _ ≤ s * powerSum q (e' + 1) := Nat.mul_le_mul_left s hps
      _ < 2 * (m * q ^ (e' + 1)) := hdef'
      _ = q ^ e' * (2 * m * q) := by rw [pow_succ]; ring
  have h2 : s * (1 + q) < 2 * m * q := Nat.lt_of_mul_lt_mul_left h1
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  have h3 : s < d * q := by
    rw [hd] at h2
    have hL : s * (1 + q) = s + s * q := by ring
    have hR : (s + d) * q = s * q + d * q := by ring
    omega
  have h4 : s / d < q := by
    rw [Nat.div_lt_iff_lt_mul hd0]
    have : q * d = d * q := Nat.mul_comm q d
    omega
  omega

private def GoodTail (Ds : List ℕ) (k m s lo : ℕ) : Prop :=
  s < 2 * m → ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k → Sol D m s lo ys → False

private lemma lastE_sound {m s D q e : ℕ} (hq : 1 ≤ q) (hsz : m * q ^ e < NB) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = powerSum q j → j ≤ e → lastE m s D q f pe se = true →
      s * powerSum q e ≠ 2 * m * q ^ e + D
  | 0, _, _, _, _, _, _, h => by simp [lastE] at h
  | f + 1, j, pe, se, hpe, hse, hj, h => by
    simp only [lastE] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · intro heq
        have h1 := h.1
        rw [hpe, hse, heq] at h1
        simp at h1
      · refine lastE_sound hq hsz f (j + 1) (pe * q) (se + pe * q) ?_ ?_ hlt h.2
        · rw [hpe, pow_succ]
        · rw [hse, hpe, powerSum_succ_eq, pow_succ]
    · exfalso
      have h1 : m * q ^ j ≤ m * q ^ e := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq hj)
      rw [hpe] at hb
      simp only [Nat.blt_eq] at hb
      omega

private lemma lastQ_sound {m s D qhi : ℕ} : ∀ (f q0 : ℕ), lastQ m s D qhi f q0 = true →
    ∀ q, q0 ≤ q → q ≤ qhi → lastE m s D q 80 q (1 + q) = true
  | 0, q0, h, q, h1, h2 => by simp only [lastQ, Nat.blt_eq] at h; omega
  | f + 1, q0, h, q, h1, h2 => by
    simp only [lastQ] at h
    split_ifs at h with hb
    · rw [Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · exact h.1
      · exact lastQ_sound f (q0 + 1) h.2 q hlt h2
    · simp only [Nat.ble_eq] at hb; omega

private lemma leaf_window {m s D q e : ℕ} (hD : 0 < D) (hs : s < 2 * m) (hq : 2 ≤ q) (he : 1 ≤ e)
    (heq : s * powerSum q e = 2 * m * q ^ e + D) :
    (s - D + (2 * m - s) - 1) / (2 * m - s) ≤ q ∧ q ≤ (s - 1) / (2 * m - s) + 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, 2 * m = s + d := ⟨2 * m - s, by omega⟩
  have hdd : 2 * m - s = d := by omega
  rw [hdd]
  have hd0 : 0 < d := by omega
  obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  have hY := powerSum_mul_sub_lt (p := r + 1) (by omega) e'
  have hZ := powerSum_ge_pow (r + 1) e'
  set Y := powerSum (r + 1) e'
  set Z := (r + 1) ^ e'
  have hsig : powerSum (r + 1) (e' + 1) = Y + (r + 1) * Z := by
    rw [powerSum_succ_eq, pow_succ]; ring
  have hX : (r + 1) ^ (e' + 1) = (r + 1) * Z := by rw [pow_succ]; ring
  rw [hsig, hX, hd] at heq
  simp only [Nat.add_sub_cancel] at hY
  have hkey : s * Y = d * ((r + 1) * Z) + D := by nlinarith [heq]
  have hZ0 : 0 < Z := pow_pos (by omega) e'
  constructor
  · have h1 : Z * s ≤ Z * (d * (r + 1) + D) := by
      have : s * Z ≤ s * Y := Nat.mul_le_mul_left s hZ
      nlinarith
    have h2 : s ≤ d * (r + 1) + D := Nat.le_of_mul_le_mul_left h1 hZ0
    have h3 : (s - D + d - 1) / d < r + 1 + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd0]
      have : d * (r + 1) + d = (r + 1 + 1) * d := by ring
      omega
    omega
  · have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h0 | h0
      · subst h0; omega
      · exact h0
    have h1 : s * Y * r < s * ((r + 1) * Z) := by
      rw [Nat.mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hY hs0
    have h2 : ((r + 1) * Z) * (d * r) < ((r + 1) * Z) * s := by
      rw [hkey] at h1; nlinarith
    have h3 : d * r < s := Nat.lt_of_mul_lt_mul_left h2
    have h4 : r ≤ (s - 1) / d := by
      rw [Nat.le_div_iff_mul_le hd0]
      have : r * d = d * r := Nat.mul_comm r d
      omega
    omega

private lemma leaf_sound {Ds : List ℕ} {m s lo : ℕ}
    (hDs : ∀ D ∈ Ds, 0 < D) (h : leafB Ds m s lo = true) : GoodTail Ds 1 m s lo := by
  intro hdef D hD ys hlen hsol
  rcases ys with _ | ⟨⟨q, e⟩, _ | ⟨y, ys⟩⟩
  · simp at hlen
  · obtain ⟨hlo, hq, he, _, heq, hsz⟩ := hsol
    have hD' : lastD m s lo (Nat.gcd s m) D = true := List.all_eq_true.mp h D hD
    have hD0 := hDs D hD
    have heq' : s * powerSum q e = 2 * m * q ^ e + D := by rw [heq]; ring
    have hg : D % Nat.gcd s m = 0 := by
      set g := Nat.gcd s m
      have hgs : g ∣ s * powerSum q e := dvd_mul_of_dvd_left (Nat.gcd_dvd_left s m) _
      rw [heq'] at hgs
      have hgm : g ∣ 2 * m * q ^ e :=
        dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.gcd_dvd_right s m) 2) _
      exact Nat.mod_eq_zero_of_dvd ((Nat.dvd_add_right hgm).mp hgs)
    simp only [lastD, hg, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, if_false] at hD'
    obtain ⟨hw1, hw2⟩ := leaf_window hD0 hdef hq.two_le he heq'
    have hq0 : (if Nat.ble lo ((s - D + (2 * m - s) - 1) / (2 * m - s)) = true then
        (s - D + (2 * m - s) - 1) / (2 * m - s) else lo) ≤ q := by
      split_ifs <;> omega
    have hE := lastQ_sound _ _ hD' q hq0 hw2
    exact lastE_sound (by have := hq.two_le; omega) hsz 80 1 q (1 + q) (pow_one q).symm
      (by simp [powerSum]) he hE heq'
  · simp at hlen

private lemma eLoop_sound {Ds : List ℕ} {k' m s q : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hDs : ∀ D ∈ Ds, 0 < D) (hq : q.Prime) (hq53 : 53 ≤ q)
    (hnext : ∀ m' s', next m' s' (q + 2) = true → GoodTail Ds k' m' s' (q + 2)) :
    ∀ (f j pe se : ℕ), pe = q ^ j → se = powerSum q j → eLoop Ds (k' + 1) m s next q f pe se = true →
      ∀ D ∈ Ds, ∀ (e : ℕ) (ys : List (ℕ × ℕ)), j ≤ e → ys.length = k' →
        s * powerSum q e < 2 * (m * q ^ e) →
        Sol D (m * q ^ e) (s * powerSum q e) (q + 2) ys → False
  | 0, _, _, _, _, _, h => by simp [eLoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e ys hj hlen hdef hsol
    simp only [eLoop, Nat.add_sub_cancel] at h
    have hq1 : 1 ≤ q := hq.one_lt.le
    obtain ⟨W, T, hW, hsz, hbd, hT⟩ := sol_total D ys _ _ _ hsol
    obtain ⟨c1, c2⟩ := sol_cond (hDs D hD) (by omega : 2 ≤ q + 2) le_rfl hsol
    rw [hlen] at c1 c2
    subst hpe hse
    by_cases hb : Nat.blt (m * q ^ j * tailNum (q + 2) k') NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hok := okB_of hD hdef hW
        have hcond : (Nat.blt (s * powerSum q j) (2 * (m * q ^ j)) &&
            Nat.blt (2 * (m * q ^ j) * tailDen (q + 2) k') (s * powerSum q j * tailNum (q + 2) k') &&
            okB Ds (m * q ^ j) (s * powerSum q j)) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq, hok, and_true]
          exact ⟨hdef, c1⟩
        have h1 := h.1
        rw [if_pos hcond] at h1
        exact hnext _ _ h1 hdef D hD ys hlen hsol
      · exact eLoop_sound hDs hq hq53 hnext f (j + 1) (q ^ j * q) (powerSum q j + q ^ j * q)
          (by rw [pow_succ]) (by rw [powerSum_succ_eq, pow_succ])
          h.2 D hD e ys hlt hlen hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : q ^ j ≤ q ^ e := Nat.pow_le_pow_right hq1 hj
      have h2 : m * q ^ j * tailNum (q + 2) k' ≤ m * q ^ e * tailNum (q + 2) k' :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left m h1)
      omega

private lemma qLoop_sound {Ds : List ℕ} {k' m s : ℕ} {next : ℕ → ℕ → ℕ → Bool}
    (hDs : ∀ D ∈ Ds, 0 < D) (hk : 1 ≤ k')
    (hnext : ∀ q m' s', q % 2 = 1 → 53 ≤ q → next m' s' (q + 2) = true → GoodTail Ds k' m' s' (q + 2)) :
    ∀ (f q : ℕ), q % 2 = 1 → 53 ≤ q → qLoop Ds (k' + 1) m s next f q = true →
      ∀ D ∈ Ds, ∀ ys : List (ℕ × ℕ), ys.length = k' + 1 → Sol D m s q ys → False
  | 0, _, _, _, h => by simp [qLoop] at h
  | f + 1, q, hodd, h53, h => by
    intro D hD ys hlen hsol
    simp only [qLoop] at h
    rcases ys with _ | ⟨⟨q1, e1⟩, ys⟩
    · simp at hlen
    have hlen' : ys.length = k' := by simpa using hlen
    by_cases hb : condB (k' + 1) m s q = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      obtain ⟨hlo, hq, he, hdefq, hrest⟩ := hsol
      rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
      · have h1 := h.1
        rw [if_pos (wheel53_of hq h53)] at h1
        have hne : ys ≠ [] := by
          intro h0; rw [h0] at hlen'; simp at hlen'; omega
        exact eLoop_sound hDs hq h53 (hnext q · · hodd h53) 80 1 q (1 + q) (pow_one q).symm
          (by simp [powerSum]) h1 D hD e1 ys he hlen' (hdefq hne) hrest
      · have hodd1 : q1 % 2 = 1 := by
          rcases hq.eq_two_or_odd with h2 | h2
          · omega
          · exact h2
        exact qLoop_sound hDs hk hnext f (q + 2) (by omega) (by omega) h.2 D hD _ hlen
          ⟨by omega, hq, he, hdefq, hrest⟩
    · exfalso
      apply hb
      obtain ⟨c1, c2⟩ := sol_cond (hDs D hD) (by omega : 2 ≤ q) le_rfl hsol
      simp only [List.length_cons] at c1 c2
      rw [hlen'] at c1 c2
      simp only [condB, Bool.and_eq_true, Nat.blt_eq]
      exact ⟨c2, c1⟩

private lemma chkTail_sound {Ds : List ℕ} (hDs : ∀ D ∈ Ds, 0 < D) :
    ∀ (k m s lo : ℕ), chkTail Ds k m s lo = true → lo % 2 = 1 → 53 ≤ lo → GoodTail Ds k m s lo
  | 0, _, _, _, h, _, _ => by simp [chkTail] at h
  | 1, m, s, lo, h, _, _ => leaf_sound hDs h
  | k + 2, m, s, lo, h, hodd, h53 => by
    intro hdef D hD ys hlen hsol
    rcases ys with _ | ⟨⟨q1, e1⟩, ys'⟩
    · simp at hlen
    have hne : ys' ≠ [] := by intro h0; rw [h0] at hlen; simp at hlen
    have hqmin := sol_q_ge_div hdef hne hsol
    set qmin := s / (2 * m - s) + 1
    set qminOdd := if Nat.beq (qmin % 2) 0 then qmin + 1 else qmin
    set lo' := if Nat.ble lo qminOdd then qminOdd else lo
    have hqminOdd_odd : qminOdd % 2 = 1 := by
      dsimp only [qminOdd]
      split_ifs with hb
      · rw [Nat.beq_eq] at hb; omega
      · have hne0 : qmin % 2 ≠ 0 := fun h0 => hb (Nat.beq_eq.mpr h0)
        omega
    have hlo'_odd : lo' % 2 = 1 := by
      dsimp only [lo']; split_ifs <;> assumption
    have hlo'_ge : lo ≤ lo' := by
      dsimp only [lo']; split_ifs with hb
      · rw [Nat.ble_eq] at hb; exact hb
      · exact le_rfl
    have hq1_odd : q1 % 2 = 1 := by
      obtain ⟨hlo1, hqp, _, _, _⟩ := hsol
      rcases hqp.eq_two_or_odd with h2 | h2
      · omega
      · exact h2
    have hlo'_le_q1 : lo' ≤ q1 := by
      obtain ⟨hlo1, _, _, _, _⟩ := hsol
      have hqminOdd_le : qminOdd ≤ q1 := by
        dsimp only [qminOdd]
        split_ifs with hb
        · rw [Nat.beq_eq] at hb; omega
        · exact hqmin
      dsimp only [lo']; split_ifs <;> assumption
    obtain ⟨_, hqp, he1, hdefq, hrest⟩ := hsol
    dsimp only [chkTail] at h
    refine qLoop_sound hDs (k' := k + 1) (by omega) ?_ 1000000 lo' hlo'_odd (le_trans h53 hlo'_ge) h D hD
      ((q1, e1) :: ys') hlen ⟨hlo'_le_q1, hqp, he1, hdefq, hrest⟩
    intro q m' s' hq hq53 hn
    exact chkTail_sound hDs (k + 1) m' s' (q + 2) hn (by omega) (by omega)

private def SolSlots (D : ℕ) : List (ℕ × ℕ × Bool) → ℕ → ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ) → Prop
  | [], m, s, nxt, rem, [], ys =>
      ys.length = rem ∧ s < 2 * m ∧ Sol D m s nxt ys
  | (p, emin, exact) :: rest, m, s, nxt, rem, (p', e) :: xs, ys =>
      p' = p ∧ p.Prime ∧ emin ≤ e ∧ (exact = true → emin = e) ∧
      s * powerSum p e < 2 * (m * p ^ e) ∧
      SolSlots D rest (m * p ^ e) (s * powerSum p e) nxt rem xs ys
  | _, _, _, _, _, _, _ => False

private lemma solSlots_total (D : ℕ) : ∀ (slots : List (ℕ × ℕ × Bool)) (m s nxt rem : ℕ)
    (xs ys : List (ℕ × ℕ)), 2 ≤ nxt → SolSlots D slots m s nxt rem xs ys →
    ∃ W T, s * W = 2 * (m * T) + D ∧ m * T < NB ∧
      slotMinProd slots * tailNum nxt rem ≤ T ∧
      W * (slotMaxDen slots * tailDen nxt rem) ≤ T * (slotMaxNum slots * tailNum nxt rem) ∧
      0 < T
  | [], m, s, nxt, rem, [], ys, hnxt, ⟨hlen, _, hsol⟩ => by
    obtain ⟨W, T, hW, hsz, hbd, hT⟩ := sol_total D ys m s nxt hsol
    obtain ⟨hnum, hrat⟩ := hbd nxt hnxt le_rfl
    rw [hlen] at hnum hrat
    exact ⟨W, T, hW, hsz, by simpa [slotMinProd] using hnum,
      by simpa [slotMaxDen, slotMaxNum] using hrat, hT⟩
  | (p, emin, exact) :: rest, m, s, nxt, rem, (p', e) :: xs, ys, hnxt,
      ⟨_, hp, hemin, hex, _, hrest⟩ => by
    obtain ⟨W, T, hW, hsz, hmin, hrat, hT⟩ := solSlots_total D rest _ _ nxt rem xs ys hnxt hrest
    have hp1 : 1 ≤ p := hp.one_lt.le
    refine ⟨powerSum p e * W, p ^ e * T, ?_, ?_, ?_, ?_, Nat.mul_pos (pow_pos hp.pos e) hT⟩
    · calc s * (powerSum p e * W) = s * powerSum p e * W := by ring
        _ = 2 * (m * p ^ e * T) + D := hW
        _ = 2 * (m * (p ^ e * T)) + D := by ring
    · calc m * (p ^ e * T) = m * p ^ e * T := by ring
        _ < NB := hsz
    · simp only [slotMinProd]
      rw [mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right hp1 hemin) hmin
    · have hA : powerSum p e * (if exact then p ^ emin else p - 1) ≤
          p ^ e * (if exact then powerSum p emin else p) := by
        cases exact
        · exact powerSum_bound p e p hp1 hp1 le_rfl
        · have heq : emin = e := hex rfl
          subst heq; simp [mul_comm]
      simpa only [slotMaxDen, slotMaxNum, mul_assoc] using bound_mul hA hrat
  | [], _, _, _, _, _ :: _, _, _, h => nomatch h
  | _ :: _, _, _, _, _, [], _, _, h => nomatch h

private def slotELoop (Ds : List ℕ) (p remMin remNum remDen : ℕ)
    (next : ℕ → ℕ → Bool) (m s : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, pe, se =>
    if Nat.blt (m * pe * remMin) NB then
      let m2 := m * pe
      let s2 := s * se
      (if Nat.blt s2 (2 * m2) && Nat.blt (2 * m2 * remDen) (s2 * remNum) && okB Ds m2 s2 then next m2 s2 else true) &&
        slotELoop Ds p remMin remNum remDen next m s f (pe * p) (se + pe * p)
    else true

private def chkSlots (Ds : List ℕ) (nxt rem : ℕ) : List (ℕ × ℕ × Bool) → ℕ → ℕ → Bool
  | [], m, s => if okB Ds m s then chkTail Ds rem m s nxt else true
  | (p, emin, exact) :: rest, m, s =>
    let tn := tailNum nxt rem
    let td := tailDen nxt rem
    let remMin := slotMinProd rest * tn
    let remNum := slotMaxNum rest * tn
    let remDen := slotMaxDen rest * td
    if exact then
      let m2 := m * p ^ emin
      let s2 := s * powerSum p emin
      if Nat.blt (m2 * remMin) NB && okB Ds m2 s2 && Nat.blt (2 * m2 * remDen) (s2 * remNum) then
        chkSlots Ds nxt rem rest m2 s2
      else true
    else
      slotELoop Ds p remMin remNum remDen (chkSlots Ds nxt rem rest) m s 80 (p ^ emin) (powerSum p emin)

private lemma slotELoop_sound {Ds : List ℕ} {p nxt rem : ℕ} {rest : List (ℕ × ℕ × Bool)}
    {next : ℕ → ℕ → Bool} {m s : ℕ}
    (hDs : ∀ D ∈ Ds, 0 < D) (hp : p.Prime) (hnxt : 2 ≤ nxt)
    (hrest_ge2 : ∀ sl ∈ rest, 2 ≤ sl.1)
    (hnext : ∀ m' s', next m' s' = true → ∀ D ∈ Ds, ∀ xs ys,
      SolSlots D rest m' s' nxt rem xs ys → False) :
    ∀ (f j pe se : ℕ), pe = p ^ j → se = powerSum p j →
      slotELoop Ds p (slotMinProd rest * tailNum nxt rem)
        (slotMaxNum rest * tailNum nxt rem) (slotMaxDen rest * tailDen nxt rem)
        next m s f pe se = true →
      ∀ D ∈ Ds, ∀ e xs ys, j ≤ e → s * powerSum p e < 2 * (m * p ^ e) →
        SolSlots D rest (m * p ^ e) (s * powerSum p e) nxt rem xs ys → False
  | 0, _, _, _, _, _, h => by simp [slotELoop] at h
  | f + 1, j, pe, se, hpe, hse, h => by
    intro D hD e xs ys hj hdef hsol
    simp only [slotELoop] at h
    obtain ⟨W, T, hW, hsz, hmin, hrat, hT⟩ := solSlots_total D rest _ _ nxt rem xs ys hnxt hsol
    have hD0 := hDs D hD
    have hden_pos : 0 < slotMaxDen rest * tailDen nxt rem :=
      Nat.mul_pos (slotMaxDen_pos rest hrest_ge2) (tailDen_pos nxt rem hnxt)
    have hab : 2 * (m * p ^ e) * (slotMaxDen rest * tailDen nxt rem) <
        s * powerSum p e * (slotMaxNum rest * tailNum nxt rem) := by
      have h1 : 2 * (m * p ^ e * T) * (slotMaxDen rest * tailDen nxt rem) <
          s * powerSum p e * W * (slotMaxDen rest * tailDen nxt rem) :=
        Nat.mul_lt_mul_of_pos_right (by omega) hden_pos
      have h2 : s * powerSum p e * W * (slotMaxDen rest * tailDen nxt rem) ≤
          s * powerSum p e * (T * (slotMaxNum rest * tailNum nxt rem)) := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hrat
      have h3 : T * (2 * (m * p ^ e) * (slotMaxDen rest * tailDen nxt rem)) <
          T * (s * powerSum p e * (slotMaxNum rest * tailNum nxt rem)) := by
        calc T * (2 * (m * p ^ e) * (slotMaxDen rest * tailDen nxt rem))
            = 2 * (m * p ^ e * T) * (slotMaxDen rest * tailDen nxt rem) := by ring
          _ < s * powerSum p e * (T * (slotMaxNum rest * tailNum nxt rem)) := lt_of_lt_of_le h1 h2
          _ = T * (s * powerSum p e * (slotMaxNum rest * tailNum nxt rem)) := by ring
      exact Nat.lt_of_mul_lt_mul_left h3
    subst hpe hse
    by_cases hb : Nat.blt (m * p ^ j * (slotMinProd rest * tailNum nxt rem)) NB = true
    · rw [if_pos hb, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hj with rfl | hlt
      · have hok := okB_of hD hdef hW
        have hcond : (Nat.blt (s * powerSum p j) (2 * (m * p ^ j)) &&
            Nat.blt (2 * (m * p ^ j) * (slotMaxDen rest * tailDen nxt rem))
              (s * powerSum p j * (slotMaxNum rest * tailNum nxt rem)) &&
            okB Ds (m * p ^ j) (s * powerSum p j)) = true := by
          simp only [Bool.and_eq_true, Nat.blt_eq, hok, and_true]
          exact ⟨hdef, hab⟩
        have h1 := h.1
        rw [if_pos hcond] at h1
        exact hnext _ _ h1 D hD xs ys hsol
      · exact slotELoop_sound hDs hp hnxt hrest_ge2 hnext f (j + 1) (p ^ j * p)
          (powerSum p j + p ^ j * p) (by rw [pow_succ]) (by rw [powerSum_succ_eq, pow_succ])
          h.2 D hD e xs ys hlt hdef hsol
    · exfalso
      rw [Nat.blt_eq] at hb
      have h1 : p ^ j ≤ p ^ e := Nat.pow_le_pow_right hp.one_lt.le hj
      have h2 : m * p ^ j * (slotMinProd rest * tailNum nxt rem) ≤ m * p ^ e * T :=
        Nat.mul_le_mul (Nat.mul_le_mul_left m h1) hmin
      omega

private lemma chkSlots_sound {Ds : List ℕ} {nxt rem : ℕ}
    (hDs : ∀ D ∈ Ds, 0 < D) (hodd : nxt % 2 = 1) (h53 : 53 ≤ nxt) :
    ∀ (slots : List (ℕ × ℕ × Bool)) (m s : ℕ),
      (∀ sl ∈ slots, 2 ≤ sl.1) →
      chkSlots Ds nxt rem slots m s = true →
      ∀ D ∈ Ds, ∀ xs ys, SolSlots D slots m s nxt rem xs ys → False
  | [], m, s, _, hchk, D, hD, [], ys, ⟨hlen, hdef, hsol⟩ => by
    obtain ⟨W, T, hW, -, -, -⟩ := sol_total D ys m s nxt hsol
    have hok := okB_of hD hdef hW
    simp only [chkSlots, hok, if_true] at hchk
    exact chkTail_sound hDs rem m s nxt hchk hodd h53 hdef D hD ys hlen hsol
  | (p, emin, exact) :: rest, m, s, hge2, hchk, D, hD, (p', e) :: xs, ys,
      ⟨_, hp, hemin, hex, hdef, hrest⟩ => by
    have hrest_ge2 : ∀ sl ∈ rest, 2 ≤ sl.1 := fun sl hsl => hge2 sl (List.mem_cons_of_mem _ hsl)
    simp only [chkSlots] at hchk
    cases exact
    · simp only [Bool.false_eq_true, if_false] at hchk
      exact slotELoop_sound hDs hp (by omega) hrest_ge2
        (fun m' s' h' => chkSlots_sound hDs hodd h53 rest m' s' hrest_ge2 h')
        80 emin (p ^ emin) (powerSum p emin) rfl rfl hchk D hD e xs ys hemin hdef hrest
    · simp only [if_true] at hchk
      have heq : emin = e := hex rfl
      subst heq
      obtain ⟨W, T, hW, hsz, hmin, hrat, hT⟩ := solSlots_total D rest _ _ nxt rem xs ys (by omega) hrest
      have hD0 := hDs D hD
      have hden_pos : 0 < slotMaxDen rest * tailDen nxt rem :=
        Nat.mul_pos (slotMaxDen_pos rest hrest_ge2) (tailDen_pos nxt rem (by omega))
      have hab : 2 * (m * p ^ emin) * (slotMaxDen rest * tailDen nxt rem) <
          s * powerSum p emin * (slotMaxNum rest * tailNum nxt rem) := by
        have h1 : 2 * (m * p ^ emin * T) * (slotMaxDen rest * tailDen nxt rem) <
            s * powerSum p emin * W * (slotMaxDen rest * tailDen nxt rem) :=
          Nat.mul_lt_mul_of_pos_right (by omega) hden_pos
        have h2 : s * powerSum p emin * W * (slotMaxDen rest * tailDen nxt rem) ≤
            s * powerSum p emin * (T * (slotMaxNum rest * tailNum nxt rem)) := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hrat
        have h3 : T * (2 * (m * p ^ emin) * (slotMaxDen rest * tailDen nxt rem)) <
            T * (s * powerSum p emin * (slotMaxNum rest * tailNum nxt rem)) := by
          calc T * (2 * (m * p ^ emin) * (slotMaxDen rest * tailDen nxt rem))
              = 2 * (m * p ^ emin * T) * (slotMaxDen rest * tailDen nxt rem) := by ring
            _ < s * powerSum p emin * (T * (slotMaxNum rest * tailNum nxt rem)) := lt_of_lt_of_le h1 h2
            _ = T * (s * powerSum p emin * (slotMaxNum rest * tailNum nxt rem)) := by ring
        exact Nat.lt_of_mul_lt_mul_left h3
      have hsz1 : m * p ^ emin * (slotMinProd rest * tailNum nxt rem) < NB :=
        lt_of_le_of_lt (Nat.mul_le_mul_left _ hmin) hsz
      have hok := okB_of hD hdef hW
      have hcond : (Nat.blt (m * p ^ emin * (slotMinProd rest * tailNum nxt rem)) NB &&
          okB Ds (m * p ^ emin) (s * powerSum p emin) &&
          Nat.blt (2 * (m * p ^ emin) * (slotMaxDen rest * tailDen nxt rem))
            (s * powerSum p emin * (slotMaxNum rest * tailNum nxt rem))) = true := by
        simp only [Bool.and_eq_true, Nat.blt_eq, hok, and_true]
        exact ⟨hsz1, hab⟩
      rw [if_pos hcond] at hchk
      exact chkSlots_sound hDs hodd h53 rest _ _ hrest_ge2 hchk D hD xs ys hrest
  | [], _, _, _, _, _, _, _ :: _, _, h => nomatch h
  | _ :: _, _, _, _, _, _, _, [], _, h => nomatch h

/- ### Part 4: Target T9 certificates and main proof -/

private def B0 : ℕ := 18692289
private def T0 : ℕ := 17207652
private def C0 : ℕ := 27

private def slots9 : List (ℕ × ℕ × Bool) :=
  [(3, 8, true), (7, 1, true), (11, 1, false), (37, 1, false)]

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private lemma baseCover : Covered B0.properDivisors C0 T0 := by
  have h : checkDivSet [(3, 8), (7, 1), (11, 1), (37, 1)] B0 8 C0 17207679 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma res11 : Residues B0 11 17 :=
  checkRes_sound (by decide +kernel : checkRes [1, 3, 7, 9] B0 11 17 = true)

private lemma res37 : Residues B0 37 63 :=
  checkRes_sound (by decide +kernel : checkRes [1, 3, 7, 9, 11, 21, 27] B0 37 63 = true)

set_option maxHeartbeats 0 in
set_option maxRecDepth 65536 in
private lemma cert_ok : chkSlots Ds9 53 5 slots9 1 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
theorem solve :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H4_R1.H2 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird hprim
  rcases List.forall₂_cons_left_iff.mp hfa with ⟨⟨p3, e3⟩, xs1, h3, hfa1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hfa1 with ⟨⟨p7, e7⟩, xs2, h7, hfa2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hfa2 with ⟨⟨p11, e11⟩, xs3, h11, hfa3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hfa3 with ⟨⟨p37, e37⟩, xs4, h37, hfa4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hfa4 with rfl
  rcases h3 with ⟨hp3p, hp3eq, _, he3_ex⟩
  rcases h7 with ⟨hp7p, hp7eq, _, he7_ex⟩
  rcases h11 with ⟨hp11p, hp11eq, he11_lo, _⟩
  rcases h37 with ⟨hp37p, hp37eq, he37_lo, _⟩
  have hp3 : p3 = 3 := hp3eq.symm
  have he3 : e3 = 8 := (he3_ex rfl).symm
  have hp7 : p7 = 7 := hp7eq.symm
  have he7 : e7 = 1 := (he7_ex rfl).symm
  have hp11 : p11 = 11 := hp11eq.symm
  have hp37 : p37 = 37 := hp37eq.symm
  subst hp3 he3 hp7 he7 hp11 hp37
  change 1 ≤ e11 at he11_lo
  change 1 ≤ e37 at he37_lo
  rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | _⟩⟩⟩⟩⟩ <;>
    try simp at hlen
  simp only [List.foldr_cons, List.foldr_nil] at hfold
  rcases hfold with ⟨hq1_lo, _, hq1p, hq1o, hf1,
    hq2_lo, _, hq2p, hq2o, hf2,
    hq3_lo, _, hq3p, hq3o, hf3,
    hq4_lo, _, hq4p, hq4o, hf4,
    hq5_lo, _, hq5p, hq5o, hf5, _⟩
  set M := 11 ^ (e11 - 1) * 37 ^ (e37 - 1)
  set ms := B0 * M
  set m1 := ms * q1 ^ f1
  set m2 := m1 * q2 ^ f2
  set m3 := m2 * q3 ^ f3
  set m4 := m3 * q4 ^ f4
  have h11split : 11 ^ e11 = 11 * 11 ^ (e11 - 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' he11_lo, pow_add, pow_one]
  have h37split : 37 ^ e37 = 37 * 37 ^ (e37 - 1) := by
    conv_lhs => rw [← Nat.add_sub_cancel' he37_lo, pow_add, pow_one]
  have hms_eq : 3 ^ 8 * 7 ^ 1 * 11 ^ e11 * 37 ^ e37 = ms := by
    dsimp only [ms, M, B0]; rw [h11split, h37split]; ring
  have hn_eq : n = m4 * q5 ^ f5 := by
    dsimp only [n, m4, m3, m2, m1]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [← hms_eq]; ring
  have hps3 : powerSum 3 8 = 9841 := by decide
  have hps7 : powerSum 7 1 = 8 := by decide
  have hsig_eq : sigma 1 n =
      9841 * 8 * powerSum 11 e11 * powerSum 37 e37 *
        powerSum q1 f1 * powerSum q2 f2 * powerSum q3 f3 * powerSum q4 f4 * powerSum q5 f5 := by
    dsimp only [n]
    rw [sigma_list _ hprimes hpw]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one]
    rw [powerSum_eq_sigma hp3p, powerSum_eq_sigma hp7p, powerSum_eq_sigma hp11p,
      powerSum_eq_sigma hp37p, powerSum_eq_sigma hq1p, powerSum_eq_sigma hq2p,
      powerSum_eq_sigma hq3p, powerSum_eq_sigma hq4p, powerSum_eq_sigma hq5p, hps3, hps7]
    ring
  have hB0_pos : 0 < B0 := by decide
  have hq1_pos : 0 < q1 := hq1p.pos
  have hq2_pos : 0 < q2 := hq2p.pos
  have hq3_pos : 0 < q3 := hq3p.pos
  have hq4_pos : 0 < q4 := hq4p.pos
  have hq5_pos : 0 < q5 := hq5p.pos
  have hM_pos : 0 < M := by positivity
  have hms_pos : 0 < ms := Nat.mul_pos hB0_pos hM_pos
  have hm1_pos : 0 < m1 := Nat.mul_pos hms_pos (pow_pos hq1p.pos f1)
  have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (pow_pos hq2p.pos f2)
  have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (pow_pos hq3p.pos f3)
  have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (pow_pos hq4p.pos f4)
  have hn_pos : 0 < n := by rw [hn_eq]; exact Nat.mul_pos hm4_pos (pow_pos hq5p.pos f5)
  have hq1_le : q1 ≤ q1 ^ f1 := Nat.le_self_pow (by omega) q1
  have hq2_le : q2 ≤ q2 ^ f2 := Nat.le_self_pow (by omega) q2
  have hq3_le : q3 ≤ q3 ^ f3 := Nat.le_self_pow (by omega) q3
  have hq4_le : q4 ≤ q4 ^ f4 := Nat.le_self_pow (by omega) q4
  have hq5_le : q5 ≤ q5 ^ f5 := Nat.le_self_pow (by omega) q5
  -- Step 1: Extend covering over 11, 37
  have hcov_11 : Covered (B0 * 11 ^ (e11 - 1)).properDivisors C0 (T0 * 11 ^ (e11 - 1)) :=
    cover_mul_pow (by decide) (by decide) res11 baseCover (by decide) (e11 - 1)
  have hB11_pos : 0 < B0 * 11 ^ (e11 - 1) := Nat.mul_pos hB0_pos (by positivity)
  have hcov_ms : Covered ms.properDivisors C0 (T0 * M) := by
    have hT : T0 ≤ T0 * 11 ^ (e11 - 1) := Nat.le_mul_of_pos_right T0 (by positivity)
    have hc := cover_mul_pow hB11_pos (by decide)
      (residues_mono (dvd_mul_right B0 _) hB11_pos res37)
      hcov_11 (by dsimp [C0, T0] at *; omega) (e37 - 1)
    have hmseq : B0 * 11 ^ (e11 - 1) * 37 ^ (e37 - 1) = ms := by dsimp only [ms, M]; ring
    have hTeq : T0 * 11 ^ (e11 - 1) * 37 ^ (e37 - 1) = T0 * M := by dsimp only [M]; ring
    rwa [hmseq, hTeq] at hc
  -- Step 2: Non-divisibility for fresh primes q1..q5
  have hndvd_ms : ∀ q : ℕ, q.Prime → 53 ≤ q → ¬ q ∣ ms := by
    intro q hqp h53 hdiv
    rw [← hms_eq] at hdiv
    have h1 := not_dvd_prime_pow_of_ne hqp (by decide : Nat.Prime 3) (by omega) (e := 8)
    have h2 := not_dvd_prime_pow_of_ne hqp (by decide : Nat.Prime 7) (by omega) (e := 1)
    have h3 := not_dvd_prime_pow_of_ne hqp (by decide : Nat.Prime 11) (by omega) (e := e11)
    have h4 := not_dvd_prime_pow_of_ne hqp (by decide : Nat.Prime 37) (by omega) (e := e37)
    have hall : ¬ q ∣ 3 ^ 8 * 7 ^ 1 * 11 ^ e11 * 37 ^ e37 := by
      simp only [not_dvd_mul_iff hqp]
      exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact hall hdiv
  have hndvd_m1 : ¬ q2 ∣ m1 := by
    rw [not_dvd_mul_iff hq2p]
    exact ⟨hndvd_ms q2 hq2p (by omega), not_dvd_prime_pow_of_ne hq2p hq1p (by omega)⟩
  have hndvd_m2 : ¬ q3 ∣ m2 := by
    rw [not_dvd_mul_iff hq3p, not_dvd_mul_iff hq3p]
    exact ⟨⟨hndvd_ms q3 hq3p (by omega), not_dvd_prime_pow_of_ne hq3p hq1p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq3p hq2p (by omega)⟩
  have hndvd_m3 : ¬ q4 ∣ m3 := by
    rw [not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p, not_dvd_mul_iff hq4p]
    exact ⟨⟨⟨hndvd_ms q4 hq4p (by omega), not_dvd_prime_pow_of_ne hq4p hq1p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq4p hq2p (by omega)⟩, not_dvd_prime_pow_of_ne hq4p hq3p (by omega)⟩
  have hndvd_m4 : ¬ q5 ∣ m4 := by
    rw [not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p, not_dvd_mul_iff hq5p]
    exact ⟨⟨⟨⟨hndvd_ms q5 hq5p (by omega), not_dvd_prime_pow_of_ne hq5p hq1p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq5p hq2p (by omega)⟩, not_dvd_prime_pow_of_ne hq5p hq3p (by omega)⟩,
      not_dvd_prime_pow_of_ne hq5p hq4p (by omega)⟩
  -- Step 3: Pure size bounds for ALL FIVE primes q1..q5
  have hB_ms : B0 ≤ ms := Nat.le_mul_of_pos_right B0 hM_pos
  have hq1_lt : q1 ≤ 556 := by
    by_contra hgt
    have h1 : 557 ≤ q1 := by omega
    have h2 : B0 * 557 ^ 5 ≤ n := by
      rw [hn_eq]
      have hp1 : 557 ≤ q1 ^ f1 := le_trans h1 hq1_le
      have hp2 : 557 ≤ q2 ^ f2 := le_trans (by omega) hq2_le
      have hp3 : 557 ≤ q3 ^ f3 := le_trans (by omega) hq3_le
      have hp4 : 557 ≤ q4 ^ f4 := le_trans (by omega) hq4_le
      have hp5 : 557 ≤ q5 ^ f5 := le_trans (by omega) hq5_le
      have hprod : 557 ^ 5 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
        calc 557 ^ 5 = 557 * 557 * 557 * 557 * 557 := by ring
          _ ≤ _ := this
      calc B0 * 557 ^ 5 ≤ ms * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
            Nat.mul_le_mul hB_ms hprod
        _ = m4 * q5 ^ f5 := by dsimp only [m4, m3, m2, m1]; ring
    dsimp [B0] at h2; omega
  have hq2_lt : q2 ≤ 1002 := by
    by_contra hgt
    have h1 : 1003 ≤ q2 := by omega
    have h2 : B0 * 53 * 1003 ^ 4 ≤ n := by
      rw [hn_eq]
      have hp1 : 53 ≤ q1 ^ f1 := le_trans hq1_lo hq1_le
      have hp2 : 1003 ≤ q2 ^ f2 := le_trans h1 hq2_le
      have hp3 : 1003 ≤ q3 ^ f3 := le_trans (by omega) hq3_le
      have hp4 : 1003 ≤ q4 ^ f4 := le_trans (by omega) hq4_le
      have hp5 : 1003 ≤ q5 ^ f5 := le_trans (by omega) hq5_le
      have hprod : 53 * 1003 ^ 4 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
        calc 53 * 1003 ^ 4 = 53 * 1003 * 1003 * 1003 * 1003 := by ring
          _ ≤ _ := this
      calc B0 * 53 * 1003 ^ 4 = B0 * (53 * 1003 ^ 4) := by ring
        _ ≤ ms * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul hB_ms hprod
        _ = m4 * q5 ^ f5 := by dsimp only [m4, m3, m2, m1]; ring
    dsimp [B0] at h2; omega
  have hq3_lt : q3 ≤ 2638 := by
    by_contra hgt
    have h1 : 2639 ≤ q3 := by omega
    have h2 : B0 * 53 * 55 * 2639 ^ 3 ≤ n := by
      rw [hn_eq]
      have hp1 : 53 ≤ q1 ^ f1 := le_trans hq1_lo hq1_le
      have hp2 : 55 ≤ q2 ^ f2 := le_trans (by omega) hq2_le
      have hp3 : 2639 ≤ q3 ^ f3 := le_trans h1 hq3_le
      have hp4 : 2639 ≤ q4 ^ f4 := le_trans (by omega) hq4_le
      have hp5 : 2639 ≤ q5 ^ f5 := le_trans (by omega) hq5_le
      have hprod : 53 * 55 * 2639 ^ 3 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
        calc 53 * 55 * 2639 ^ 3 = 53 * 55 * 2639 * 2639 * 2639 := by ring
          _ ≤ _ := this
      calc B0 * 53 * 55 * 2639 ^ 3 = B0 * (53 * 55 * 2639 ^ 3) := by ring
        _ ≤ ms * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul hB_ms hprod
        _ = m4 * q5 ^ f5 := by dsimp only [m4, m3, m2, m1]; ring
    dsimp [B0] at h2; omega
  have hq4_lt : q4 ≤ 17947 := by
    by_contra hgt
    have h1 : 17948 ≤ q4 := by omega
    have h2 : B0 * 53 * 55 * 57 * 17948 ^ 2 ≤ n := by
      rw [hn_eq]
      have hp1 : 53 ≤ q1 ^ f1 := le_trans hq1_lo hq1_le
      have hp2 : 55 ≤ q2 ^ f2 := le_trans (by omega) hq2_le
      have hp3 : 57 ≤ q3 ^ f3 := le_trans (by omega) hq3_le
      have hp4 : 17948 ≤ q4 ^ f4 := le_trans h1 hq4_le
      have hp5 : 17948 ≤ q5 ^ f5 := le_trans (by omega) hq5_le
      have hprod : 53 * 55 * 57 * 17948 ^ 2 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
        have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
        calc 53 * 55 * 57 * 17948 ^ 2 = 53 * 55 * 57 * 17948 * 17948 := by ring
          _ ≤ _ := this
      calc B0 * 53 * 55 * 57 * 17948 ^ 2 = B0 * (53 * 55 * 57 * 17948 ^ 2) := by ring
        _ ≤ ms * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul hB_ms hprod
        _ = m4 * q5 ^ f5 := by dsimp only [m4, m3, m2, m1]; ring
    dsimp [B0] at h2; omega
  have hq5_lt : q5 ≤ 5459373 := by
    by_contra hgt
    have h1 : 5459374 ≤ q5 := by omega
    have h2 : B0 * 53 * 55 * 57 * 59 * 5459374 ≤ n := by
      rw [hn_eq]
      have hp1 : 53 ≤ q1 ^ f1 := le_trans hq1_lo hq1_le
      have hp2 : 55 ≤ q2 ^ f2 := le_trans (by omega) hq2_le
      have hp3 : 57 ≤ q3 ^ f3 := le_trans (by omega) hq3_le
      have hp4 : 59 ≤ q4 ^ f4 := le_trans (by omega) hq4_le
      have hp5 : 5459374 ≤ q5 ^ f5 := le_trans h1 hq5_le
      have hprod : 53 * 55 * 57 * 59 * 5459374 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp1 hp2) hp3) hp4) hp5
      calc B0 * 53 * 55 * 57 * 59 * 5459374 = B0 * (53 * 55 * 57 * 59 * 5459374) := by ring
        _ ≤ ms * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul hB_ms hprod
        _ = m4 * q5 ^ f5 := by dsimp only [m4, m3, m2, m1]; ring
    dsimp [B0] at h2; omega
  -- Step 4: Extend covering over q1..q5
  have hcov_m1 : Covered m1.properDivisors C0 (T0 * M * q1 ^ f1) := by
    have hT : T0 ≤ T0 * M := Nat.le_mul_of_pos_right T0 hM_pos
    exact cover_mul_fresh_pow hms_pos hq1p.pos (hndvd_ms q1 hq1p hq1_lo) hcov_ms
      (by dsimp [C0, T0] at *; omega) f1
  have hcov_m2 : Covered m2.properDivisors C0 (T0 * M * q1 ^ f1 * q2 ^ f2) := by
    have hT : T0 * 53 ≤ T0 * M * q1 ^ f1 := by
      have : 53 ≤ M * q1 ^ f1 := le_trans (le_trans hq1_lo hq1_le) (Nat.le_mul_of_pos_left _ hM_pos)
      calc T0 * 53 ≤ T0 * (M * q1 ^ f1) := Nat.mul_le_mul_left T0 this
        _ = T0 * M * q1 ^ f1 := by ring
    exact cover_mul_fresh_pow hm1_pos hq2p.pos hndvd_m1 hcov_m1
      (by dsimp [C0, T0] at *; omega) f2
  have hcov_m3 : Covered m3.properDivisors C0 (T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) := by
    have hT : T0 * 53 * 55 ≤ T0 * M * q1 ^ f1 * q2 ^ f2 := by
      have h1 : 53 ≤ M * q1 ^ f1 := le_trans (le_trans hq1_lo hq1_le) (Nat.le_mul_of_pos_left _ hM_pos)
      have h2 : 55 ≤ q2 ^ f2 := le_trans (by omega) hq2_le
      calc T0 * 53 * 55 = T0 * (53 * 55) := by ring
        _ ≤ T0 * (M * q1 ^ f1 * q2 ^ f2) := Nat.mul_le_mul_left T0 (Nat.mul_le_mul h1 h2)
        _ = T0 * M * q1 ^ f1 * q2 ^ f2 := by ring
    exact cover_mul_fresh_pow hm2_pos hq3p.pos hndvd_m2 hcov_m2
      (by dsimp [C0, T0] at *; omega) f3
  have hcov_m4 : Covered m4.properDivisors C0 (T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := by
    have hT : T0 * 53 * 55 * 57 ≤ T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by
      have h1 : 53 ≤ M * q1 ^ f1 := le_trans (le_trans hq1_lo hq1_le) (Nat.le_mul_of_pos_left _ hM_pos)
      have h2 : 55 ≤ q2 ^ f2 := le_trans (by omega) hq2_le
      have h3 : 57 ≤ q3 ^ f3 := le_trans (by omega) hq3_le
      calc T0 * 53 * 55 * 57 = T0 * (53 * 55 * 57) := by ring
        _ ≤ T0 * (M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3) :=
            Nat.mul_le_mul_left T0 (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3)
        _ = T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 := by ring
    exact cover_mul_fresh_pow hm3_pos hq4p.pos hndvd_m3 hcov_m3
      (by dsimp [C0, T0] at *; omega) f4
  have hcov_n : Covered n.properDivisors C0
      (T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := by
    have hT : T0 * 53 * 55 * 57 * 59 ≤ T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by
      have h1 : 53 ≤ M * q1 ^ f1 := le_trans (le_trans hq1_lo hq1_le) (Nat.le_mul_of_pos_left _ hM_pos)
      have h2 : 55 ≤ q2 ^ f2 := le_trans (by omega) hq2_le
      have h3 : 57 ≤ q3 ^ f3 := le_trans (by omega) hq3_le
      have h4 : 59 ≤ q4 ^ f4 := le_trans (by omega) hq4_le
      calc T0 * 53 * 55 * 57 * 59 = T0 * (53 * 55 * 57 * 59) := by ring
        _ ≤ T0 * (M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) :=
            Nat.mul_le_mul_left T0 (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3) h4)
        _ = T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by ring
    rw [hn_eq]
    exact cover_mul_fresh_pow hm4_pos hq5p.pos hndvd_m4 hcov_m4
      (by dsimp [C0, T0] at *; omega) f5
  -- Step 5: Upper bound Delta <= Tn
  set Tn := T0 * M * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5
  have hTn_rel : B0 * Tn = T0 * n := by
    rw [hn_eq]; dsimp only [Tn, m4, m3, m2, m1, ms]; ring
  have hDel_le_Tn : sigma 1 n - 2 * n ≤ Tn := by
    have b11 : powerSum 11 e11 * 10 ≤ 11 ^ e11 * 11 := powerSum_bound 11 e11 11 (by omega) (by omega) le_rfl
    have b37 : powerSum 37 e37 * 36 ≤ 37 ^ e37 * 37 := powerSum_bound 37 e37 37 (by omega) (by omega) le_rfl
    have bq1 : powerSum q1 f1 * 52 ≤ q1 ^ f1 * 53 := powerSum_bound q1 f1 53 hq1p.one_lt.le (by omega) hq1_lo
    have bq2 : powerSum q2 f2 * 54 ≤ q2 ^ f2 * 55 := powerSum_bound q2 f2 55 hq2p.one_lt.le (by omega) (by omega)
    have bq3 : powerSum q3 f3 * 56 ≤ q3 ^ f3 * 57 := powerSum_bound q3 f3 57 hq3p.one_lt.le (by omega) (by omega)
    have bq4 : powerSum q4 f4 * 58 ≤ q4 ^ f4 * 59 := powerSum_bound q4 f4 59 hq4p.one_lt.le (by omega) (by omega)
    have bq5 : powerSum q5 f5 * 60 ≤ q5 ^ f5 * 61 := powerSum_bound q5 f5 61 hq5p.one_lt.le (by omega) (by omega)
    have ball := bound_mul (bound_mul b11 b37)
      (bound_mul (bound_mul bq1 bq2) (bound_mul bq3 (bound_mul bq4 bq5)))
    have hsig_ub : sigma 1 n * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60))))) ≤
        n * (9841 * 8 * (11 * 37 * (53 * 55 * (57 * (59 * 61))))) := by
      have hm := Nat.mul_le_mul_left (9841 * 8 * 6561 * 7) ball
      rw [hsig_eq, hn_eq]
      have hL : 9841 * 8 * powerSum 11 e11 * powerSum 37 e37 *
          powerSum q1 f1 * powerSum q2 f2 * powerSum q3 f3 * powerSum q4 f4 * powerSum q5 f5 *
          (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60))))) =
          (9841 * 8 * 6561 * 7) * (powerSum 11 e11 * powerSum 37 e37 *
            (powerSum q1 f1 * powerSum q2 f2 * (powerSum q3 f3 * (powerSum q4 f4 * powerSum q5 f5))) *
            (10 * 36 * (52 * 54 * (56 * (58 * 60))))) := by
        ring
      have hR : m4 * q5 ^ f5 * (9841 * 8 * (11 * 37 * (53 * 55 * (57 * (59 * 61))))) =
          (9841 * 8 * 6561 * 7) * (11 ^ e11 * 37 ^ e37 *
            (q1 ^ f1 * q2 ^ f2 * (q3 ^ f3 * (q4 ^ f4 * q5 ^ f5))) *
            (11 * 37 * (53 * 55 * (57 * (59 * 61))))) := by
        dsimp only [m4, m3, m2, m1]; rw [← hms_eq]; ring
      rw [hL, hR]; exact hm
    have hnum : 9841 * 8 * (11 * 37 * (53 * 55 * (57 * (59 * 61)))) * B0 ≤
        (2 * B0 + T0) * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60))))) := by
      dsimp [B0, T0]; norm_num
    have hcomb : sigma 1 n * B0 * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60))))) ≤
        (2 * B0 + T0) * n * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60))))) := by
      calc sigma 1 n * B0 * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60)))))
          = sigma 1 n * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60))))) * B0 := by ring
        _ ≤ n * (9841 * 8 * (11 * 37 * (53 * 55 * (57 * (59 * 61))))) * B0 :=
            Nat.mul_le_mul_right B0 hsig_ub
        _ = n * (9841 * 8 * (11 * 37 * (53 * 55 * (57 * (59 * 61)))) * B0) := by ring
        _ ≤ n * ((2 * B0 + T0) * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60)))))) :=
            Nat.mul_le_mul_left n hnum
        _ = (2 * B0 + T0) * n * (6561 * 7 * (10 * 36 * (52 * 54 * (56 * (58 * 60))))) := by ring
    have hBsig := Nat.le_of_mul_le_mul_right hcomb (by positivity)
    have hBsig' : B0 * sigma 1 n ≤ B0 * (2 * n) + B0 * Tn := by
      calc B0 * sigma 1 n = sigma 1 n * B0 := by ring
        _ ≤ (2 * B0 + T0) * n := hBsig
        _ = B0 * (2 * n) + T0 * n := by ring
        _ = B0 * (2 * n) + B0 * Tn := by rw [hTn_rel]
    have : B0 * (sigma 1 n - 2 * n) ≤ B0 * Tn := by
      rw [Nat.mul_sub_left_distrib]; omega
    exact Nat.le_of_mul_le_mul_left this hB0_pos
  -- Step 6: Deduce Delta in {2, 6, 26}
  set Δ := sigma 1 n - 2 * n
  have hAb : 2 * n < sigma 1 n := by
    have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have ha := hweird.1
    unfold Nat.Abundant at ha
    rw [sigma_one_apply]
    omega
  have hDel_lt : Δ < C0 := by
    by_contra hge
    exact hweird.2 (pp_of_sum hweird.1 (hcov_n Δ (by omega) hDel_le_Tn))
  have hDel_mod4 : Δ % 4 = 2 := by
    have hn_odd : Odd n := by
      rw [hn_eq]; dsimp only [m4, m3, m2, m1]; rw [← hms_eq]
      have h3o : Odd (3 ^ 8) := Odd.pow ⟨1, rfl⟩
      have h7o : Odd (7 ^ 1) := Odd.pow ⟨3, rfl⟩
      have h11o : Odd (11 ^ e11) := Odd.pow ⟨5, rfl⟩
      have h37o : Odd (37 ^ e37) := Odd.pow ⟨18, rfl⟩
      exact (((((((h3o.mul h7o).mul h11o).mul h37o).mul (Odd.pow hq1o)).mul
        (Odd.pow hq2o)).mul (Odd.pow hq3o)).mul (Odd.pow hq4o)).mul (Odd.pow hq5o)
    have h4sig : 4 ∣ sigma 1 n := by
      rw [hsig_eq]
      exact ⟨9841 * 2 * powerSum 11 e11 * powerSum 37 e37 *
        powerSum q1 f1 * powerSum q2 f2 * powerSum q3 f3 * powerSum q4 f4 * powerSum q5 f5, by ring⟩
    rcases hn_odd with ⟨u, hu⟩
    rcases h4sig with ⟨w, hw⟩
    dsimp only [Δ]; omega
  have hB0_dvd : B0 ∣ n := by
    rw [hn_eq]; dsimp only [m4, m3, m2, m1, ms]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right B0 M) _) _) _) _) _
  have hsub := properDivisors_mono hB0_dvd hn_pos
  have hkill_pair : ∀ a b : ℕ, a ≠ b → a ∈ B0.properDivisors → b ∈ B0.properDivisors → Δ ≠ a + b := by
    intro a b hab ha hb heq
    apply hweird.2
    refine pp_of_sum hweird.1 ⟨{a, b}, ?_, ?_⟩
    · intro x hx
      apply hsub
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ha
      · exact hb
    · rw [Finset.sum_pair hab]; omega
  have hne10 : Δ ≠ 10 := hkill_pair 1 9 (by decide) (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
    (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
  have hne14 : Δ ≠ 14 := hkill_pair 3 11 (by decide) (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
    (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
  have hne18 : Δ ≠ 18 := hkill_pair 7 11 (by decide) (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
    (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
  have hne22 : Δ ≠ 22 := hkill_pair 1 21 (by decide) (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
    (Nat.mem_properDivisors.mpr (by dsimp [B0]; decide))
  have hDel_mem : Δ ∈ Ds9 := by
    simp only [Ds9, List.mem_cons, List.mem_nil_iff, or_false]
    dsimp [C0] at hDel_lt
    omega
  -- Step 7: Build SolSlots and contradict via cert_ok
  have hdef_sub : ∀ d : ℕ, d ∣ n → d < n → sigma 1 d < 2 * d :=
    fun d hd hlt' => deficient_sigma_lt (hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt'⟩))
  have hcop_ms : ∀ q : ℕ, q.Prime → 53 ≤ q → ms.Coprime q :=
    fun q hqp h53 => (hqp.coprime_iff_not_dvd.mpr (hndvd_ms q hqp h53)).symm
  have hsig_ms : sigma 1 ms = 9841 * 8 * powerSum 11 e11 * powerSum 37 e37 := by
    have h1 := sigma_list [(3, 8), (7, 1), (11, e11), (37, e37)]
      (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact hp3p
          · exact hp7p
          · exact hp11p
          · exact hp37p)
      (by simp)
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h1
    rw [show 3 ^ 8 * (7 ^ 1 * (11 ^ e11 * 37 ^ e37)) = ms by rw [← hms_eq]; ring] at h1
    rw [h1, powerSum_eq_sigma hp3p, powerSum_eq_sigma hp7p, powerSum_eq_sigma hp11p,
      powerSum_eq_sigma hp37p, hps3, hps7]
    ring
  have hsig_m1 : sigma 1 m1 = sigma 1 ms * powerSum q1 f1 := by
    have hc : ms.Coprime (q1 ^ f1) := (hcop_ms q1 hq1p hq1_lo).pow_right f1
    rw [show m1 = ms * q1 ^ f1 from rfl, isMultiplicative_sigma.map_mul_of_coprime hc,
      powerSum_eq_sigma hq1p]
  have hsig_m2 : sigma 1 m2 = sigma 1 m1 * powerSum q2 f2 := by
    have hc : m1.Coprime (q2 ^ f2) := ((hq2p.coprime_iff_not_dvd.mpr hndvd_m1).symm).pow_right f2
    rw [show m2 = m1 * q2 ^ f2 from rfl, isMultiplicative_sigma.map_mul_of_coprime hc,
      powerSum_eq_sigma hq2p]
  have hsig_m3 : sigma 1 m3 = sigma 1 m2 * powerSum q3 f3 := by
    have hc : m2.Coprime (q3 ^ f3) := ((hq3p.coprime_iff_not_dvd.mpr hndvd_m2).symm).pow_right f3
    rw [show m3 = m2 * q3 ^ f3 from rfl, isMultiplicative_sigma.map_mul_of_coprime hc,
      powerSum_eq_sigma hq3p]
  have hsig_m4 : sigma 1 m4 = sigma 1 m3 * powerSum q4 f4 := by
    have hc : m3.Coprime (q4 ^ f4) := ((hq4p.coprime_iff_not_dvd.mpr hndvd_m3).symm).pow_right f4
    rw [show m4 = m3 * q4 ^ f4 from rfl, isMultiplicative_sigma.map_mul_of_coprime hc,
      powerSum_eq_sigma hq4p]
  have hdef_3 : 1 * powerSum 3 8 < 2 * (1 * 3 ^ 8) := by rw [hps3]; decide
  have hdef_7 : 1 * powerSum 3 8 * powerSum 7 1 < 2 * (1 * 3 ^ 8 * 7 ^ 1) := by
    rw [hps3, hps7]; decide
  have hdef_11 : 1 * powerSum 3 8 * powerSum 7 1 * powerSum 11 e11 <
      2 * (1 * 3 ^ 8 * 7 ^ 1 * 11 ^ e11) := by
    have hs : sigma 1 (3 ^ 8 * 7 ^ 1 * 11 ^ e11) = 9841 * 8 * powerSum 11 e11 := by
      have h := sigma_list [(3, 8), (7, 1), (11, e11)]
        (by intro x hx; simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
            rcases hx with rfl | rfl | rfl
            · exact hp3p
            · exact hp7p
            · exact hp11p)
        (by simp)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
      rw [show 3 ^ 8 * (7 ^ 1 * 11 ^ e11) = 3 ^ 8 * 7 ^ 1 * 11 ^ e11 by ring] at h
      rw [h, powerSum_eq_sigma hp3p, powerSum_eq_sigma hp7p, powerSum_eq_sigma hp11p, hps3, hps7]
      ring
    have hd : 3 ^ 8 * 7 ^ 1 * 11 ^ e11 ∣ n := by
      rw [hn_eq]; dsimp only [m4, m3, m2, m1]; rw [← hms_eq]
      exact ⟨37 ^ e37 * q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩
    have hlt' : 3 ^ 8 * 7 ^ 1 * 11 ^ e11 < n := by
      rw [hn_eq]; dsimp only [m4, m3, m2, m1]; rw [← hms_eq]
      have h1 : 1 < 37 ^ e37 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
        one_lt_mul_of_gt (lt_of_lt_of_le (by decide : 1 < 37) (Nat.le_self_pow (by omega) 37)) (by positivity)
      calc 3 ^ 8 * 7 ^ 1 * 11 ^ e11 < (3 ^ 8 * 7 ^ 1 * 11 ^ e11) *
            (37 ^ e37 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5)) :=
            lt_mul_of_one_lt_right (by positivity) h1
        _ = _ := by ring
    have h := hdef_sub _ hd hlt'
    rw [hs] at h; rw [hps3, hps7]; simpa using h
  have hdef_ms : sigma 1 ms < 2 * ms := by
    apply hdef_sub ms (by rw [hn_eq]; dsimp only [m4, m3, m2, m1]; exact ⟨q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩)
    rw [hn_eq]; dsimp only [m4, m3, m2, m1]
    have h1 : 1 < q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
      one_lt_mul_of_gt (by have := hq1_le; omega) (by positivity)
    calc ms < ms * (q1 ^ f1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5)) :=
          lt_mul_of_one_lt_right hms_pos h1
      _ = _ := by ring
  have hdef_m1 : sigma 1 m1 < 2 * m1 := by
    apply hdef_sub m1 (by rw [hn_eq]; dsimp only [m4, m3, m2]; exact ⟨q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩)
    rw [hn_eq]; dsimp only [m4, m3, m2]
    have h1 : 1 < q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) :=
      one_lt_mul_of_gt (by have := hq2_le; omega) (by positivity)
    calc m1 < m1 * (q2 ^ f2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5)) := lt_mul_of_one_lt_right hm1_pos h1
      _ = _ := by ring
  have hdef_m2 : sigma 1 m2 < 2 * m2 := by
    apply hdef_sub m2 (by rw [hn_eq]; dsimp only [m4, m3]; exact ⟨q3 ^ f3 * q4 ^ f4 * q5 ^ f5, by ring⟩)
    rw [hn_eq]; dsimp only [m4, m3]
    have h1 : 1 < q3 ^ f3 * (q4 ^ f4 * q5 ^ f5) :=
      one_lt_mul_of_gt (by have := hq3_le; omega) (by positivity)
    calc m2 < m2 * (q3 ^ f3 * (q4 ^ f4 * q5 ^ f5)) := lt_mul_of_one_lt_right hm2_pos h1
      _ = _ := by ring
  have hdef_m3 : sigma 1 m3 < 2 * m3 := by
    apply hdef_sub m3 (by rw [hn_eq]; dsimp only [m4]; exact ⟨q4 ^ f4 * q5 ^ f5, by ring⟩)
    rw [hn_eq]; dsimp only [m4]
    have h1 : 1 < q4 ^ f4 * q5 ^ f5 :=
      one_lt_mul_of_gt (by have := hq4_le; omega) (by positivity)
    calc m3 < m3 * (q4 ^ f4 * q5 ^ f5) := lt_mul_of_one_lt_right hm3_pos h1
      _ = _ := by ring
  have hdef_m4 : sigma 1 m4 < 2 * m4 := by
    apply hdef_sub m4 (by rw [hn_eq]; exact dvd_mul_right m4 _)
    rw [hn_eq]
    have : 1 < q5 ^ f5 := by have := hq5_le; omega
    exact lt_mul_of_one_lt_right hm4_pos this
  have hsol_tail : Sol Δ ms (sigma 1 ms) 53 [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
    refine ⟨hq1_lo, hq1p, hf1, fun _ => by rw [← hsig_m1]; exact hdef_m1,
      hq2_lo, hq2p, hf2, fun _ => by rw [← hsig_m1, ← hsig_m2]; exact hdef_m2,
      hq3_lo, hq3p, hf3, fun _ => by rw [← hsig_m1, ← hsig_m2, ← hsig_m3]; exact hdef_m3,
      hq4_lo, hq4p, hf4, fun _ => by rw [← hsig_m1, ← hsig_m2, ← hsig_m3, ← hsig_m4]; exact hdef_m4,
      hq5_lo, hq5p, hf5, fun h => absurd rfl h, ?_, ?_⟩
    · rw [← hsig_m1, ← hsig_m2, ← hsig_m3, ← hsig_m4, ← hn_eq]
      have : sigma 1 m4 * powerSum q5 f5 = sigma 1 n := by
        rw [hsig_m4, hsig_m3, hsig_m2, hsig_m1, hsig_ms, hsig_eq]
      rw [this]; dsimp only [Δ]; omega
    · dsimp only [NB]; rwa [← hn_eq]
  have hsol_all : SolSlots Δ slots9 1 1 53 5
      [(3, 8), (7, 1), (11, e11), (37, e37)]
      [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)] := by
    have hm : 1 * 3 ^ 8 * 7 ^ 1 * 11 ^ e11 * 37 ^ e37 = ms := by rw [← hms_eq] <;> ring
    have hs : 1 * powerSum 3 8 * powerSum 7 1 * powerSum 11 e11 * powerSum 37 e37 = sigma 1 ms := by
      rw [hsig_ms, hps3, hps7] <;> ring
    refine ⟨rfl, hp3p, le_rfl, fun _ => rfl, hdef_3,
      rfl, hp7p, le_rfl, fun _ => rfl, hdef_7,
      rfl, hp11p, he11_lo, (by intro h; cases h), hdef_11,
      rfl, hp37p, he37_lo, (by intro h; cases h), ?_,
      rfl, ?_, ?_⟩
    · rw [hm, hs]; exact hdef_ms
    · rw [hm, hs]; exact hdef_ms
    · rw [hm, hs]; exact hsol_tail
  exact chkSlots_sound Ds9_pos rfl le_rfl slots9 1 1
    (by intro sl hsl; simp only [slots9, List.mem_cons, List.mem_nil_iff, or_false] at hsl
        rcases hsl with rfl | rfl | rfl | rfl <;> decide)
    cert_ok Δ hDel_mem _ _ hsol_all

end OMA.E470T9

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R2_H4_R1.H2 :=
  OMA.E470T9.solve
