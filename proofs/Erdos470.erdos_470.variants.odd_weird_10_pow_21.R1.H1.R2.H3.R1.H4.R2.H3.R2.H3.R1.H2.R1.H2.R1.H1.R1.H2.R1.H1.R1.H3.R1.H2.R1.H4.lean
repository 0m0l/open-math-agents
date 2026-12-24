import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @nikcron

/-
For H4 of reduction #237841, let the excess be σ(n) - 2n. It suffices to
represent it as a sum of distinct proper divisors. Their complement sums to n.
The fixed divisor gives one interval of subset sums. Residues extend that
interval to arbitrary powers, even when the prime already divides the base.
Below the interval only 6, 18 and 30 can occur by congruence. We exclude
30 by testing necessary divisibility conditions at the last prime.

The power scans stop when even the least possible remaining factors violate
the size limit. The prime scans stop when the abundancy bound rules out
every larger choice. A scan cannot succeed at the recursion limit unless its
stopping condition has already been certified.
-/

namespace OddWeird37Square

open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5da03ba2ecf1413ca328f9c624a40cf4de80a49/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean#L8-L318 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5da03ba2ecf1413ca328f9c624a40cf4de80a49/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean#L319-L345 (via LTS Wiki)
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

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5da03ba2ecf1413ca328f9c624a40cf4de80a49/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean#L364-L372 (via LTS Wiki)
private lemma not_dvd_prime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    ¬ p ∣ q ^ e := by
  intro h
  exact hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h))

private lemma not_dvd_mul_iff {p a b : ℕ} (hp : p.Prime) :
    ¬ p ∣ a * b ↔ ¬ p ∣ a ∧ ¬ p ∣ b := by
  rw [hp.dvd_mul, not_or]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5da03ba2ecf1413ca328f9c624a40cf4de80a49/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean#L378-L383 (via LTS Wiki)
private lemma deficient_sigma_lt {d : ℕ} (hdef : d.Deficient) : sigma 1 d < 2 * d := by
  have hsum : ∑ x ∈ d.properDivisors, x < d := hdef
  have hdiv := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := d)
  rw [sigma_one_apply]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c5da03ba2ecf1413ca328f9c624a40cf4de80a49/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H3.R2.H3.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.R1.H1.lean#L393-L465 (via LTS Wiki)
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

private def base : ℕ := 157236495
private def reach : ℕ := 145324754
private def limit : ℕ := 10 ^ 21 - 1

-- The first eight divisors fill the middle interval. Each later divisor
-- translates that interval far enough to extend it without a gap.
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private lemma base_cover : Covered base.properDivisors 31 reach := by
  have h : checkDivSet [(3, 1), (5, 1), (13, 1), (19, 1), (31, 1), (37, 2)]
      base 8 31 145324785 = true := by decide +kernel
  exact checkDivSet_sound h

private lemma res13 : Residues base 13 25 :=
  checkResidues_sound (ds := [1, 3, 5, 15, 19]) (by decide +kernel)

private lemma res19 : Residues base 19 49 :=
  checkResidues_sound (ds := [1, 3, 5, 13, 15, 31]) (by decide +kernel)

private lemma res31 : Residues base 31 61 :=
  checkResidues_sound (ds := [1, 3, 5, 13, 15, 19, 37]) (by decide +kernel)

private lemma with_powers (a b c : ℕ) :
    Covered (base * (13 ^ a * 19 ^ b * 31 ^ c)).properDivisors 31
      (reach * (13 ^ a * 19 ^ b * 31 ^ c)) := by
  have h0 : 0 < base := by decide
  have h1 := cover_mul_pow h0 (by decide) res13 base_cover (by decide) a
  have hm : 0 < base * 13 ^ a := by positivity
  have ht : reach ≤ reach * 13 ^ a := Nat.le_mul_of_pos_right _ (by positivity)
  have hlo : 1100 ≤ reach := by decide
  have h2 := cover_mul_pow hm (by decide)
    (residues_mono (dvd_mul_right base _) hm res19) h1 (by omega) b
  have hm' : 0 < base * 13 ^ a * 19 ^ b := by positivity
  have ht' : reach * 13 ^ a ≤ reach * 13 ^ a * 19 ^ b :=
    Nat.le_mul_of_pos_right _ (by positivity)
  have h3 := cover_mul_pow hm' (by decide)
    (residues_mono ((dvd_mul_right base _).trans (dvd_mul_right _ _)) hm' res31) h2 (by omega) c
  simpa only [mul_assoc] using h3

-- A check on the remaining largest prime r. Write d = 2m - S.
-- At exponent one d divides S - 30. At any higher exponent r is forced
-- by deficiency at mr and abundance at the full product. Reducing the
-- equation modulo r² then eliminates all higher powers at once.
private def lastCheck (q m S : ℕ) : Bool :=
  let d := 2 * m - S
  let r := S / d + 1
  Nat.ble (2 * m) S ||
    (!Nat.beq ((S - 30) % d) 0 &&
      (Nat.ble r q || !Nat.beq ((S * (r + 1) - 30) % (r * r)) 0))

private def smallDiv (p : ℕ) : Bool :=
  [3, 5, 7, 11, 13, 17, 19].any fun v => Nat.beq (p % v) 0

private def scanOdd (stop test : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | k + 1, p => stop p || ((smallDiv p || test p) && scanOdd stop test k (p + 2))

private def checkQ (p m S : ℕ) : Bool :=
  scanOdd (fun q => Nat.ble (S * q ^ 2) (2 * m * (q - 1) ^ 2))
    (fun q => scanPowers 10 q m S (limit / (q + 2)) 1 (lastCheck q)) 250 (p + 2)

private def checkP (m S : ℕ) : Bool :=
  scanOdd (fun p => Nat.ble (S * p ^ 3) (2 * m * (p - 1) ^ 3))
    (fun p => scanPowers 10 p m S (limit / ((p + 2) * (p + 4))) 1 (checkQ p)) 40 39

private def verify : Bool :=
  let b := limit / (39 * 41 * 43)
  scanPowers 10 13 20535 33768 (b / (19 * 31)) 1 fun m S =>
    scanPowers 10 19 m S (b / 31) 1 fun m S =>
      scanPowers 10 31 m S b 1 checkP

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
private lemma verify_ok : verify = true := by decide +kernel

private lemma smallDiv_false {p : ℕ} (hp : p.Prime) (hl : 39 ≤ p) : smallDiv p = false := by
  unfold smallDiv
  rw [List.any_eq_false]
  intro v hv h
  have hdiv : v ∣ p := Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)
  have he := hp.eq_one_or_self_of_dvd v hdiv
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
  omega

private lemma scanOdd_sound {stop test : ℕ → Bool} {k a p : ℕ}
    (hp : p.Prime) (ho : Odd p) (ha : Odd a) (hlo : 39 ≤ a) (hle : a ≤ p)
    (hstop : ∀ t, 39 ≤ t → t ≤ p → stop t = false)
    (hc : scanOdd stop test k a = true) : test p = true := by
  induction k generalizing a with
  | zero => simp [scanOdd] at hc
  | succ k ih =>
    rw [scanOdd, hstop a hlo hle, Bool.false_or, Bool.and_eq_true] at hc
    rcases hle.eq_or_lt with rfl | hlt
    · simpa only [smallDiv_false hp hlo, Bool.false_or] using hc.1
    · obtain ⟨i, hi⟩ := ha
      obtain ⟨j, hj⟩ := ho
      exact ih ⟨i + 1, by omega⟩ (by omega) (by omega) hc.2

private lemma power_bound {p t : ℕ} (hp : p.Prime) (e : ℕ) (ht : 1 ≤ t) (htp : t ≤ p) :
    powerSum p e * (t - 1) ≤ p ^ e * t := by
  rw [← powerSum_eq_sigma hp]
  exact sigma_bound p e t hp ht htp

-- The abundancy of each remaining prime power is at most t / (t - 1).
private lemma cannot_stop {m S x y t k : ℕ} (ht : 39 ≤ t)
    (hxy : y * (t - 1) ^ k ≤ x * t ^ k) (hab : 2 * (m * x) < S * y) :
    Nat.ble (S * t ^ k) (2 * m * (t - 1) ^ k) = false := by
  apply Bool.eq_false_iff.mpr
  intro hble
  have hs := Nat.ble_eq.mp hble
  have hpos : 0 < (t - 1) ^ k := pow_pos (by omega) k
  apply (Nat.mul_lt_mul_of_pos_right hab hpos).not_ge
  calc S * y * (t - 1) ^ k = S * (y * (t - 1) ^ k) := by rw [mul_assoc]
    _ ≤ S * (x * t ^ k) := Nat.mul_le_mul_left _ hxy
    _ = S * t ^ k * x := by ac_rfl
    _ ≤ 2 * m * (t - 1) ^ k * x := Nat.mul_le_mul_right _ hs
    _ = 2 * (m * x) * (t - 1) ^ k := by ac_rfl

-- At the final prime, multiplicativity identifies S with the divisor sum of m.
private lemma last_sound {m S q r f : ℕ} (hr : r.Prime) (hq : 39 ≤ q) (hqr : q + 2 ≤ r)
    (hf : 0 < f) (hd : S < 2 * m) (hd' : 2 ≤ f → S * (r + 1) < 2 * (m * r))
    (hc : lastCheck q m S = true) :
    S * powerSum r f ≠ 2 * (m * r ^ f) + 30 := by
  intro he
  let d := 2 * m - S
  have hd0 : 0 < d := by unfold d; omega
  have hds : d + S = 2 * m := Nat.sub_add_cancel hd.le
  have hmul : r * d + S * r = 2 * (m * r) := by
    rw [mul_comm S r, ← mul_add, hds]; ring
  have hge : Nat.ble (2 * m) S = false :=
    Bool.eq_false_iff.mpr (fun h => hd.not_ge (Nat.ble_eq.mp h))
  unfold lastCheck at hc
  simp only [hge, Bool.false_or, Bool.and_eq_true] at hc
  rcases Nat.eq_or_lt_of_le hf with h | h
  · have hf1 : f = 1 := by omega
    rw [hf1, pow_one, show powerSum r 1 = r + 1 by simp [powerSum], mul_add, mul_one] at he
    have hm : (S - 30) % d = 0 := by
      rw [show S - 30 = r * d by omega, Nat.mul_mod_left]
    have hn := hc.1
    change (!Nat.beq ((S - 30) % d) 0) = true at hn
    simp [hm] at hn
  · have hlow := hd' h
    rw [mul_add, mul_one] at hlow
    have hlo : S / d < r := (Nat.div_lt_iff_lt_mul hd0).mpr (by omega)
    have hcut := cannot_stop (k := 1) (m := m) (S := S) (x := r ^ f)
      (y := powerSum r f) (t := r) (by omega)
      (by simpa only [pow_one] using power_bound hr f hr.one_lt.le le_rfl) (by omega)
    have hu : 2 * m * (r - 1) < S * r := by
      rw [pow_one, pow_one] at hcut
      exact lt_of_not_ge (fun hh => Bool.false_ne_true (hcut.symm.trans (Nat.ble_eq.mpr hh)))
    rw [Nat.mul_sub, mul_one, mul_assoc 2 m r] at hu
    have hr' : r = S / d + 1 := by
      have hh : r - 1 ≤ S / d := (Nat.le_div_iff_mul_le hd0).mpr (by
        rw [Nat.sub_mul, one_mul]; omega)
      omega
    obtain ⟨i, rfl⟩ : ∃ i, f = i + 2 := ⟨f - 2, by omega⟩
    have hmod : (S * (r + 1) - 30) % (r * r) = 0 := by
      apply Nat.mod_eq_zero_of_dvd
      have hsum : S * powerSum r (i + 2) =
          S * (r + 1) + r * r * (S * powerSum r i) := by
        rw [powerSum, powerSum]; ring
      have hpow : 2 * (m * r ^ (i + 2)) = r * r * (2 * (m * r ^ i)) := by
        rw [pow_add]; ring
      rw [hsum, hpow] at he
      refine ⟨2 * (m * r ^ i) - S * powerSum r i, ?_⟩
      rw [Nat.mul_sub]; omega
    have hn := hc.2
    change (Nat.ble (S / d + 1) q || !Nat.beq ((S * (S / d + 1 + 1) - 30) %
        ((S / d + 1) * (S / d + 1))) 0) = true at hn
    rw [← hr', hmod] at hn
    have hno : Nat.ble r q = false :=
      Bool.eq_false_iff.mpr (fun hh => by have := Nat.ble_eq.mp hh; omega)
    simp [hno] at hn

private lemma checkQ_sound {m S p q r e f : ℕ}
    (hp : 39 ≤ p) (hpo : Odd p) (hq : q.Prime) (hqo : Odd q)
    (hr : r.Prime) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r)
    (he : 0 < e) (hf : 0 < f) (hsize : m * q ^ e * r ^ f ≤ limit)
    (hab : 2 * (m * q ^ e * r ^ f) < S * powerSum q e * powerSum r f)
    (hc : checkQ p m S = true) :
    lastCheck q (m * q ^ e) (S * powerSum q e) = true := by
  have hr' : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hbound : m * q ^ e ≤ limit / (q + 2) :=
    (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul_left _ (hqr.trans hr')).trans hsize)
  apply scanPowers_sound hq.pos he hbound
    (fuel := 10) (check := lastCheck q)
  unfold checkQ at hc
  suffices hstop : ∀ t, 39 ≤ t → t ≤ q →
      Nat.ble (S * t ^ 2) (2 * m * (t - 1) ^ 2) = false by
    have checked := scanOdd_sound hq hqo (hpo.add_even (show Even (2 : ℕ) from ⟨1, rfl⟩))
      (by omega) hpq hstop hc
    exact checked
  intro t ht htq
  have h := bound_mul (power_bound hq e (by omega) htq)
    (power_bound hr f (by omega) (show t ≤ r by omega))
  rw [← pow_two, ← pow_two] at h
  exact cannot_stop ht h (by simpa only [mul_assoc] using hab)

private lemma checkP_sound {m S p q r d e f : ℕ}
    (hp : p.Prime) (hpo : Odd p) (hlo : 39 ≤ p) (hq : q.Prime)
    (hr : r.Prime) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hsize : m * p ^ d * q ^ e * r ^ f ≤ limit)
    (hab : 2 * (m * p ^ d * q ^ e * r ^ f) <
      S * powerSum p d * powerSum q e * powerSum r f)
    (hc : checkP m S = true) :
    checkQ p (m * p ^ d) (S * powerSum p d) = true := by
  have hq' : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hr' : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hbound : m * p ^ d ≤ limit / ((p + 2) * (p + 4)) := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hpq.trans hq')) (by omega)).trans hsize
  apply scanPowers_sound hp.pos hd hbound (fuel := 10) (check := checkQ p)
  unfold checkP at hc
  suffices hstop : ∀ t, 39 ≤ t → t ≤ p →
      Nat.ble (S * t ^ 3) (2 * m * (t - 1) ^ 3) = false by
    have checked := scanOdd_sound hp hpo (a := 39) ⟨19, rfl⟩ le_rfl hlo hstop hc
    exact checked
  intro t ht htp
  have h := bound_mul (bound_mul (power_bound hp d (by omega) htp)
    (power_bound hq e (by omega) (show t ≤ q by omega)))
    (power_bound hr f (by omega) (show t ≤ r by omega))
  rw [← pow_two, ← pow_two, ← pow_succ, ← pow_succ] at h
  exact cannot_stop ht h (by simpa only [mul_assoc] using hab)

private def fixedPart (a b c : ℕ) := 20535 * 13 ^ a * 19 ^ b * 31 ^ c
private def prefixSum (a b c : ℕ) :=
  33768 * powerSum 13 a * powerSum 19 b * powerSum 31 c

private lemma verify_sound {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsize : fixedPart a b c * (39 * 41 * 43) ≤ limit) (hv : verify = true) :
    checkP (fixedPart a b c) (prefixSum a b c) = true := by
  let bound := limit / (39 * 41 * 43)
  have hc' : 20535 * 13 ^ a * 19 ^ b * 31 ^ c ≤ bound :=
    (Nat.le_div_iff_mul_le (by decide)).mpr hsize
  have hb' : 20535 * 13 ^ a * 19 ^ b ≤ bound / 31 :=
    (Nat.le_div_iff_mul_le (by decide)).mpr
      ((Nat.mul_le_mul_left _ (Nat.le_self_pow hc.ne' 31)).trans hc')
  have ha' : 20535 * 13 ^ a ≤ bound / (19 * 31) := by
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    rw [← mul_assoc]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_self_pow hb.ne' 19))
      (Nat.le_self_pow hc.ne' 31)).trans hc'
  unfold verify at hv
  have h1 := scanPowers_sound (by decide) ha ha' hv
  have h2 := scanPowers_sound (by decide) hb hb' h1
  exact scanPowers_sound (by decide) hc hc' h2

private lemma fixed_factor {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    fixedPart a b c = base * (13 ^ (a - 1) * 19 ^ (b - 1) * 31 ^ (c - 1)) := by
  obtain ⟨i, rfl⟩ : ∃ i, a = i + 1 := ⟨a - 1, by omega⟩
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, c = k + 1 := ⟨c - 1, by omega⟩
  simp only [fixedPart, base, Nat.add_sub_cancel, pow_succ]
  ring

-- Use the size limit before each extension. The last step uses both earlier
-- primes, so even the largest possible r fits inside the available interval.
private lemma full_cover {a b c p q r d e f : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : 39 ≤ p) (hpq : p + 2 ≤ q) (hqr : q + 2 ≤ r)
    (hd : 0 < d) (he : 0 < e) (hf : 0 < f)
    (hpn : ¬ p ∣ fixedPart a b c) (hqn : ¬ q ∣ fixedPart a b c * p ^ d)
    (hrn : ¬ r ∣ fixedPart a b c * p ^ d * q ^ e)
    (hs : fixedPart a b c * p ^ d * q ^ e * r ^ f ≤ limit) :
    ∃ T, 2 * (fixedPart a b c * p ^ d * q ^ e * r ^ f) ≤ 3 * T ∧
      Covered (fixedPart a b c * p ^ d * q ^ e * r ^ f).properDivisors 31 T := by
  rw [fixed_factor ha hb hc] at hpn hqn hrn hs ⊢
  let X := 13 ^ (a - 1) * 19 ^ (b - 1) * 31 ^ (c - 1)
  have hX : 1 ≤ X := by change 0 < X; unfold X; positivity
  have hB : 0 < base := by decide
  have hT : 31 ≤ reach := by decide
  have hpd : p ≤ p ^ d := Nat.le_self_pow hd.ne' p
  have hqe : q ≤ q ^ e := Nat.le_self_pow he.ne' q
  have hrf : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hp0 : 0 < p := by omega
  have hq0 : 0 < q := by omega
  have hr0 : 0 < r := by omega
  have hs1 : base * X * p ^ 3 ≤ limit := by
    calc base * X * p ^ 3 = base * X * p * p * p := by ring
      _ ≤ base * X * p ^ d * q ^ e * r ^ f :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hpd) (by omega)) (by omega)
      _ ≤ limit := hs
  have hs2 : base * (X * p ^ d) * q ^ 2 ≤ limit := by
    calc base * (X * p ^ d) * q ^ 2 = base * X * p ^ d * q * q := by ring
      _ ≤ base * X * p ^ d * q ^ e * r ^ f :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hqe) (by omega)
      _ ≤ limit := hs
  have hs3 : base * (X * p ^ d * q ^ e) * r ^ 1 ≤ limit := by
    rw [pow_one, ← mul_assoc base, ← mul_assoc base]
    exact (Nat.mul_le_mul_left _ hrf).trans hs
  have hX1 : 39 ≤ X * p ^ d := by
    exact (hp.trans hpd).trans (Nat.le_mul_of_pos_left _ hX)
  have hX2 : 39 * 41 ≤ X * p ^ d * q ^ e := Nat.mul_le_mul hX1 (by omega)
  have h1 := step_bound_of_pow hX (by decide) hT (by decide) hs1 (by decide)
  have h2 := step_bound_of_pow hX1 (by decide) hT (by decide) hs2 (by decide)
  have h3 := step_bound_of_pow hX2 (by decide) hT (by decide) hs3 (by decide)
  rw [← mul_assoc reach] at h2
  rw [← mul_assoc reach, ← mul_assoc reach] at h3
  have cv := with_powers (a - 1) (b - 1) (c - 1)
  have cv1 := cover_mul_fresh_pow (Nat.mul_pos hB hX) hp0 (by decide) hpn cv h1 d
  have cv2 := cover_mul_fresh_pow (Nat.mul_pos (Nat.mul_pos hB hX) (pow_pos hp0 d))
    hq0 (by decide) hqn cv1 h2 e
  have cv3 := cover_mul_fresh_pow (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos hB hX) (pow_pos hp0 d)) (pow_pos hq0 e))
    hr0 (by decide) hrn cv2 h3 f
  refine ⟨_, ?_, cv3⟩
  simpa only [X, mul_assoc] using Nat.mul_le_mul_right (X * p ^ d * q ^ e * r ^ f)
    (show 2 * base ≤ 3 * reach by decide)

private lemma small_sum {n t : ℕ} (hn : 0 < n) (hb : base ∣ n) (ht : t = 6 ∨ t = 18) :
    ∃ s ⊆ n.properDivisors, ∑ i ∈ s, i = t := by
  obtain ⟨s, hs, he⟩ : ∃ s : Finset ℕ,
      (∀ i ∈ s, base % i = 0 ∧ i < base) ∧ ∑ i ∈ s, i = t := by
    rcases ht with rfl | rfl
    · exact ⟨{1, 5}, by decide⟩
    · exact ⟨{5, 13}, by decide⟩
  refine ⟨s, ?_, he⟩
  intro i hi
  obtain ⟨hd, hl⟩ := hs i hi
  exact Nat.mem_properDivisors.mpr
    ⟨(Nat.dvd_of_mod_eq_zero hd).trans hb, hl.trans_le (Nat.le_of_dvd hn hb)⟩

private lemma sigma_step {m p : ℕ} (hp : p.Prime) (hnd : ¬ p ∣ m) (e : ℕ) :
    sigma 1 (m * p ^ e) = sigma 1 m * powerSum p e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime ((hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e),
    powerSum_eq_sigma hp]

private lemma sigma_fixed (a b c : ℕ) : sigma 1 (fixedPart a b c) = prefixSum a b c := by
  have h0 : sigma 1 20535 = 33768 := by
    rw [show (20535 : ℕ) = 3 ^ 1 * 5 ^ 1 * 37 ^ 2 by decide]
    rw [sigma_step (m := 3 ^ 1 * 5 ^ 1) (p := 37) (by decide) (by decide),
      sigma_step (m := 3 ^ 1) (p := 5) (by decide) (by decide), powerSum_eq_sigma (p := 3) (by decide)]
    decide
  have ha : ¬ 19 ∣ 20535 * 13 ^ a :=
    (not_dvd_mul_iff (by decide : Nat.Prime 19)).mpr
      ⟨by decide, not_dvd_prime_pow_of_ne (by decide) (by decide) (by decide)⟩
  have hb : ¬ 31 ∣ 20535 * 13 ^ a * 19 ^ b := by
    rw [not_dvd_mul_iff (by decide : Nat.Prime 31), not_dvd_mul_iff (by decide : Nat.Prime 31)]
    exact ⟨⟨by decide, not_dvd_prime_pow_of_ne (by decide) (by decide) (by decide)⟩,
      not_dvd_prime_pow_of_ne (by decide) (by decide) (by decide)⟩
  unfold fixedPart prefixSum
  rw [sigma_step (by decide) hb, sigma_step (by decide) ha,
    sigma_step (m := 20535) (p := 13) (by decide) (by decide), h0]

private lemma fresh {t : ℕ} (ht : t.Prime) (h : 39 ≤ t) (a b c : ℕ) :
    ¬ t ∣ fixedPart a b c := by
  change ¬ t ∣ 3 ^ 1 * 5 ^ 1 * 37 ^ 2 * 13 ^ a * 19 ^ b * 31 ^ c
  simp only [not_dvd_mul_iff ht]
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
    exact not_dvd_prime_pow_of_ne ht (by decide) (by omega)

private lemma fixed_odd (a b c : ℕ) : Odd (fixedPart a b c) := by
  have h0 : Odd (20535 : ℕ) := ⟨10267, rfl⟩
  have h1 : Odd (13 : ℕ) := ⟨6, rfl⟩
  have h2 : Odd (19 : ℕ) := ⟨9, rfl⟩
  have h3 : Odd (31 : ℕ) := ⟨15, rfl⟩
  exact ((h0.mul h1.pow).mul h2.pow).mul h3.pow

private lemma bounds_at_last {m S r f : ℕ} (hm : 0 < m) (hr : r.Prime) (hr0 : 39 ≤ r)
    (hf : 0 < f) (hrn : ¬ r ∣ m) (hs : sigma 1 m = S)
    (hdef : ∀ k ∈ (m * r ^ f).properDivisors, k.Deficient) :
    S < 2 * m ∧ (2 ≤ f → S * (r + 1) < 2 * (m * r)) ∧
    3 * (S * powerSum r f) ≤ 8 * (m * r ^ f) := by
  have hr' : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
  have hd : S < 2 * m := by
    rw [← hs]
    apply deficient_sigma_lt (hdef m _)
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_mul_right _ _, by
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (show 1 < r ^ f by omega) hm⟩
  refine ⟨hd, ?_, ?_⟩
  · intro hf2
    have hlt : m * r < m * r ^ f := by
      have h := Nat.pow_lt_pow_right hr.one_lt (show 1 < f from hf2)
      rw [pow_one] at h
      exact Nat.mul_lt_mul_of_pos_left h hm
    have hmem : m * r ∈ (m * r ^ f).properDivisors := Nat.mem_properDivisors.mpr
      ⟨Nat.mul_dvd_mul_left m (dvd_pow_self r hf.ne'), hlt⟩
    have hd' := deficient_sigma_lt (hdef _ hmem)
    have hσ := sigma_step hr hrn 1
    rw [pow_one, hs, show powerSum r 1 = r + 1 by simp [powerSum]] at hσ
    rwa [hσ] at hd'
  · have hb : powerSum r f * 3 ≤ r ^ f * 4 :=
      power_bound hr f (t := 4) (by decide) (by omega)
    calc 3 * (S * powerSum r f) = S * (powerSum r f * 3) := by ac_rfl
      _ ≤ 2 * m * (r ^ f * 4) := Nat.mul_le_mul hd.le hb
      _ = 8 * (m * r ^ f) := by ring

-- Divisibility by 3 and oddness give 2n ≡ 6 (mod 12), whereas the
-- divisor sum contains the factor σ(3)σ(5) = 24.
private lemma finish {n T : ℕ} (hn : n.Weird) (hb : base ∣ n) (ho : Odd n)
    (hs : 24 ∣ sigma 1 n) (ht : 2 * n ≤ 3 * T)
    (hc : Covered n.properDivisors 31 T) (hu : 3 * sigma 1 n ≤ 8 * n)
    (hne : sigma 1 n ≠ 2 * n + 30) : False := by
  have ha : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    have h := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    have h' : n < ∑ i ∈ n.properDivisors, i := hn.1
    omega
  apply hn.2
  apply pp_of_sum hn.1
  by_cases h : 31 ≤ sigma 1 n - 2 * n
  · exact hc _ h (by omega)
  · have h3 : 3 ∣ n := dvd_trans (show 3 ∣ base by decide) hb
    obtain ⟨j, hj⟩ := ho
    exact small_sum hn.1.pos hb (by omega)

set_option maxHeartbeats 1000000 in
private lemma exclude {a b c p q r d e f : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hp : p.Prime) (hpo : Odd p) (hlo : 39 ≤ p) (hd : 0 < d)
    (hq : q.Prime) (hqo : Odd q) (hpq : p + 2 ≤ q) (he : 0 < e)
    (hr : r.Prime) (hro : Odd r) (hqr : q + 2 ≤ r) (hf : 0 < f)
    (hv : verify = true)
    (hsize : fixedPart a b c * p ^ d * q ^ e * r ^ f < 10 ^ 21)
    (hw : (fixedPart a b c * p ^ d * q ^ e * r ^ f).Weird)
    (hdef : ∀ k ∈ (fixedPart a b c * p ^ d * q ^ e * r ^ f).properDivisors, k.Deficient) :
    False := by
  have hpn := fresh hp hlo a b c
  have hqn : ¬ q ∣ fixedPart a b c * p ^ d :=
    (not_dvd_mul_iff hq).mpr ⟨fresh hq (by omega) a b c, not_dvd_prime_pow_of_ne hq hp (by omega)⟩
  have hrn : ¬ r ∣ fixedPart a b c * p ^ d * q ^ e :=
    (not_dvd_mul_iff hr).mpr ⟨(not_dvd_mul_iff hr).mpr
      ⟨fresh hr (by omega) a b c, not_dvd_prime_pow_of_ne hr hp (by omega)⟩,
      not_dvd_prime_pow_of_ne hr hq (by omega)⟩
  have hlim : fixedPart a b c * p ^ d * q ^ e * r ^ f ≤ limit := by unfold limit; omega
  obtain ⟨T, ht, hcv⟩ := full_cover ha hb hc hlo hpq hqr hd he hf hpn hqn hrn hlim
  have hb0 : base ∣ fixedPart a b c := by rw [fixed_factor ha hb hc]; exact dvd_mul_right _ _
  have hbN := (((hb0.mul_right (p ^ d)).mul_right (q ^ e)).mul_right (r ^ f))
  have ho : Odd (fixedPart a b c * p ^ d * q ^ e * r ^ f) :=
    (((fixed_odd a b c).mul hpo.pow).mul hqo.pow).mul hro.pow
  have hm : 0 < fixedPart a b c * p ^ d * q ^ e := by
    have := hp.pos
    have := hq.pos
    unfold fixedPart
    positivity
  have hs : sigma 1 (fixedPart a b c * p ^ d * q ^ e) =
      prefixSum a b c * powerSum p d * powerSum q e := by
    rw [sigma_step hq hqn, sigma_step hp hpn, sigma_fixed]
  have hsN := sigma_step hr hrn f
  rw [hs] at hsN
  obtain ⟨hdef1, hdef2, hub⟩ := bounds_at_last hm hr (by omega) hf hrn hs hdef
  apply finish hw hbN ho _ ht hcv (by rw [hsN]; exact hub)
  · rw [hsN]
    intro heq
    have hab : 2 * (fixedPart a b c * p ^ d * q ^ e * r ^ f) <
        prefixSum a b c * powerSum p d * powerSum q e * powerSum r f := by omega
    have hsmall : fixedPart a b c * (39 * 41 * 43) ≤ limit := by
      have hp' : p ≤ p ^ d := Nat.le_self_pow hd.ne' p
      have hq' : q ≤ q ^ e := Nat.le_self_pow he.ne' q
      have hr' : r ≤ r ^ f := Nat.le_self_pow hf.ne' r
      rw [← mul_assoc, ← mul_assoc]
      exact (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hlo.trans hp'))
        (by omega)) (by omega)).trans hlim
    have h0 := verify_sound ha hb hc hsmall hv
    have h1 := checkP_sound hp hpo hlo hq hr hpq hqr hd he hf hlim hab h0
    have h2 := checkQ_sound hlo hpo hq hqo hr hpq hqr he hf hlim hab h1
    exact last_sound hr (by omega) hqr hf hdef1 hdef2 h2 heq
  · rw [hsN]
    unfold prefixSum
    exact ((((((show 24 ∣ 33768 by decide).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _).mul_right _

end OddWeird37Square

open OddWeird37Square

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H3_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro xs ys ⟨hslots, htail, hlen⟩ _ n hn hw hd
  obtain ⟨⟨p3, e3⟩, _, h3, hs1, rfl⟩ := List.forall₂_cons_left_iff.mp hslots
  obtain ⟨⟨p5, e5⟩, _, h5, hs2, rfl⟩ := List.forall₂_cons_left_iff.mp hs1
  obtain ⟨⟨p13, a⟩, _, h13, hs3, rfl⟩ := List.forall₂_cons_left_iff.mp hs2
  obtain ⟨⟨p19, b⟩, _, h19, hs4, rfl⟩ := List.forall₂_cons_left_iff.mp hs3
  obtain ⟨⟨p31, c⟩, _, h31, hs5, rfl⟩ := List.forall₂_cons_left_iff.mp hs4
  obtain ⟨⟨p37, e37⟩, _, h37, hs6, rfl⟩ := List.forall₂_cons_left_iff.mp hs5
  obtain rfl := List.forall₂_nil_left_iff.mp hs6
  rcases ys with _ | ⟨⟨p, d⟩, _ | ⟨⟨q, e⟩, _ | ⟨⟨r, f⟩, _ | tail⟩⟩⟩ <;> simp at hlen
  obtain ⟨hlo, _, hp, hpo, hdp, hpq, _, hq, hqo, heq, hqr, _, hr, hro, hfr, _⟩ := htail
  dsimp only at h3 h5 h13 h19 h31 h37
  have he : n = fixedPart a b c * p ^ d * q ^ e * r ^ f := by
    simp only [n, fixedPart, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [← h3.2.1, ← h5.2.1, ← h13.2.1, ← h19.2.1, ← h31.2.1, ← h37.2.1,
      ← h3.2.2.2 rfl, ← h5.2.2.2 rfl, ← h37.2.2.2 rfl]
    ring
  rw [he] at hn hw hd
  exact exclude h13.2.2.1 h19.2.2.1 h31.2.2.1 hp hpo hlo hdp hq hqo hpq heq hr hro hqr hfr
    verify_ok hn hw hd
