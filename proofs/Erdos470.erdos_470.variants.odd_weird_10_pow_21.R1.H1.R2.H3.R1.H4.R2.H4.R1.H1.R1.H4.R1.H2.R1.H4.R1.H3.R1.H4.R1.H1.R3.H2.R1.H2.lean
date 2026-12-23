import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1
import Mathlib

namespace OMA.Erdos470S14T3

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

private def SmallCovered (m C : ℕ) (holes : List ℕ) : Prop :=
  ∀ x < C, x ∉ holes → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x

private def checkDivSet (specs : List (ℕ × ℕ)) (m prefLen C targetSum : ℕ) (holes : List ℕ) : Bool :=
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
  (List.range C).all (fun x => holes.any (· == x) || bits.testBit x) &&
  checkGreedy C Spref rest

private lemma checkDivSet_sound {specs : List (ℕ × ℕ)} {m prefLen C targetSum : ℕ} {holes : List ℕ}
    (hchk : checkDivSet specs m prefLen C targetSum holes = true) :
    Covered m.properDivisors C (targetSum - C) ∧ SmallCovered m C holes := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hsmall⟩, hgreedy⟩ := hchk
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
  have hsub_m : ds.toFinset ⊆ m.properDivisors := by
    intro d hd
    have h1 := hdvd d (List.mem_toFinset.mp hd)
    exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  refine ⟨fun x hlo hhi => ?_, fun x hx hnot => ?_⟩
  · obtain ⟨t, ht, hs⟩ := hcov_all x hlo hhi
    exact ⟨t, ht.trans hsub_m, hs⟩
  · have h1 := hsmall x (List.mem_range.mpr hx)
    simp only [Bool.or_eq_true] at h1
    rcases h1 with hmem | hbit
    · obtain ⟨y, hy, hyx⟩ := List.any_eq_true.mp hmem
      exact (hnot ((beq_iff_eq.mp hyx) ▸ hy)).elim
    · obtain ⟨t, ht, hs⟩ := subsetSum_of_testBit hnd_pref hbit
      have hpref_sub : pref.toFinset ⊆ ds.toFinset := by
        rw [← hfin_eq]; exact Finset.subset_union_left
      exact ⟨t, ht.trans (hpref_sub.trans hsub_m), hs⟩

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private lemma smallCovered_mono {m n C : ℕ} {holes : List ℕ} (hmn : m ∣ n) (hn : 0 < n)
    (h : SmallCovered m C holes) : SmallCovered n C holes := by
  intro x hx hnot
  obtain ⟨t, ht, hs⟩ := h x hx hnot
  exact ⟨t, ht.trans (properDivisors_mono hmn hn), hs⟩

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

private lemma residues_of_cover {C m p T : ℕ} (hp : 0 < p) (hnd : ¬ p ∣ m)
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

private lemma cover_mul {C m p A T : ℕ} (hm : 0 < m) (hp : 0 < p)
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

private lemma cover_mul_pow {C m p A T : ℕ} (hm : 0 < m) (hp : 0 < p)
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

private lemma cover_mul_fresh_pow {C m p T : ℕ} (hm : 0 < m) (hp : 0 < p) (hC : 1 ≤ C)
    (hnd : ¬ p ∣ m) (hcov : Covered m.properDivisors C T)
    (hstep : p * (C + 1) + C ≤ T + 2) (e : ℕ) :
    Covered (m * p ^ e).properDivisors C (T * p ^ e) := by
  rw [mul_add, mul_one] at hstep
  have h1 : 1 ≤ p * C := Nat.mul_pos hp hC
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

private lemma powerSum_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    powerSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    have hp1 : (p - 1) + 1 = p := by omega
    calc powerSum p (e + 1) * (p - 1) + 1
        = (1 + p * powerSum p e) * (p - 1) + 1 := rfl
      _ = p * (powerSum p e * (p - 1)) + ((p - 1) + 1) := by ring
      _ = p * (powerSum p e * (p - 1)) + p := by rw [hp1]
      _ = p * (powerSum p e * (p - 1) + 1) := by ring
      _ = p * p ^ (e + 1) := by rw [ih]
      _ = p ^ (e + 2) := by rw [← pow_succ']

private lemma powerSum_floor {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    powerSum p e * (b - 1) ≤ b * p ^ e := by
  have h1 : powerSum p e * (p - 1) < p * p ^ e := by
    have h := powerSum_mul_sub_add_one (by omega : 1 ≤ p) e
    rw [pow_succ'] at h; omega
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (powerSum p e * (b - 1)) * p < (b * p ^ e) * p := by
    calc (powerSum p e * (b - 1)) * p = powerSum p e * ((b - 1) * p) := by ring
      _ ≤ powerSum p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (powerSum p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (b * p ^ e) * p := by ring
  exact (Nat.lt_of_mul_lt_mul_right h3).le

private lemma powerSum_ratio_mono {p e0 e : ℕ} (h : e0 ≤ e) :
    powerSum p e0 * p ^ e ≤ powerSum p e * p ^ e0 := by
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [pow_succ, powerSum]
    have h1 : powerSum p e0 * (p ^ k * p) = (powerSum p e0 * p ^ k) * p := by ring
    have h2 : (1 + p * powerSum p k) * p ^ e0 = (powerSum p k * p ^ e0) * p + p ^ e0 := by ring
    rw [h1, h2]
    have := Nat.mul_le_mul_right p ih
    omega

private lemma bound_mul {s t a b c d n m : ℕ}
    (h₁ : s * a ≤ n * b) (h₂ : t * c ≤ m * d) :
    (s * t) * (a * c) ≤ (n * m) * (b * d) := by
  calc (s * t) * (a * c) = (s * a) * (t * c) := by ac_rfl
    _ ≤ (n * b) * (m * d) := Nat.mul_le_mul h₁ h₂
    _ = (n * m) * (b * d) := by ac_rfl

private lemma deficient_sigma {m : ℕ} (h : m.Deficient) : sigma 1 m < 2 * m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

private lemma abundant_sigma {m : ℕ} (h : m.Abundant) : 2 * m < sigma 1 m := by
  simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp h

private lemma le_pow_of_pos {p e : ℕ} (hp : 0 < p) (he : 1 ≤ e) : p ≤ p ^ e := by
  simpa only [pow_one] using Nat.pow_le_pow_right hp he

private lemma sigma_mul_pow {m p e : ℕ} (h : p.Coprime m) (hp : p.Prime) :
    sigma 1 (m * p ^ e) = sigma 1 m * powerSum p e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (h.pow_left e).symm, powerSum_eq_sigma hp]

private lemma coprime_mul_of_primes {p a b : ℕ} (ha : p.Coprime a) (hb : p.Coprime b) :
    p.Coprime (a * b) := ha.mul_right hb

private lemma coprime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime (q ^ e) := ((Nat.coprime_primes hp hq).mpr hne).pow_right e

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

private lemma excess_le_half_of_prime {n p : ℕ} (ha : n.Abundant)
    (hd : ∀ d ∈ n.properDivisors, d.Deficient)
    (hp : p.Prime) (hp5 : 5 ≤ p) (hpdvd : p ∣ n) :
    2 * (sigma 1 n - 2 * n) ≤ n := by
  let k := n.factorization p
  let u := ordCompl[p] n
  let v := p ^ (k - 1) * u
  have hn : p ^ k * u = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have hk : 1 ≤ k := hp.factorization_pos_of_dvd ha.pos.ne' hpdvd
  have hu : 0 < u := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h, mul_zero] at hn
    exact ha.pos.ne' hn.symm
  have hk1 : k - 1 + 1 = k := by omega
  have hv : p * v = n := by
    calc p * v = p ^ ((k - 1) + 1) * u := by dsimp [v]; rw [pow_succ']; ring
      _ = n := by rw [hk1, hn]
  have hvpos : 0 < v := Nat.mul_pos (pow_pos hp.pos _) hu
  have hvlt : v < n := by
    have h5v : 5 * v ≤ p * v := Nat.mul_le_mul_right v hp5
    omega
  have hvdef : sigma 1 v < 2 * v := deficient_sigma (hd v (Nat.mem_properDivisors.mpr
    ⟨⟨p, by rw [← hv, mul_comm]⟩, hvlt⟩))
  have hcop := Nat.coprime_ordCompl hp ha.pos.ne'
  have hsig (e : ℕ) : sigma 1 (p ^ e * u) = powerSum p e * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e), powerSum_eq_sigma hp]
  have hsn := (congrArg (sigma 1) hn).symm.trans (hsig k)
  have hsv : sigma 1 v = powerSum p (k - 1) * sigma 1 u := hsig (k - 1)
  have hrec : powerSum p k = 1 + p * powerSum p (k - 1) := by
    rw [← hk1]; simp only [powerSum, Nat.add_sub_cancel]
  have hsplit : sigma 1 n = sigma 1 u + p * sigma 1 v := by rw [hsn, hsv, hrec]; ring
  have hpw : p ≤ p ^ k := le_pow_of_pos hp.pos hk
  have hNu : p * u ≤ n := hn ▸ Nat.mul_le_mul_right u hpw
  have h5u : 5 * u ≤ n := (Nat.mul_le_mul_right u hp5).trans hNu
  have hult : u < n := by omega
  have hudef := deficient_sigma (hd u (Nat.mem_properDivisors.mpr ⟨⟨p ^ k, by rw [← hn, mul_comm]⟩,
    hult⟩))
  have hpsv : p * sigma 1 v ≤ 2 * n := by
    have h1 := Nat.mul_le_mul_left p hvdef.le
    calc p * sigma 1 v ≤ p * (2 * v) := h1
      _ = 2 * (p * v) := by ring
      _ = 2 * n := by rw [hv]
  omega

private def limit : ℕ := 10 ^ 21 - 1

private def checkPowers (p baseSum bound : ℕ) (check : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, m, _ => decide (bound < m)
  | fuel + 1, m, S =>
    if bound < m then true
    else check m S && checkPowers p baseSum bound check fuel (m * p) (S * p + baseSum)

private def scanPowers (p m S bound first : ℕ) (check : ℕ → ℕ → Bool) : Bool :=
  checkPowers p S bound check 45 (m * p ^ first) (S * powerSum p first)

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

private lemma scanPowers_sound {p m S bound first e : ℕ} {check : ℕ → ℕ → Bool}
    (hp : 0 < p) (hfirst : first ≤ e) (hsize : m * p ^ e ≤ bound)
    (h : scanPowers p m S bound first check = true) :
    check (m * p ^ e) (S * powerSum p e) = true :=
  checkPowers_sound hp hfirst hsize h

private def checkOddsTree (limA : ℕ) (check : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, 0, _ => true
  | first, 1, _ => if limA < first * first then true else check first
  | _, _, 0 => false
  | first, count, depth + 1 =>
    if limA < first * first then true
    else
      let half := count / 2
      checkOddsTree limA check first half depth &&
        checkOddsTree limA check (first + 2 * half) (count - half) depth

private lemma checkOddsTree_sound {limA : ℕ} {check : ℕ → Bool} :
    ∀ {depth first count i : ℕ},
      checkOddsTree limA check first count depth = true →
      i < count → (first + 2 * i) * (first + 2 * i) ≤ limA →
      check (first + 2 * i) = true
  | _, first, 0, i, _, hi, _ => by omega
  | _, first, 1, i, h, hi, hsq => by
    have hi0 : i = 0 := by omega
    subst hi0
    simp only [Nat.mul_zero, Nat.add_zero] at hsq ⊢
    simpa only [checkOddsTree, if_neg hsq.not_gt] using h
  | 0, _, _ + 2, _, h, _, _ => by simp [checkOddsTree] at h
  | depth + 1, first, count + 2, i, h, hi, hsq => by
    have hfirst : first * first ≤ limA :=
      (Nat.mul_le_mul (by omega) (by omega)).trans hsq
    simp only [checkOddsTree, if_neg hfirst.not_gt, Bool.and_eq_true] at h
    set half := (count + 2) / 2
    by_cases hlt : i < half
    · exact checkOddsTree_sound h.1 hlt hsq
    · have h1 := checkOddsTree_sound h.2 (i := i - half) (by omega) (by
        rw [show first + 2 * half + 2 * (i - half) = first + 2 * i by omega]; exact hsq)
      rwa [show first + 2 * half + 2 * (i - half) = first + 2 * i by omega] at h1

private def admissible (p : ℕ) : Bool :=
  (p % 2 == 1) && (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) &&
  (p % 11 != 0) && (p % 13 != 0) &&
  (decide (p ≤ 17) || p % 17 != 0) && (decide (p ≤ 19) || p % 19 != 0) &&
  (decide (p ≤ 23) || p % 23 != 0) && (decide (p ≤ 29) || p % 29 != 0) &&
  (decide (p ≤ 31) || p % 31 != 0) && (decide (p ≤ 37) || p % 37 != 0) &&
  (decide (p ≤ 41) || p % 41 != 0) && (decide (p ≤ 43) || p % 43 != 0) &&
  (decide (p ≤ 47) || p % 47 != 0) && (decide (p ≤ 53) || p % 53 != 0) &&
  (decide (p ≤ 59) || p % 59 != 0) && (decide (p ≤ 61) || p % 61 != 0) &&
  (decide (p ≤ 67) || p % 67 != 0) && (decide (p ≤ 71) || p % 71 != 0) &&
  (decide (p ≤ 73) || p % 73 != 0) && (decide (p ≤ 79) || p % 79 != 0) &&
  (decide (p ≤ 83) || p % 83 != 0) && (decide (p ≤ 89) || p % 89 != 0) &&
  (decide (p ≤ 97) || p % 97 != 0)

private lemma admissible_prime {p : ℕ} (hp : p.Prime) (hp13 : 13 < p) :
    admissible p = true := by
  have hmod (k : ℕ) (hk : 2 ≤ k) (hkp : k < p) : p % k ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have hor (k : ℕ) (hk : 2 ≤ k) : (decide (p ≤ k) || (p % k != 0)) = true := by
    by_cases hle : p ≤ k
    · simp [hle]
    · simp [hmod k hk (by omega)]
  have h2 := hmod 2 (by decide) (by omega)
  have h3 := hmod 3 (by decide) (by omega)
  have h5 := hmod 5 (by decide) (by omega)
  have h7 := hmod 7 (by decide) (by omega)
  have h11 := hmod 11 (by decide) (by omega)
  have h13 := hmod 13 (by decide) (by omega)
  simp only [admissible, hor 17 (by decide), hor 19 (by decide), hor 23 (by decide),
    hor 29 (by decide), hor 31 (by decide), hor 37 (by decide), hor 41 (by decide),
    hor 43 (by decide), hor 47 (by decide), hor 53 (by decide), hor 59 (by decide),
    hor 61 (by decide), hor 67 (by decide), hor 71 (by decide), hor 73 (by decide),
    hor 79 (by decide), hor 83 (by decide), hor 89 (by decide), hor 97 (by decide),
    Bool.and_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨by omega, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range 40).all (fun d => decide (d < 2) || decide (n ≤ d) || (n % d != 0))

private lemma isPrimeFast_of_prime {n : ℕ} (hp : n.Prime) : isPrimeFast n = true := by
  simp only [isPrimeFast, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  refine ⟨hp.two_le, fun d _ => ?_⟩
  by_cases hd2 : d < 2
  · exact Or.inl (Or.inl hd2)
  · by_cases hdn : n ≤ d
    · exact Or.inl (Or.inr hdn)
    · refine Or.inr fun hmod => ?_
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with h | h <;> omega

private def GoodExcess (C : ℕ) (holes : List ℕ) (E : ℕ) : Prop :=
  C ≤ E ∨ E ∉ holes

private def wideExcess (C : ℕ) (holes : List ℕ) (m S : ℕ) : Bool :=
  decide (S ≤ 2 * m) || decide (2 * m + C ≤ S) || !(holes.any (· == S - 2 * m))

private def fastGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | _ + 1, a, 0 => a
  | fuel + 1, a, b + 1 => fastGcd fuel (b + 1) (a % (b + 1))

private lemma fastGcd_dvd : ∀ {fuel a b : ℕ}, fastGcd fuel a b ∣ a ∧ fastGcd fuel a b ∣ b
  | 0, _, _ => ⟨one_dvd _, one_dvd _⟩
  | _ + 1, _, 0 => ⟨dvd_refl _, dvd_zero _⟩
  | fuel + 1, a, b + 1 => by
    obtain ⟨hb, hmod⟩ := fastGcd_dvd (fuel := fuel) (a := b + 1) (b := a % (b + 1))
    refine ⟨?_, hb⟩
    have h : fastGcd fuel (b + 1) (a % (b + 1)) ∣ (b + 1) * (a / (b + 1)) + a % (b + 1) :=
      dvd_add (dvd_mul_of_dvd_left hb _) hmod
    rw [Nat.div_add_mod] at h
    exact h

private def fastKill (holes : List ℕ) (A S : ℕ) : Bool :=
  if S % 3 == 0 && A % 3 == 0 && holes.all (fun h => h % 3 != 0) then true
  else if S % 5 == 0 && A % 5 == 0 && holes.all (fun h => h % 5 != 0) then true
  else
    let g := fastGcd 115 S (2 * A)
    holes.all (fun h => h % g != 0)

private lemma goodExcess_of_dvd {C g A S x y : ℕ} {holes : List ℕ}
    (hgS : g ∣ S) (hgA : g ∣ 2 * A) (hh : holes.all (fun h => h % g != 0) = true) :
    GoodExcess C holes (S * y - 2 * (A * x)) := by
  apply Or.inr
  intro hmem
  simp only [List.all_eq_true, bne_iff_ne] at hh
  have hne := hh _ hmem
  have h1 : g ∣ S * y := dvd_mul_of_dvd_left hgS y
  have h2 : g ∣ 2 * (A * x) := by rw [← mul_assoc]; exact dvd_mul_of_dvd_left hgA x
  exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub h1 h2))

private lemma goodExcess_of_fastKill {C : ℕ} {holes : List ℕ} {A S x y : ℕ}
    (h : fastKill holes A S = true) :
    GoodExcess C holes (S * y - 2 * (A * x)) := by
  unfold fastKill at h
  split_ifs at h with h3 h5
  · simp only [Bool.and_eq_true, beq_iff_eq] at h3
    exact goodExcess_of_dvd (Nat.dvd_of_mod_eq_zero h3.1.1)
      (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h3.1.2) 2) h3.2
  · simp only [Bool.and_eq_true, beq_iff_eq] at h5
    exact goodExcess_of_dvd (Nat.dvd_of_mod_eq_zero h5.1.1)
      (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h5.1.2) 2) h5.2
  · obtain ⟨hgS, hgA⟩ := fastGcd_dvd (fuel := 115) (a := S) (b := 2 * A)
    exact goodExcess_of_dvd hgS hgA h

private lemma goodExcess_of_wideExcess {C : ℕ} {holes : List ℕ} {m S : ℕ}
    (h : wideExcess C holes m S = true) (hab : 2 * m < S) :
    GoodExcess C holes (S - 2 * m) := by
  simp only [wideExcess, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
  rcases h with (hle | hC) | hnot
  · omega
  · exact Or.inl (by omega)
  · apply Or.inr
    intro hmem
    have htrue : holes.any (· == S - 2 * m) = true :=
      List.any_eq_true.mpr ⟨S - 2 * m, hmem, beq_self_eq_true _⟩
    rw [htrue] at hnot
    exact Bool.noConfusion hnot

private lemma sum_of_goodExcess {n C T E : ℕ} {holes : List ℕ}
    (hET : E ≤ T) (hcov : Covered n.properDivisors C T)
    (hsmall : SmallCovered n C holes) (hgood : GoodExcess C holes E) :
    ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = E := by
  by_cases hC : C ≤ E
  · exact hcov E hC hET
  · rcases hgood with h | hnot
    · omega
    · exact hsmall E (by omega) hnot

private lemma one_prime_bound {B S p e : ℕ} (hp : 2 ≤ p) (hd : S < 2 * B)
    (hab : 2 * (B * p ^ e) < S * powerSum p e) : (2 * B - S) * (p - 1) < S := by
  have hpred : 0 < p - 1 := by omega
  have h : (2 * B) * (p - 1) < S * p := by
    apply Nat.lt_of_mul_lt_mul_right (a := p ^ e)
    calc (2 * B) * (p - 1) * p ^ e = (2 * (B * p ^ e)) * (p - 1) := by ring
      _ < (S * powerSum p e) * (p - 1) := Nat.mul_lt_mul_of_pos_right hab hpred
      _ = S * (powerSum p e * (p - 1)) := by ring
      _ ≤ S * (p * p ^ e) := Nat.mul_le_mul_left _ (powerSum_floor hp le_rfl _)
      _ = S * p * p ^ e := by ring
  have hp' : p - 1 + 1 = p := by omega
  have hs : S * (p - 1) + S = S * p := by
    calc _ = S * (p - 1 + 1) := by ring
      _ = _ := by rw [hp']
  have hfull : (2 * B - S) * (p - 1) + S * (p - 1) = (2 * B) * (p - 1) := by
    rw [← add_mul, Nat.sub_add_cancel hd.le]
  omega

private lemma two_prime_sq_bound {A S r s f g : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hd : S < 2 * A) (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    (2 * A - S) * (r - 1) ^ 2 < S * (2 * r - 1) := by
  have hpred : 0 < r - 1 := by omega
  have hmul := Nat.mul_le_mul (powerSum_floor hr le_rfl f) (powerSum_floor hr hrs g)
  have h : (2 * A) * (r - 1) ^ 2 < S * r ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := r ^ f * s ^ g)
    calc (2 * A) * (r - 1) ^ 2 * (r ^ f * s ^ g) = 2 * (A * r ^ f * s ^ g) * (r - 1) ^ 2 := by ring
      _ < (S * powerSum r f * powerSum s g) * (r - 1) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right hab (pow_pos hpred _)
      _ = S * ((powerSum r f * (r - 1)) * (powerSum s g * (r - 1))) := by ring
      _ ≤ S * ((r * r ^ f) * (r * s ^ g)) := Nat.mul_le_mul_left _ hmul
      _ = S * r ^ 2 * (r ^ f * s ^ g) := by ring
  have hr' : r ^ 2 = (r - 1) ^ 2 + (2 * r - 1) := by
    let t := r - 1
    have hrt : r = t + 1 := by omega
    have h2r : 2 * r - 1 = 2 * t + 1 := by omega
    rw [h2r, hrt]; simp only [Nat.add_sub_cancel]; ring
  have hfull : (2 * A - S) * (r - 1) ^ 2 + S * (r - 1) ^ 2 = (2 * A) * (r - 1) ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel hd.le]
  rw [hr', mul_add] at h
  omega

private lemma two_prime_bound_tight {A S r s f g : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s)
    (hd : S < 2 * A) (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    (2 * A - S) * (r - 2) < 2 * S := by
  have h' := two_prime_sq_bound (by omega : 2 ≤ r) hrs hd hab
  have hpoly : (2 * r - 1) * (r - 2) ≤ 2 * (r - 1) ^ 2 := by
    set t := r - 2
    have hr1 : r - 1 = t + 1 := by omega
    have h2r : 2 * r - 1 = 2 * t + 3 := by omega
    rw [hr1, h2r]
    have heq : (2 * t + 3) * t + (t + 2) = 2 * (t + 1) ^ 2 := by ring
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := (r - 1) ^ 2)
  calc (2 * A - S) * (r - 2) * (r - 1) ^ 2 = (2 * A - S) * (r - 1) ^ 2 * (r - 2) := by ring
    _ < S * (2 * r - 1) * (r - 2) := Nat.mul_lt_mul_of_pos_right h' (by omega)
    _ = S * ((2 * r - 1) * (r - 2)) := by ring
    _ ≤ S * (2 * (r - 1) ^ 2) := Nat.mul_le_mul_left _ hpoly
    _ = 2 * S * (r - 1) ^ 2 := by ring

private lemma two_prime_abundancy_ceil {A S q r s f g : ℕ}
    (hq : 1 ≤ q) (hqr : q + 2 ≤ r) (hrs : r + 2 ≤ s)
    (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    2 * A * (q + 1) * (q + 3) < S * (q + 2) * (q + 4) := by
  have hrfloor : powerSum r f * (q + 1) ≤ (q + 2) * r ^ f := by
    have h := powerSum_floor (b := q + 2) (by omega) hqr f
    rwa [show q + 2 - 1 = q + 1 by omega] at h
  have hsfloor : powerSum s g * (q + 3) ≤ (q + 4) * s ^ g := by
    have h := powerSum_floor (b := q + 4) (by omega) (by omega : q + 4 ≤ s) g
    rwa [show q + 4 - 1 = q + 3 by omega] at h
  have hmul := Nat.mul_le_mul hrfloor hsfloor
  apply Nat.lt_of_mul_lt_mul_right (a := r ^ f * s ^ g)
  calc 2 * A * (q + 1) * (q + 3) * (r ^ f * s ^ g) =
        2 * (A * r ^ f * s ^ g) * ((q + 1) * (q + 3)) := by ring
    _ < (S * powerSum r f * powerSum s g) * ((q + 1) * (q + 3)) :=
        Nat.mul_lt_mul_of_pos_right hab (Nat.mul_pos (by omega) (by omega))
    _ = S * ((powerSum r f * (q + 1)) * (powerSum s g * (q + 3))) := by ring
    _ ≤ S * (((q + 2) * r ^ f) * ((q + 4) * s ^ g)) := Nat.mul_le_mul_left _ hmul
    _ = S * (q + 2) * (q + 4) * (r ^ f * s ^ g) := by ring

private lemma first_prime_deficit {A S p : ℕ} (hd : S < 2 * A)
    (h : S * (p + 1) < 2 * (A * p)) : S < (2 * A - S) * p := by
  have hp : (2 * A - S) * p + S * p = 2 * (A * p) := by
    rw [← add_mul, Nat.sub_add_cancel hd.le, mul_assoc]
  rw [mul_add, mul_one] at h
  omega

private lemma div_eq_of_lower_upper {S D k : ℕ} (hD : 0 < D)
    (hlo : k * D ≤ S) (hhi : S < (k + 1) * D) : S / D = k :=
  le_antisymm (Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hD).mpr hhi))
    ((Nat.le_div_iff_mul_le hD).mpr hlo)

private lemma pow_le_of_step {m q k M B : ℕ} (hprod : m * q ^ k < 10 ^ 21)
    (hm : M ≤ m) (hbig : 10 ^ 21 ≤ M * (B + 1) ^ k) : q ≤ B := by
  by_contra h
  have hge : B + 1 ≤ q := by omega
  have h1 : M * (B + 1) ^ k ≤ m * q ^ k := Nat.mul_le_mul hm (Nat.pow_le_pow_left hge k)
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
      have h1 := powerSum_floor (b := cutoff) h2 hc y.2
      rwa [mul_comm cutoff] at h1
    have hrest_valid : TailValid (cutoff + 2) ys := by
      cases ys with
      | nil => trivial
      | cons z zs =>
        simp only [TailValid, List.foldr_cons] at hrest ⊢
        exact ⟨by omega, hrest.2⟩
    exact bound_mul hb1 (tailSigma_bound (by omega) hrest_valid)

private def checkOddsWhile (m S kr : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => false
  | q, fuel + 1 =>
    if limit < m * oddProd q kr || S * oddProd q kr ≤ 2 * m * oddSubProd q kr then true
    else if check q then checkOddsWhile m S kr check (q + 2) fuel else false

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
      decide_false, Bool.or_false, Bool.false_eq_true, if_false] at h
    cases hc : check q0 with
    | false => simp [hc] at h
    | true =>
      rw [if_pos hc] at h
      rcases hq0.eq_or_lt with rfl | hlt
      · exact hc
      · exact ih h (by omega) (by omega) (by omega)

private structure TailFacts (qlast A S r s f g : ℕ) : Prop where
  qLarge : 13 ≤ qlast
  rPrime : r.Prime
  sPrime : s.Prime
  qr : qlast + 2 ≤ r
  rs : r + 2 ≤ s
  fpos : 1 ≤ f
  gpos : 1 ≤ g
  size : A * r ^ f * s ^ g ≤ limit
  deficientA : S < 2 * A
  deficientAr : S * (r + 1) < 2 * (A * r)
  deficientB : S * powerSum r f < 2 * (A * r ^ f)
  deficientBs : 1 < g → (S * powerSum r f) * (s + 1) < 2 * (A * r ^ f * s)
  abundant : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g

private lemma TailFacts.r_le_pow {q A S r s f g : ℕ} (h : TailFacts q A S r s f g) : r ≤ r ^ f :=
  le_pow_of_pos h.rPrime.pos h.fpos

private lemma TailFacts.s_le_pow {q A S r s f g : ℕ} (h : TailFacts q A S r s f g) : s ≤ s ^ g :=
  le_pow_of_pos h.sPrime.pos h.gpos

private lemma TailFacts.prefix_size {q A S r s f g k : ℕ}
    (h : TailFacts q A S r s f g) (hkr : k ≤ r) :
    A * (k * k) ≤ limit := by
  exact (Nat.mul_le_mul_left A (Nat.mul_le_mul (hkr.trans h.r_le_pow)
    ((hkr.trans (by have := h.rs; omega : r ≤ s)).trans h.s_le_pow))).trans
      (by simpa only [mul_assoc] using h.size)

private lemma TailFacts.six_size {q A S r s f g : ℕ} (h : TailFacts q A S r s f g) :
    A * r ^ f ≤ limit / (r + 2) :=
  (Nat.le_div_iff_mul_le (by omega)).mpr
    ((Nat.mul_le_mul_left _ (h.rs.trans h.s_le_pow)).trans h.size)

private def checkLastOnly (C : ℕ) (holes : List ℕ) (r B S : ℕ) : Bool :=
  if 2 * B ≤ S then true
  else if fastKill holes B S then true
  else
    let D := 2 * B - S
    let k := S / D
    decide (C ≤ D) &&
    (if r + 2 ≤ k ∧ admissible k = true ∧ B * k ≤ limit then
      wideExcess C holes (B * k) (S * (k + 1)) else true) &&
    (if r + 2 ≤ k + 1 ∧ admissible (k + 1) = true then
      scanPowers (k + 1) B S limit 2 (wideExcess C holes) else true)

private lemma checkLastOnly_sound {C r B S s g : ℕ} {holes : List ℕ}
    (h : checkLastOnly C holes r B S = true)
    (hrs : r + 2 ≤ s) (hs : s.Prime) (hsAdm : admissible s = true)
    (hg : 1 ≤ g) (hd : S < 2 * B)
    (hsize : B * s ^ g ≤ limit) (hab : 2 * (B * s ^ g) < S * powerSum s g)
    (hfirst : 1 < g → S * (s + 1) < 2 * (B * s)) :
    GoodExcess C holes (S * powerSum s g - 2 * (B * s ^ g)) := by
  have hS : ¬ 2 * B ≤ S := Nat.not_le.mpr hd
  dsimp only [checkLastOnly] at h
  rw [if_neg hS] at h
  by_cases hkill : fastKill holes B S = true
  · exact goodExcess_of_fastKill hkill
  rw [if_neg hkill] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hCD, h1⟩, h2⟩ := h
  have hDpos : 0 < 2 * B - S := by omega
  by_cases hg1 : g = 1
  · subst g
    simp only [pow_one] at hsize hab ⊢
    rw [show powerSum s 1 = s + 1 by simp [powerSum, Nat.add_comm]] at hab ⊢
    by_cases hCE : C ≤ S * (s + 1) - 2 * (B * s)
    · exact Or.inl hCE
    have hsplit : 2 * (B * s) = (2 * B - S) * s + S * s := by
      rw [← add_mul, Nat.sub_add_cancel hd.le]; ring
    have hsum : S * (s + 1) = S * s + S := by ring
    have hnext : (s + 1) * (2 * B - S) = (2 * B - S) * s + (2 * B - S) := by ring
    have hk : S / (2 * B - S) = s := div_eq_of_lower_upper hDpos
      (by rw [mul_comm]; omega) (by rw [hnext]; omega)
    rw [hk, if_pos ⟨hrs, hsAdm, hsize⟩] at h1
    exact goodExcess_of_wideExcess h1 hab
  · have hb := one_prime_bound hs.two_le hd hab
    have hl := first_prime_deficit hd (hfirst (by omega : 1 < g))
    have hk : S / (2 * B - S) = s - 1 := div_eq_of_lower_upper hDpos
      (by rw [mul_comm]; exact hb.le)
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s), mul_comm])
    rw [hk, Nat.sub_add_cancel (by omega : 1 ≤ s)] at h2
    rw [if_pos ⟨hrs, hsAdm⟩] at h2
    have hh := scanPowers_sound hs.pos (by omega : 2 ≤ g) hsize h2
    exact goodExcess_of_wideExcess hh hab

private def fastSqrtAux (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel + 1, lo, hi =>
    let mid := (lo + hi) / 2
    if n < mid * mid then fastSqrtAux n fuel lo mid
    else fastSqrtAux n fuel mid hi

private lemma fastSqrtAux_ge {n : ℕ} : ∀ {fuel lo hi q : ℕ},
    q ≤ hi → q * q ≤ n → q ≤ fastSqrtAux n fuel lo hi
  | 0, _, _, _, hq, _ => hq
  | fuel + 1, lo, hi, q, hq, hsq => by
    simp only [fastSqrtAux]
    split_ifs with hlt
    · have hmid : q ≤ (lo + hi) / 2 := by
        by_contra! hgt
        have hmul : ((lo + hi) / 2) * ((lo + hi) / 2) ≤ q * q :=
          Nat.mul_le_mul (le_of_lt hgt) (le_of_lt hgt)
        omega
      exact fastSqrtAux_ge hmid hsq
    · exact fastSqrtAux_ge hq hsq

private def fastSqrtHi (n hi1 : ℕ) : ℕ :=
  if n < 33554432 * 33554432 ∧ n < hi1 * hi1 then
    fastSqrtAux n 25 0 (min hi1 33554432)
  else hi1

private lemma le_fastSqrtHi {n hi1 q : ℕ} (hq_hi1 : q ≤ hi1) (hq_sq : q * q ≤ n) :
    q ≤ fastSqrtHi n hi1 := by
  unfold fastSqrtHi
  split_ifs with hlt
  · have hcap : q ≤ 33554432 := by
      by_contra! hgt
      have hmul : 33554432 * 33554432 ≤ q * q :=
        Nat.mul_le_mul (le_of_lt hgt) (le_of_lt hgt)
      omega
    exact fastSqrtAux_ge (le_min hq_hi1 hcap) hq_sq
  · exact hq_hi1

private def checkGoodPrefix (C : ℕ) (holes : List ℕ) (qlast A S : ℕ) : Bool :=
  if 2 * A ≤ S then true
  else if fastKill holes A S then true
  else if S * (qlast + 2) * (qlast + 4) ≤ 2 * A * (qlast + 1) * (qlast + 3) then true
  else
    let D := 2 * A - S
    let near := S / D + 1
    let limA := limit / A
    let hi1 := 2 * S / D + 2
    let hi := fastSqrtHi limA hi1
    let lo0 := max (qlast + 2) near
    let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
    if hi < lo then true
    else
      checkOddsTree limA (fun r => if admissible r then
        scanPowers r A S (limit / (r + 2)) 1 (checkLastOnly C holes r) else true)
        lo ((hi - lo) / 2 + 1) 20

private lemma checkGoodPrefix_sound {C qlast A S r s f g : ℕ} {holes : List ℕ}
    (h : checkGoodPrefix C holes qlast A S = true)
    (ht : TailFacts qlast A S r s f g) :
    GoodExcess C holes (S * powerSum r f * powerSum s g - 2 * (A * r ^ f * s ^ g)) := by
  let D := 2 * A - S
  let near := S / D + 1
  let limA := limit / A
  let hi1 := 2 * S / D + 2
  let hi := fastSqrtHi limA hi1
  let lo0 := max (qlast + 2) near
  let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
  have hA := ht.deficientA
  have hD : 0 < D := by dsimp [D]; omega
  have hApos : 0 < A := by omega
  have hrAdm := admissible_prime ht.rPrime (by have := ht.qLarge; have := ht.qr; omega)
  have hsAdm := admissible_prime ht.sPrime (by have := ht.qLarge; have := ht.qr; have := ht.rs; omega)
  have hceil := two_prime_abundancy_ceil (by have := ht.qLarge; omega : 1 ≤ qlast)
    ht.qr ht.rs ht.abundant
  have hrsq : r * r ≤ limA :=
    (Nat.le_div_iff_mul_le hApos).mpr (by simpa only [mul_comm A] using ht.prefix_size (k := r) le_rfl)
  have hloAr := first_prime_deficit hA ht.deficientAr
  have hkl : S / D < r := (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm]; exact hloAr)
  have hnear_le : near ≤ r := by dsimp [near]; omega
  have hrhi1 : r ≤ hi1 := by
    have hp := two_prime_bound_tight (by have := ht.qLarge; have := ht.qr; omega : 3 ≤ r)
      (by have := ht.rs; omega) ht.deficientA ht.abundant
    have hdiv2 : r - 2 ≤ 2 * S / D :=
      (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hp.le)
    dsimp [hi1]; omega
  have hrhi : r ≤ hi := le_fastSqrtHi hrhi1 hrsq
  unfold checkGoodPrefix at h
  rw [if_neg hA.not_ge] at h
  by_cases hfk : fastKill holes A S = true
  · have hg := goodExcess_of_fastKill (C := C) (x := r ^ f * s ^ g)
      (y := powerSum r f * powerSum s g) hfk
    simpa only [mul_assoc] using hg
  rw [if_neg hfk, if_neg hceil.not_ge] at h
  have hro : r % 2 = 1 := by
    have hradm := hrAdm
    simp only [admissible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hradm
    exact hradm.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hlo_le : lo ≤ r := by
    dsimp only [lo, lo0]
    split_ifs with hev
    · have hmod : max (qlast + 2) near % 2 = 0 := beq_iff_eq.mp hev
      have hmax : max (qlast + 2) near ≤ r := max_le ht.qr hnear_le
      omega
    · exact max_le ht.qr hnear_le
  have hlo_odd : lo % 2 = 1 := by
    dsimp only [lo]
    split_ifs with hev
    · have hmod : lo0 % 2 = 0 := beq_iff_eq.mp hev
      omega
    · have hmod : lo0 % 2 ≠ 0 := by intro hc; exact hev (beq_iff_eq.mpr hc)
      omega
  have hnotlt : ¬ hi < lo := by omega
  change (if hi < lo then true else checkOddsTree limA (fun r => if admissible r then
    scanPowers r A S (limit / (r + 2)) 1 (checkLastOnly C holes r) else true)
    lo ((hi - lo) / 2 + 1) 20) = true at h
  rw [if_neg hnotlt] at h
  let i := (r - lo) / 2
  have hri : lo + 2 * i = r := by dsimp [i]; omega
  have hii : i < (hi - lo) / 2 + 1 := by dsimp [i]; omega
  have hscan := checkOddsTree_sound h hii (by rw [hri]; exact hrsq)
  rw [hri, if_pos hrAdm] at hscan
  have hlast := scanPowers_sound ht.rPrime.pos ht.fpos ht.six_size hscan
  exact checkLastOnly_sound hlast ht.rs ht.sPrime hsAdm ht.gpos ht.deficientB
    ht.size ht.abundant ht.deficientBs

private def checkTail (C : ℕ) (holes : List ℕ) (fuel : ℕ) (prev : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | 1, _, _ => false
  | 2, m, S => checkGoodPrefix C holes prev m S
  | kr + 3, m, S =>
    if 2 * m ≤ S then true
    else if fastKill holes m S then true
    else
      let D := 2 * m - S
      let near := S / D + 1
      let lo0 := max (prev + 2) near
      let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
      checkOddsWhile m S (kr + 3) (fun q =>
        if admissible q then
          scanPowers q m S (limit / oddProd (q + 2) (kr + 2)) 1
            (checkTail C holes fuel q (kr + 2))
        else true) lo fuel

private lemma checkTail_sound : ∀ {C fuel kr prev m S : ℕ} {holes : List ℕ} {ys : List (ℕ × ℕ)},
    kr = ys.length → 2 ≤ kr → 13 ≤ prev →
    TailValid (prev + 2) ys →
    (∀ y ∈ ys, m.Coprime y.1) →
    0 < m → sigma 1 m = S →
    (∀ d, d ∣ m * tailProd ys → d < m * tailProd ys → sigma 1 d < 2 * d) →
    m * tailProd ys ≤ limit →
    2 * (m * tailProd ys) < S * tailSigma ys →
    checkTail C holes fuel prev kr m S = true →
    GoodExcess C holes (S * tailSigma ys - 2 * (m * tailProd ys))
  | _, _, 0, _, _, _, _, _, _, hge, _, _, _, _, _, _, _, _, _ => by omega
  | _, _, 1, _, _, _, _, _, _, hge, _, _, _, _, _, _, _, _, _ => by omega
  | C, fuel, 2, prev, m, S, holes, ys, hlen, _, hprev, hval, hcop, hm_pos, hsig_m, hprim, hsize, habund, hchk => by
    rcases ys with _ | ⟨⟨r, f⟩, _ | ⟨⟨s, g⟩, _ | _⟩⟩
    · simp at hlen
    · simp at hlen
    · simp only [TailValid, List.foldr_cons, List.foldr_nil] at hval
      rcases hval with ⟨hr_lo, _, hrp, _, hf, hs_lo, _, hsp, _, hg, _⟩
      simp only [tailProd, tailSigma, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
        mul_one] at hsize habund hprim ⊢
      have hrf_pos : 0 < r ^ f := Nat.pow_pos hrp.pos
      have hsg_pos : 0 < s ^ g := Nat.pow_pos hsp.pos
      have hrf_gt1 : 1 < r ^ f := by have := le_pow_of_pos hrp.pos hf; omega
      have hsg_gt1 : 1 < s ^ g := by have := le_pow_of_pos hsp.pos hg; omega
      have hdefA : S < 2 * m := by
        rw [← hsig_m]
        exact hprim m ⟨r ^ f * s ^ g, rfl⟩ (lt_mul_of_one_lt_right hm_pos (by nlinarith))
      have hcop_mr : r.Coprime m := (hcop (r, f) (by simp)).symm
      have hcop_ms : s.Coprime m := (hcop (s, g) (by simp)).symm
      have hdefAr : S * (r + 1) < 2 * (m * r) := by
        have hsig : sigma 1 (m * r) = S * (r + 1) := by
          have h := sigma_mul_pow (e := 1) hcop_mr hrp
          simpa [powerSum, hsig_m, add_comm] using h
        rw [← hsig]
        apply hprim (m * r)
        · rcases dvd_pow_self r (by omega : f ≠ 0) with ⟨c, hc⟩
          exact ⟨c * s ^ g, by rw [hc]; ring⟩
        · have h1 : m * r ≤ m * r ^ f := Nat.mul_le_mul_left m (le_pow_of_pos hrp.pos hf)
          have h2 : m * r ^ f < m * r ^ f * s ^ g := lt_mul_of_one_lt_right (Nat.mul_pos hm_pos hrf_pos) hsg_gt1
          rw [← mul_assoc]; exact lt_of_le_of_lt h1 h2
      have hsigB : sigma 1 (m * r ^ f) = S * powerSum r f := by
        rw [sigma_mul_pow hcop_mr hrp, hsig_m]
      have hdefB : S * powerSum r f < 2 * (m * r ^ f) := by
        rw [← hsigB]
        exact hprim (m * r ^ f) ⟨s ^ g, by ring⟩
          (by rw [← mul_assoc]; exact lt_mul_of_one_lt_right (Nat.mul_pos hm_pos hrf_pos) hsg_gt1)
      have hdefBs : 1 < g → S * powerSum r f * (s + 1) < 2 * (m * r ^ f * s) := by
        intro hg1
        have hcop_Bs : s.Coprime (m * r ^ f) :=
          coprime_mul_of_primes hcop_ms (coprime_pow_of_ne hsp hrp (by omega))
        have hsig : sigma 1 (m * r ^ f * s) = S * powerSum r f * (s + 1) := by
          have h := sigma_mul_pow (e := 1) hcop_Bs hsp
          simpa [powerSum, hsigB, add_comm] using h
        rw [← hsig]
        apply hprim (m * r ^ f * s)
        · rcases dvd_pow_self s (by omega : g ≠ 0) with ⟨c, hc⟩
          exact ⟨c, by rw [hc]; ring⟩
        · have hlt : s < s ^ g := by
            calc s = s ^ 1 := (pow_one s).symm
              _ < s ^ g := Nat.pow_lt_pow_right hsp.one_lt hg1
          rw [← mul_assoc]; exact Nat.mul_lt_mul_of_pos_left hlt (Nat.mul_pos hm_pos hrf_pos)
      have ht : TailFacts prev m S r s f g :=
        ⟨hprev, hrp, hsp, hr_lo, hs_lo, hf, hg, by rwa [mul_assoc], hdefA, hdefAr, hdefB, hdefBs,
          by rwa [mul_assoc, mul_assoc]⟩
      have hres := checkGoodPrefix_sound hchk ht
      simpa only [mul_assoc] using hres
    · simp at hlen
  | C, fuel, kr + 3, prev, m, S, holes, ys, hlen, _, hprev, hval, hcop, hm_pos, hsig_m, hprim, hsize, habund, hchk => by
    rcases ys with _ | ⟨⟨q, f⟩, ys'⟩
    · simp at hlen
    · have hlen' : kr + 2 = ys'.length := by simp at hlen; omega
      simp only [TailValid, List.foldr_cons] at hval
      rcases hval with ⟨hq_lo, _, hqp, hqo, hf, hval'⟩
      have htp_eq : tailProd ((q, f) :: ys') = q ^ f * tailProd ys' := by simp [tailProd]
      have hts_eq : tailSigma ((q, f) :: ys') = powerSum q f * tailSigma ys' := by simp [tailSigma]
      have hqf_pos : 0 < q ^ f := Nat.pow_pos hqp.pos
      have htp'_gt1 : 1 < tailProd ys' := by
        have := oddProd_le_tailProd hval'
        rw [← hlen'] at this
        have hge : q + 2 ≤ oddProd (q + 2) (kr + 2) := by
          rw [oddProd]
          exact Nat.le_mul_of_pos_right (q + 2) (oddProd_pos (by omega))
        omega
      have htp_gt1 : 1 < tailProd ((q, f) :: ys') := by
        rw [htp_eq]; have : 1 ≤ q ^ f := hqf_pos; nlinarith
      have hdef : S < 2 * m := by
        rw [← hsig_m]
        exact hprim m ⟨tailProd ((q, f) :: ys'), rfl⟩ (lt_mul_of_one_lt_right hm_pos htp_gt1)
      have hnot_ge : ¬ 2 * m ≤ S := by omega
      simp only [checkTail, if_neg hnot_ge] at hchk
      by_cases hfk : fastKill holes m S = true
      · exact goodExcess_of_fastKill hfk
      · simp only [hfk, Bool.false_eq_true, if_false] at hchk
        set D := 2 * m - S
        set near := S / D + 1
        set lo0 := max (prev + 2) near
        set lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
        have hdef_mq : S * (q + 1) < 2 * (m * q) := by
          have hsig_mq : sigma 1 (m * q) = S * (q + 1) := by
            have h := sigma_mul_pow (e := 1) (hcop (q, f) (by simp)).symm hqp
            simpa [powerSum, hsig_m, add_comm] using h
          rw [← hsig_mq]
          apply hprim (m * q)
          · rcases dvd_pow_self q (by omega : f ≠ 0) with ⟨c, hc⟩
            exact ⟨c * tailProd ys', by rw [htp_eq, hc]; ring⟩
          · have h1 : m * q ≤ m * q ^ f := Nat.mul_le_mul_left m (le_pow_of_pos hqp.pos hf)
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
        have hsize_q : m * oddProd q (kr + 3) ≤ limit := by
          have := oddProd_le_tailProd hval_q
          rw [show ((q, f) :: ys').length = kr + 3 by simp [← hlen']] at this
          exact (Nat.mul_le_mul_left m this).trans hsize
        have hab_q : 2 * m * oddSubProd q (kr + 3) < S * oddProd q (kr + 3) := by
          have htb := tailSigma_bound (by omega : 2 ≤ q) hval_q
          rw [show ((q, f) :: ys').length = kr + 3 by simp [← hlen']] at htb
          have hmul : 2 * (m * tailProd ((q, f) :: ys')) * oddSubProd q (kr + 3) <
              S * tailSigma ((q, f) :: ys') * oddSubProd q (kr + 3) :=
            Nat.mul_lt_mul_of_pos_right habund (oddSubProd_pos (by omega))
          have hmul2 : S * tailSigma ((q, f) :: ys') * oddSubProd q (kr + 3) ≤
              S * (tailProd ((q, f) :: ys') * oddProd q (kr + 3)) := by
            rw [mul_assoc]; exact Nat.mul_le_mul_left S htb
          have : 2 * m * oddSubProd q (kr + 3) * tailProd ((q, f) :: ys') <
              S * oddProd q (kr + 3) * tailProd ((q, f) :: ys') := by nlinarith
          exact Nat.lt_of_mul_lt_mul_right this
        have hlo_ge2 : 2 ≤ lo := by
          have : prev + 2 ≤ lo0 := le_max_left _ _
          dsimp [lo]; split <;> omega
        have hstep := checkOddsWhile_sound hchk hlo_ge2 hlo_le_q hpar hsize_q hab_q
        rw [if_pos (admissible_prime hqp (by omega))] at hstep
        have hmq_bound : m * q ^ f ≤ limit / oddProd (q + 2) (kr + 2) := by
          apply (Nat.le_div_iff_mul_le (oddProd_pos (by omega))).mpr
          have hop := oddProd_le_tailProd hval'
          rw [← hlen'] at hop
          calc m * q ^ f * oddProd (q + 2) (kr + 2)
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
            have := this hval' y hy; omega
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
          rw [sigma_mul_pow (hcop (q, f) (by simp)).symm hqp, hsig_m]
        have hprim' : ∀ d, d ∣ m * q ^ f * tailProd ys' → d < m * q ^ f * tailProd ys' →
            sigma 1 d < 2 * d := by
          intro d hd hlt'; rw [mul_assoc, ← htp_eq] at hd hlt'; exact hprim d hd hlt'
        have hsize' : m * q ^ f * tailProd ys' ≤ limit := by rw [mul_assoc, ← htp_eq]; exact hsize
        have habund' : 2 * (m * q ^ f * tailProd ys') < S * powerSum q f * tailSigma ys' := by
          rw [mul_assoc, ← htp_eq, mul_assoc, ← hts_eq]; exact habund
        have hres := checkTail_sound hlen' (by omega) (by omega) hval' hcop'
          (Nat.mul_pos hm_pos hqf_pos) hsig_mqf hprim' hsize' habund' hrec_chk
        simpa only [mul_assoc, ← htp_eq, ← hts_eq] using hres


private lemma am_gm_four (a b c d : ℕ) :
    256 * (a * b * c * d) ≤ (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) ≤ (a + b) ^ 2 := by zify; nlinarith [sq_nonneg ((a : ℤ) - b)]
  have h2 : 4 * (c * d) ≤ (c + d) ^ 2 := by zify; nlinarith [sq_nonneg ((c : ℤ) - d)]
  have h3 : 4 * ((a + b) * (c + d)) ≤ ((a + b) + (c + d)) ^ 2 := by
    zify; nlinarith [sq_nonneg (((a : ℤ) + b) - (c + d))]
  have h4 : (4 * ((a + b) * (c + d))) ^ 2 ≤ (((a + b) + (c + d)) ^ 2) ^ 2 := Nat.pow_le_pow_left h3 2
  have h5 : (4 * (a * b)) * (4 * (c * d)) ≤ (a + b) ^ 2 * (c + d) ^ 2 := Nat.mul_le_mul h1 h2
  have h6 : 16 * ((4 * (a * b)) * (4 * (c * d))) ≤ 16 * ((a + b) ^ 2 * (c + d) ^ 2) := Nat.mul_le_mul_left 16 h5
  have e1 : 16 * ((4 * (a * b)) * (4 * (c * d))) = 256 * (a * b * c * d) := by ring
  have e2 : 16 * ((a + b) ^ 2 * (c + d) ^ 2) = (4 * ((a + b) * (c + d))) ^ 2 := by ring
  have e3 : (((a + b) + (c + d)) ^ 2) ^ 2 = (a + b + c + d) ^ 4 := by ring
  omega

private lemma prod_four_lower_of_deficient {Bsig B0 q1 q2 q3 q4 : ℕ}
    (hq1 : 0 < q1) (hq2 : 0 < q2) (hq3 : 0 < q3) (hq4 : 0 < q4)
    (hB : Bsig < 2 * B0)
    (hdef : Bsig * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) < 2 * B0 * (q1 * q2 * q3 * q4)) :
    256 * Bsig ^ 4 ≤ (2 * B0 - Bsig) ^ 4 * (q1 * q2 * q3 * q4) := by
  let P := q1 * q2 * q3 * q4
  let a := q2 * q3 * q4
  let b := q1 * q3 * q4
  let c := q1 * q2 * q4
  let d := q1 * q2 * q3
  have hPpos : 0 < P := by dsimp [P]; positivity
  have hexp : P + (a + b + c + d) ≤ (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) := by
    have heq : (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) =
        P + (a + b + c + d) + (q1 * q2 + q1 * q3 + q1 * q4 + q2 * q3 + q2 * q4 + q3 * q4 + q1 + q2 + q3 + q4 + 1) := by
      dsimp [P, a, b, c, d]; ring
    omega
  have h1 : Bsig * (P + (a + b + c + d)) < 2 * B0 * P :=
    lt_of_le_of_lt (Nat.mul_le_mul_left Bsig hexp) hdef
  have h2 : Bsig * (a + b + c + d) ≤ (2 * B0 - Bsig) * P := by
    have hsplit : (2 * B0 - Bsig) * P + Bsig * P = 2 * B0 * P := by
      rw [← add_mul, Nat.sub_add_cancel hB.le]
    rw [mul_add] at h1
    omega
  have ham : 256 * P ^ 3 ≤ (a + b + c + d) ^ 4 := by
    have hprod : a * b * c * d = P ^ 3 := by dsimp [P, a, b, c, d]; ring
    simpa [hprod] using am_gm_four a b c d
  have h4 : (Bsig * (a + b + c + d)) ^ 4 ≤ ((2 * B0 - Bsig) * P) ^ 4 := Nat.pow_le_pow_left h2 4
  have h3 : 256 * Bsig ^ 4 * P ^ 3 ≤ (2 * B0 - Bsig) ^ 4 * P * P ^ 3 := by
    calc 256 * Bsig ^ 4 * P ^ 3 = Bsig ^ 4 * (256 * P ^ 3) := by ring
      _ ≤ Bsig ^ 4 * (a + b + c + d) ^ 4 := Nat.mul_le_mul_left _ ham
      _ = (Bsig * (a + b + c + d)) ^ 4 := by rw [mul_pow]
      _ ≤ ((2 * B0 - Bsig) * P) ^ 4 := h4
      _ = (2 * B0 - Bsig) ^ 4 * P * P ^ 3 := by rw [mul_pow]; ring
  exact Nat.le_of_mul_le_mul_right h3 (pow_pos hPpos 3)

private def B0 : ℕ := 17595
private def T0 : ℕ := 16089
private def C0 : ℕ := 12
private def holesT : List ℕ := [2, 7, 11]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 8192 in
private lemma baseCoverAndSmall :
    Covered B0.properDivisors C0 T0 ∧ SmallCovered B0 C0 holesT := by
  have h : checkDivSet [(3, 2), (5, 1), (17, 1), (23, 1)] B0 6 C0 16101 holesT = true := by
    decide +kernel
  exact checkDivSet_sound h

set_option maxHeartbeats 16000000 in
private lemma res_5 : Residues B0 5 12 :=
  checkResidues_sound (ds := [1, 3, 9]) (by decide +kernel)

set_option maxHeartbeats 16000000 in
private lemma res_17 : Residues B0 17 28 :=
  checkResidues_sound (ds := [1, 3, 5, 9, 15]) (by decide +kernel)

set_option maxHeartbeats 16000000 in
private lemma res_23 : Residues B0 23 34 :=
  checkResidues_sound (ds := [1, 3, 5, 9, 15, 17]) (by decide +kernel)

private def checkAll : Bool :=
  scanPowers 5 9 13 ((limit / 20025225) / 391) 1 fun m2 S2 =>
    if 2 * m2 ≤ S2 then true else if fastKill holesT m2 S2 then true else
    scanPowers 17 m2 S2 ((limit / 20025225) / 23) 1 fun m3 S3 =>
    if 2 * m3 ≤ S3 then true else if fastKill holesT m3 S3 then true else
    scanPowers 23 m3 S3 (limit / 20025225) 1 fun m4 S4 =>
    checkTail C0 holesT 400 23 5 m4 S4

set_option maxHeartbeats 32000000 in
set_option maxRecDepth 8192 in
private lemma cert_ok : checkAll = true := by
  decide +kernel

set_option maxHeartbeats 32000000 in
theorem solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1.H2 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨hprimes, hpw⟩ n hlt hweird hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | _⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  ·
    rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, hfa⟩
    rcases hfa with _ | ⟨h3, hfa⟩
    rcases x0 with ⟨p0, e0⟩
    have hp0 : p0 = 3 := h0.2.1.symm
    have he0 : e0 = 2 := (h0.2.2.2 rfl).symm
    rcases x1 with ⟨p1, e1⟩
    have hp1 : p1 = 5 := h1.2.1.symm
    have he1 : 1 ≤ e1 := h1.2.2.1
    rcases x2 with ⟨p2, e2⟩
    have hp2 : p2 = 17 := h2.2.1.symm
    have he2 : 1 ≤ e2 := h2.2.2.1
    rcases x3 with ⟨p3, e3⟩
    have hp3 : p3 = 23 := h3.2.1.symm
    have he3 : 1 ≤ e3 := h3.2.2.1
    subst hp0; subst he0; subst hp1; subst hp2; subst hp3
    rcases ys with _ | ⟨⟨q1, f1⟩, _ | ⟨⟨q2, f2⟩, _ | ⟨⟨q3, f3⟩, _ | ⟨⟨q4, f4⟩, _ | ⟨⟨q5, f5⟩, _ | _⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨hq1_lo, _, hq1p, hq1o, hf1, hq2_lo, _, hq2p, hq2o, hf2, hq3_lo, _, hq3p, hq3o, hf3, hq4_lo, _, hq4p, hq4o, hf4, hq5_lo, _, hq5p, hq5o, hf5, _⟩
      let m0 := 3 ^ 2 * 5 ^ e1 * 17 ^ e2 * 23 ^ e3
      let S0 := 13 * powerSum 5 e1 * powerSum 17 e2 * powerSum 23 e3
      let ysR : List (ℕ × ℕ) := [(q1, f1), (q2, f2), (q3, f3), (q4, f4), (q5, f5)]
      have hn_eq : n = m0 * tailProd ysR := by
        dsimp only [n, m0, ysR, tailProd]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]; ring
      have hsig_eq : sigma 1 n = S0 * tailSigma ysR := by
        dsimp only [n]
        rw [sigma_list _ hprimes hpw]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        have hs_fix_0 : sigma 1 (3 ^ 2) = 13 := by
          rw [powerSum_eq_sigma (by decide : Nat.Prime 3)]; decide
        rw [hs_fix_0, powerSum_eq_sigma (by decide : Nat.Prime 5), powerSum_eq_sigma (by decide : Nat.Prime 17), powerSum_eq_sigma (by decide : Nat.Prime 23), powerSum_eq_sigma hq1p, powerSum_eq_sigma hq2p, powerSum_eq_sigma hq3p, powerSum_eq_sigma hq4p, powerSum_eq_sigma hq5p]
        dsimp only [S0, ysR, tailSigma]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
      have habund : 2 * n < sigma 1 n := abundant_sigma hweird.1
      have hlim : m0 * tailProd ysR ≤ limit := by dsimp [limit]; rw [hn_eq] at hlt; omega
      have hq1_p : q1 ≤ q1 ^ f1 := le_pow_of_pos hq1p.pos hf1
      have hq2_p : q2 ≤ q2 ^ f2 := le_pow_of_pos hq2p.pos hf2
      have hq3_p : q3 ≤ q3 ^ f3 := le_pow_of_pos hq3p.pos hf3
      have hq4_p : q4 ≤ q4 ^ f4 := le_pow_of_pos hq4p.pos hf4
      have hq5_p : q5 ≤ q5 ^ f5 := le_pow_of_pos hq5p.pos hf5
      let K0 := 5 ^ (e1 - 1) * 17 ^ (e2 - 1) * 23 ^ (e3 - 1)
      have hm0_B0 : m0 = B0 * K0 := by
        dsimp [m0, B0, K0]
        have hpow_1 : 5 ^ 1 * 5 ^ (e1 - 1) = 5 ^ e1 := by
          rw [← pow_add, show 1 + (e1 - 1) = e1 by omega]
        have hpow_2 : 17 ^ 1 * 17 ^ (e2 - 1) = 17 ^ e2 := by
          rw [← pow_add, show 1 + (e2 - 1) = e2 by omega]
        have hpow_3 : 23 ^ 1 * 23 ^ (e3 - 1) = 23 ^ e3 := by
          rw [← pow_add, show 1 + (e3 - 1) = e3 by omega]
        calc 3 ^ 2 * 5 ^ e1 * 17 ^ e2 * 23 ^ e3
            = 3 ^ 2 * (5 ^ 1 * 5 ^ (e1 - 1)) * (17 ^ 1 * 17 ^ (e2 - 1)) * (23 ^ 1 * 23 ^ (e3 - 1)) := by rw [hpow_1, hpow_2, hpow_3]
          _ = 17595 * (5 ^ (e1 - 1) * 17 ^ (e2 - 1) * 23 ^ (e3 - 1)) := by ring
      have hK0_pos : 0 < K0 := by dsimp [K0]; positivity
      have hcov0 : Covered m0.properDivisors C0 (T0 * K0) := by
        have c1 := cover_mul_pow (by decide : 0 < B0) (by decide : 0 < 5) res_5 baseCoverAndSmall.1 (by dsimp [C0, T0]; decide) (e1 - 1)
        have hm1' : 0 < B0 * 5 ^ (e1 - 1) := by dsimp [B0]; positivity
        have c2 := cover_mul_pow hm1' (by decide : 0 < 17)
          (residues_mono (dvd_mul_of_dvd_left (dvd_rfl) _) hm1' res_17) c1
          ((by dsimp [C0, T0]; decide : 17 * C0 + 28 ≤ T0 + 1).trans (Nat.add_le_add_right ((le_rfl).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5 ^ (e1 - 1)))) 1)) (e2 - 1)
        have hm2' : 0 < B0 * 5 ^ (e1 - 1) * 17 ^ (e2 - 1) := by dsimp [B0]; positivity
        have c3 := cover_mul_pow hm2' (by decide : 0 < 23)
          (residues_mono (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_rfl) _) _) hm2' res_23) c2
          ((by dsimp [C0, T0]; decide : 23 * C0 + 34 ≤ T0 + 1).trans (Nat.add_le_add_right (((le_rfl).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 5 ^ (e1 - 1)))).trans (Nat.le_mul_of_pos_right _ (by positivity : 0 < 17 ^ (e2 - 1)))) 1)) (e3 - 1)
        rw [hm0_B0]; simpa only [K0, mul_assoc] using c3
      let K1 := K0 * q1 ^ f1
      let K2 := K1 * q2 ^ f2
      let K3 := K2 * q3 ^ f3
      let K4 := K3 * q4 ^ f4
      let K5 := K4 * q5 ^ f5
      have hK1_pos : 0 < K1 := Nat.mul_pos hK0_pos (Nat.pow_pos hq1p.pos)
      have hK2_pos : 0 < K2 := Nat.mul_pos hK1_pos (Nat.pow_pos hq2p.pos)
      have hK3_pos : 0 < K3 := Nat.mul_pos hK2_pos (Nat.pow_pos hq3p.pos)
      have hK4_pos : 0 < K4 := Nat.mul_pos hK3_pos (Nat.pow_pos hq4p.pos)
      have hK5_pos : 0 < K5 := Nat.mul_pos hK4_pos (Nat.pow_pos hq5p.pos)
      let m1 := m0 * q1 ^ f1
      let m2 := m1 * q2 ^ f2
      let m3 := m2 * q3 ^ f3
      let m4 := m3 * q4 ^ f4
      let m5 := m4 * q5 ^ f5
      have hn_mR : n = m5 := by
        rw [hn_eq]; dsimp [m5, m4, m3, m2, m1, ysR, tailProd]
        simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
      have hn_B0KR : n = B0 * K5 := by
        rw [hn_mR]; dsimp [m5, m4, m3, m2, m1, K5, K4, K3, K2, K1]; rw [hm0_B0]; ring
      have hcop_m0 : ∀ {q : ℕ}, q.Prime → 25 ≤ q → m0.Coprime q := by
        intro q hqp hq_ge
        dsimp only [m0]
        exact ((((((Nat.coprime_primes (by decide : Nat.Prime 3) hqp).mpr (by omega)).pow_left 2)).mul_left (((Nat.coprime_primes (by decide : Nat.Prime 5) hqp).mpr (by omega)).pow_left e1)).mul_left (((Nat.coprime_primes (by decide : Nat.Prime 17) hqp).mpr (by omega)).pow_left e2)).mul_left (((Nat.coprime_primes (by decide : Nat.Prime 23) hqp).mpr (by omega)).pow_left e3)
      have hnd_cop : ∀ {a p : ℕ}, p.Prime → a.Coprime p → ¬ p ∣ a := by
        intro a p hp hc h
        have h1 : p ∣ Nat.gcd a p := Nat.dvd_gcd h (dvd_refl p)
        rw [hc.gcd_eq_one] at h1
        exact hp.ne_one (Nat.dvd_one.mp h1)
      have hm0_pos : 0 < m0 := by dsimp [m0]; positivity
      have hm1_pos : 0 < m1 := Nat.mul_pos hm0_pos (Nat.pow_pos hq1p.pos)
      have hm2_pos : 0 < m2 := Nat.mul_pos hm1_pos (Nat.pow_pos hq2p.pos)
      have hm3_pos : 0 < m3 := Nat.mul_pos hm2_pos (Nat.pow_pos hq3p.pos)
      have hm4_pos : 0 < m4 := Nat.mul_pos hm3_pos (Nat.pow_pos hq4p.pos)
      have hm5_pos : 0 < m5 := Nat.mul_pos hm4_pos (Nat.pow_pos hq5p.pos)
      have hc1 : m0.Coprime q1 := (hcop_m0 hq1p (by omega))
      have hc2 : m1.Coprime q2 := ((hcop_m0 hq2p (by omega))).mul_left (((Nat.coprime_primes hq1p hq2p).mpr (by omega)).pow_left f1)
      have hc3 : m2.Coprime q3 := (((hcop_m0 hq3p (by omega))).mul_left (((Nat.coprime_primes hq1p hq3p).mpr (by omega)).pow_left f1)).mul_left (((Nat.coprime_primes hq2p hq3p).mpr (by omega)).pow_left f2)
      have hc4 : m3.Coprime q4 := ((((hcop_m0 hq4p (by omega))).mul_left (((Nat.coprime_primes hq1p hq4p).mpr (by omega)).pow_left f1)).mul_left (((Nat.coprime_primes hq2p hq4p).mpr (by omega)).pow_left f2)).mul_left (((Nat.coprime_primes hq3p hq4p).mpr (by omega)).pow_left f3)
      have hc5 : m4.Coprime q5 := (((((hcop_m0 hq5p (by omega))).mul_left (((Nat.coprime_primes hq1p hq5p).mpr (by omega)).pow_left f1)).mul_left (((Nat.coprime_primes hq2p hq5p).mpr (by omega)).pow_left f2)).mul_left (((Nat.coprime_primes hq3p hq5p).mpr (by omega)).pow_left f3)).mul_left (((Nat.coprime_primes hq4p hq5p).mpr (by omega)).pow_left f4)
      have hdef_sub : ∀ d : ℕ, d ∣ n → d < n → sigma 1 d < 2 * d :=
        fun d hd hlt' => deficient_sigma (hprim d (Nat.mem_properDivisors.mpr ⟨hd, hlt'⟩))
      have hsig_m0 : sigma 1 m0 = S0 := by
        have hm0_list : m0 = ([(3, 2), (5, e1), (17, e2), (23, e3)].map fun x => x.1 ^ x.2).prod := by
          dsimp [m0]; simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
        rw [hm0_list, sigma_list]
        · simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have hsf_0 : sigma 1 (3 ^ 2) = 13 := by
            rw [powerSum_eq_sigma (by decide : Nat.Prime 3)]; decide
          rw [hsf_0, powerSum_eq_sigma (by decide : Nat.Prime 5), powerSum_eq_sigma (by decide : Nat.Prime 17), powerSum_eq_sigma (by decide : Nat.Prime 23)]; dsimp [S0]; ring
        · intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | rfl | rfl <;> (dsimp only; decide)
        · simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, List.Pairwise.nil, false_implies, forall_const, and_true]
          refine ⟨by intro y hy; rcases hy with rfl | rfl | rfl <;> (dsimp only; decide), by intro y hy; rcases hy with rfl | rfl <;> (dsimp only; decide), by intro y hy; rcases hy with rfl; dsimp only; decide⟩
      have hq1_step : q1 * (C0 + 1) + C0 ≤ T0 * K0 + 2 := by
        by_cases he1_eq : e1 = 1
        · have hq1_lt_e1 : q1 < 129 := by
            by_contra hge
            have hb_s0 : (13 : ℕ) * (3 ^ 2) ≤ (3 ^ 2) * 13 := by decide
            have hb_s1 : powerSum 5 e1 * 5 ≤ 5 ^ e1 * 6 := by rw [he1_eq]; decide
            have hb_s2 : powerSum 17 e2 * 16 ≤ 17 ^ e2 * 17 := by have h := powerSum_floor (b := 17) (by decide) le_rfl e2; linarith
            have hb_s3 : powerSum 23 e3 * 22 ≤ 23 ^ e3 * 23 := by have h := powerSum_floor (b := 23) (by decide) le_rfl e3; linarith
            have hS0_b : S0 * (3 ^ 2 * 5 * 16 * 22) ≤ m0 * (13 * 6 * 17 * 23) := bound_mul (bound_mul (bound_mul hb_s0 hb_s1) hb_s2) hb_s3
            have hval_b : TailValid 129 ysR := by
              simp only [TailValid, ysR, List.foldr_cons, List.foldr_nil]
              exact ⟨by omega, by omega, hq1p, hq1o, hf1, hq2_lo, by omega, hq2p, hq2o, hf2, hq3_lo, by omega, hq3p, hq3o, hf3, hq4_lo, by omega, hq4p, hq4o, hf4, hq5_lo, by omega, hq5p, hq5o, hf5, trivial⟩
            have htb := tailSigma_bound (by decide : 2 ≤ 129) hval_b
            rw [show ysR.length = 5 by rfl] at htb
            have hall := bound_mul hS0_b htb
            rw [← hsig_eq, ← hn_eq] at hall
            have hbad : (13 * 6 * 17 * 23) * oddProd 129 5 ≤ 2 * ((3 ^ 2 * 5 * 16 * 22) * oddSubProd 129 5) := by dsimp [oddProd, oddSubProd]; decide
            have hlt2 := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right habund (by dsimp [oddSubProd]; decide : 0 < (3 ^ 2 * 5 * 16 * 22) * oddSubProd 129 5)) hall
            have hle2 := Nat.mul_le_mul_left n hbad
            have heq1 : 2 * n * ((3 ^ 2 * 5 * 16 * 22) * oddSubProd 129 5) = n * (2 * ((3 ^ 2 * 5 * 16 * 22) * oddSubProd 129 5)) := by ring
            rw [heq1] at hlt2; exact absurd (lt_of_lt_of_le hlt2 hle2) (lt_irrefl _)
          have hTle : T0 ≤ T0 * K0 := Nat.le_mul_of_pos_right T0 hK0_pos
          dsimp [C0, T0] at hTle ⊢; omega
        · have hK0_5 : 5 ≤ K0 := by
            have h5 : 5 ≤ 5 ^ (e1 - 1) := le_pow_of_pos (by decide : 0 < 5) (by omega)
            have h17 : 0 < 17 ^ (e2 - 1) := by positivity
            have h23 : 0 < 23 ^ (e3 - 1) := by positivity
            dsimp [K0]; exact le_trans (le_trans h5 (Nat.le_mul_of_pos_right _ h17)) (Nat.le_mul_of_pos_right _ h23)
          have hqle : q1 ≤ 1626 := by
            apply pow_le_of_step (m := B0 * K0) (k := 5) _ (Nat.mul_le_mul_left B0 hK0_5) (by dsimp [B0]; norm_num)
            have h1 : q1 ^ 5 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
              calc q1 ^ 5 = q1 * q1 * q1 * q1 * q1 := by ring
                _ ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by gcongr <;> omega
            have h2 : B0 * K0 * q1 ^ 5 ≤ n := by
              rw [hn_B0KR]
              calc B0 * K0 * q1 ^ 5 ≤ B0 * K0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ h1
                _ = B0 * K5 := by dsimp [K5, K4, K3, K2, K1]; ring
            omega
          have hTle : T0 * 5 ≤ T0 * K0 := Nat.mul_le_mul_left T0 hK0_5
          dsimp [C0, T0] at hTle ⊢; omega
      have hq2_step : q2 * (C0 + 1) + C0 ≤ T0 * K1 + 2 := by
        have hKprev : 25 ≤ K1 := by
          have hk1 : 25 ≤ K1 := le_trans hq1_lo (le_trans hq1_p (Nat.le_mul_of_pos_left _ hK0_pos))
          have hkeq : 25 = 25 := by decide
          rw [hkeq]; exact hk1
        have hqle : q2 ≤ 6905 := by
          apply pow_le_of_step (m := B0 * K1) (k := 4) _ (Nat.mul_le_mul_left B0 hKprev) (by dsimp [B0]; norm_num)
          have h1 : q2 ^ 4 ≤ q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
            calc q2 ^ 4 = q2 * q2 * q2 * q2 := by ring
              _ ≤ q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by gcongr <;> omega
          have h2 : B0 * K1 * q2 ^ 4 ≤ n := by
            rw [hn_B0KR]
            calc B0 * K1 * q2 ^ 4 ≤ B0 * K1 * (q2 ^ f2 * q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ h1
              _ = B0 * K5 := by dsimp [K5, K4, K3, K2]; ring
          omega
        have hTle : T0 * 25 ≤ T0 * K1 := Nat.mul_le_mul_left T0 hKprev
        dsimp [C0, T0] at hTle ⊢; omega
      have hq3_step : q3 * (C0 + 1) + C0 ≤ T0 * K2 + 2 := by
        have hKprev : 675 ≤ K2 := by
          have hk1 : 25 ≤ K1 := le_trans hq1_lo (le_trans hq1_p (Nat.le_mul_of_pos_left _ hK0_pos))
          have hk2 : 27 ≤ q2 ^ f2 := le_trans (by omega) hq2_p
          have hkeq : 675 = 25 * 27 := by decide
          rw [hkeq]; exact Nat.mul_le_mul (hk1) hk2
        have hqle : q3 ≤ 43829 := by
          apply pow_le_of_step (m := B0 * K2) (k := 3) _ (Nat.mul_le_mul_left B0 hKprev) (by dsimp [B0]; norm_num)
          have h1 : q3 ^ 3 ≤ q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by
            calc q3 ^ 3 = q3 * q3 * q3 := by ring
              _ ≤ q3 ^ f3 * q4 ^ f4 * q5 ^ f5 := by gcongr <;> omega
          have h2 : B0 * K2 * q3 ^ 3 ≤ n := by
            rw [hn_B0KR]
            calc B0 * K2 * q3 ^ 3 ≤ B0 * K2 * (q3 ^ f3 * q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ h1
              _ = B0 * K5 := by dsimp [K5, K4, K3]; ring
          omega
        have hTle : T0 * 675 ≤ T0 * K2 := Nat.mul_le_mul_left T0 hKprev
        dsimp [C0, T0] at hTle ⊢; omega
      have hq4_step : q4 * (C0 + 1) + C0 ≤ T0 * K3 + 2 := by
        have hKprev : 19575 ≤ K3 := by
          have hk1 : 25 ≤ K1 := le_trans hq1_lo (le_trans hq1_p (Nat.le_mul_of_pos_left _ hK0_pos))
          have hk2 : 27 ≤ q2 ^ f2 := le_trans (by omega) hq2_p
          have hk3 : 29 ≤ q3 ^ f3 := le_trans (by omega) hq3_p
          have hkeq : 19575 = 25 * 27 * 29 := by decide
          rw [hkeq]; exact Nat.mul_le_mul (Nat.mul_le_mul (hk1) hk2) hk3
        have hqle : q4 ≤ 1703940 := by
          apply pow_le_of_step (m := B0 * K3) (k := 2) _ (Nat.mul_le_mul_left B0 hKprev) (by dsimp [B0]; norm_num)
          have h1 : q4 ^ 2 ≤ q4 ^ f4 * q5 ^ f5 := by
            calc q4 ^ 2 = q4 * q4 := by ring
              _ ≤ q4 ^ f4 * q5 ^ f5 := by gcongr <;> omega
          have h2 : B0 * K3 * q4 ^ 2 ≤ n := by
            rw [hn_B0KR]
            calc B0 * K3 * q4 ^ 2 ≤ B0 * K3 * (q4 ^ f4 * q5 ^ f5) := Nat.mul_le_mul_left _ h1
              _ = B0 * K5 := by dsimp [K5, K4]; ring
          omega
        have hTle : T0 * 19575 ≤ T0 * K3 := Nat.mul_le_mul_left T0 hKprev
        dsimp [C0, T0] at hTle ⊢; omega
      have hq5_step : q5 * (C0 + 1) + C0 ≤ T0 * K4 + 2 := by
        have hKprev : 66244674 ≤ K4 := by
          have hsig_m4 : sigma 1 m4 = S0 * powerSum q1 f1 * powerSum q2 f2 * powerSum q3 f3 * powerSum q4 f4 := by
            dsimp [m4, m3, m2, m1]
            rw [sigma_mul_pow hc4.symm hq4p, sigma_mul_pow hc3.symm hq3p, sigma_mul_pow hc2.symm hq2p, sigma_mul_pow hc1.symm hq1p, hsig_m0]
          have hm4_def : sigma 1 m4 < 2 * m4 := by
            have hq5_gt1 : 1 < q5 ^ f5 := by omega
            exact hdef_sub m4 ⟨q5 ^ f5, hn_mR⟩ (by rw [hn_mR]; exact lt_mul_of_one_lt_right hm4_pos hq5_gt1)
          have hrm_0 : 13 * 3 ^ 2 ≤ 13 * 3 ^ 2 := le_rfl
          have hrm_1 : 6 * 5 ^ e1 ≤ powerSum 5 e1 * 5 ^ 1 := by
            have h := powerSum_ratio_mono (p := 5) he1; simpa only [show powerSum 5 1 = 6 by decide] using h
          have hrm_2 : 18 * 17 ^ e2 ≤ powerSum 17 e2 * 17 ^ 1 := by
            have h := powerSum_ratio_mono (p := 17) he2; simpa only [show powerSum 17 1 = 18 by decide] using h
          have hrm_3 : 24 * 23 ^ e3 ≤ powerSum 23 e3 * 23 ^ 1 := by
            have h := powerSum_ratio_mono (p := 23) he3; simpa only [show powerSum 23 1 = 24 by decide] using h
          have hB0_ratio : 33696 * m0 ≤ S0 * B0 := by
            have h := bound_mul (bound_mul (bound_mul (hrm_0) hrm_1) hrm_2) hrm_3
            have hB0e : 3 ^ 2 * 5 ^ 1 * 17 ^ 1 * 23 ^ 1 = B0 := by dsimp only [B0]; decide
            have hBse : 13 * 6 * 18 * 24 = 33696 := by decide
            dsimp [m0, S0] at *; rw [hB0e, hBse] at h; exact h
          have hqrm_1 : (q1 + 1) * q1 ^ f1 ≤ powerSum q1 f1 * q1 := by
            have h := powerSum_ratio_mono (p := q1) hf1; simpa [powerSum, add_comm] using h
          have hqrm_2 : (q2 + 1) * q2 ^ f2 ≤ powerSum q2 f2 * q2 := by
            have h := powerSum_ratio_mono (p := q2) hf2; simpa [powerSum, add_comm] using h
          have hqrm_3 : (q3 + 1) * q3 ^ f3 ≤ powerSum q3 f3 * q3 := by
            have h := powerSum_ratio_mono (p := q3) hf3; simpa [powerSum, add_comm] using h
          have hqrm_4 : (q4 + 1) * q4 ^ f4 ≤ powerSum q4 f4 * q4 := by
            have h := powerSum_ratio_mono (p := q4) hf4; simpa [powerSum, add_comm] using h
          have hq4_ratio := bound_mul (bound_mul (bound_mul hqrm_1 hqrm_2) hqrm_3) hqrm_4
          have hall_ratio := bound_mul hB0_ratio hq4_ratio
          have hdef_in : 33696 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) * m4 < 2 * B0 * (q1 * q2 * q3 * q4) * m4 := by
            calc _ = (33696 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1))) * (m0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4)) := by dsimp [m4, m3, m2, m1]; ring
              _ ≤ (S0 * (powerSum q1 f1 * powerSum q2 f2 * powerSum q3 f3 * powerSum q4 f4)) * (B0 * (q1 * q2 * q3 * q4)) := hall_ratio
              _ = sigma 1 m4 * (B0 * (q1 * q2 * q3 * q4)) := by rw [hsig_m4]; ring
              _ < (2 * m4) * (B0 * (q1 * q2 * q3 * q4)) := Nat.mul_lt_mul_of_pos_right hm4_def (Nat.mul_pos (by dsimp [B0]; decide) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hq1p.pos hq2p.pos) hq3p.pos) hq4p.pos))
              _ = 2 * B0 * (q1 * q2 * q3 * q4) * m4 := by ring
          have hdef_q := Nat.lt_of_mul_lt_mul_right hdef_in
          have hP := prod_four_lower_of_deficient hq1p.pos hq2p.pos hq3p.pos hq4p.pos (by dsimp [B0]; decide) hdef_q
          have hP_le : 66244674 ≤ q1 * q2 * q3 * q4 := by
            have h1 : (2 * B0 - 33696) ^ 4 * 66244674 ≤ 256 * 33696 ^ 4 := by dsimp [B0]; decide
            have h2 : (2 * B0 - 33696) ^ 4 * 66244674 ≤ (2 * B0 - 33696) ^ 4 * (q1 * q2 * q3 * q4) := le_trans h1 hP
            exact Nat.le_of_mul_le_mul_left h2 (by dsimp [B0]; decide)
          have hq_le_K4 : q1 * q2 * q3 * q4 ≤ K4 := by
            have h1 : q1 * q2 * q3 * q4 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := by gcongr
            calc q1 * q2 * q3 * q4 ≤ q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4 := h1
              _ ≤ K0 * (q1 ^ f1 * q2 ^ f2 * q3 ^ f3 * q4 ^ f4) := Nat.le_mul_of_pos_left _ hK0_pos
              _ = K4 := by dsimp [K4, K3, K2, K1]; ring
          exact le_trans hP_le hq_le_K4
        have hqle : q5 ≤ 857945620 := by
          apply pow_le_of_step (m := B0 * K4) (k := 1) _ (Nat.mul_le_mul_left B0 hKprev) (by dsimp [B0]; norm_num)
          have h1 : q5 ^ 1 ≤ q5 ^ f5 := by
            rw [pow_one]; exact hq5_p
          have h2 : B0 * K4 * q5 ^ 1 ≤ n := by
            rw [hn_B0KR]
            calc B0 * K4 * q5 ^ 1 ≤ B0 * K4 * (q5 ^ f5) := Nat.mul_le_mul_left _ h1
              _ = B0 * K5 := by dsimp [K5]; ring
          omega
        have hTle : T0 * 66244674 ≤ T0 * K4 := Nat.mul_le_mul_left T0 hKprev
        dsimp [C0, T0] at hTle ⊢; omega
      have hcov1 : Covered m1.properDivisors C0 (T0 * K1) := by
        simpa only [K1, mul_assoc] using cover_mul_fresh_pow hm0_pos hq1p.pos (by dsimp [C0]; decide) (hnd_cop hq1p hc1) hcov0 hq1_step f1
      have hcov2 : Covered m2.properDivisors C0 (T0 * K2) := by
        simpa only [K2, mul_assoc] using cover_mul_fresh_pow hm1_pos hq2p.pos (by dsimp [C0]; decide) (hnd_cop hq2p hc2) hcov1 hq2_step f2
      have hcov3 : Covered m3.properDivisors C0 (T0 * K3) := by
        simpa only [K3, mul_assoc] using cover_mul_fresh_pow hm2_pos hq3p.pos (by dsimp [C0]; decide) (hnd_cop hq3p hc3) hcov2 hq3_step f3
      have hcov4 : Covered m4.properDivisors C0 (T0 * K4) := by
        simpa only [K4, mul_assoc] using cover_mul_fresh_pow hm3_pos hq4p.pos (by dsimp [C0]; decide) (hnd_cop hq4p hc4) hcov3 hq4_step f4
      have hcov5 : Covered m5.properDivisors C0 (T0 * K5) := by
        simpa only [K5, mul_assoc] using cover_mul_fresh_pow hm4_pos hq5p.pos (by dsimp [C0]; decide) (hnd_cop hq5p hc5) hcov4 hq5_step f5
      have htail_ge : oddProd 25 5 ≤ tailProd ysR := by
        have hval_lo : TailValid 25 ysR := by
          simp only [TailValid, ysR, List.foldr_cons, List.foldr_nil]
          exact ⟨hq1_lo, by omega, hq1p, hq1o, hf1, hq2_lo, by omega, hq2p, hq2o, hf2, hq3_lo, by omega, hq3p, hq3o, hf3, hq4_lo, by omega, hq4p, hq4o, hf4, hq5_lo, by omega, hq5p, hq5o, hf5, trivial⟩
        simpa [ysR] using oddProd_le_tailProd hval_lo
      have hgood : GoodExcess C0 holesT (sigma 1 n - 2 * n) := by
        have hchk_all := cert_ok
        dsimp only [checkAll] at hchk_all
        have hb1 : 9 * 5 ^ e1 ≤ (limit / 20025225) / 391 := by
          have hdiv : (limit / 20025225) / 391 = limit / (20025225 * 391) := Nat.div_div_eq_div_mul _ _ _
          rw [hdiv]; apply (Nat.le_div_iff_mul_le (by decide)).mpr
          have h17 : 17 ≤ 17 ^ e2 := le_pow_of_pos (by decide) he2
          have h23 : 23 ≤ 23 ^ e3 := le_pow_of_pos (by decide) he3
          have h1 : (9 * 5 ^ e1) * (20025225 * 391) ≤ m0 * tailProd ysR := by
            have ht : 20025225 ≤ tailProd ysR := by simpa [oddProd] using htail_ge
            have hp : (9 * 5 ^ e1) * (17 ^ e2 * 23 ^ e3) = m0 := by dsimp [m0]; ring
            calc (9 * 5 ^ e1) * (20025225 * 391) = (9 * 5 ^ e1) * (17 * 23) * 20025225 := by ring
              _ ≤ (9 * 5 ^ e1) * (17 ^ e2 * 23 ^ e3) * tailProd ysR := Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul h17 h23)) ht
              _ = m0 * tailProd ysR := by rw [hp]
          exact le_trans h1 hlim
        have hs1 := scanPowers_sound (by decide : 0 < 5) he1 hb1 hchk_all
        have hdef1 : ¬ 2 * (9 * 5 ^ e1) ≤ 13 * powerSum 5 e1 := by
          have hsig : sigma 1 (9 * 5 ^ e1) = 13 * powerSum 5 e1 := by
            have h9 : sigma 1 (3 ^ 2) = 13 := by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)]; decide
            rw [show (9 : ℕ) = 3 ^ 2 by decide, sigma_mul_pow (by decide : (5 : ℕ).Coprime (3 ^ 2)) (by decide), h9]
          have hlt1 : 9 * 5 ^ e1 < n := by
            have ht : 20025225 ≤ tailProd ysR := by simpa [oddProd] using htail_ge
            have hgt : 1 < 17 ^ e2 * 23 ^ e3 * tailProd ysR :=
              lt_of_lt_of_le (lt_of_lt_of_le (lt_of_lt_of_le (by decide : 1 < 17) (le_pow_of_pos (by decide) he2)) (Nat.le_mul_of_pos_right _ (by positivity))) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 20025225) ht))
            calc 9 * 5 ^ e1 < (9 * 5 ^ e1) * (17 ^ e2 * 23 ^ e3 * tailProd ysR) := lt_mul_of_one_lt_right (by positivity) hgt
              _ = n := by rw [hn_eq]; dsimp [m0]; try ring
          have h1 := hdef_sub (9 * 5 ^ e1) ⟨17 ^ e2 * 23 ^ e3 * tailProd ysR, by rw [hn_eq]; dsimp [m0]; try ring⟩ hlt1
          rw [hsig] at h1; omega
        by_cases hfk1 : fastKill holesT (9 * 5 ^ e1) (13 * powerSum 5 e1) = true
        · have hg := goodExcess_of_fastKill (C := C0) (x := 17 ^ e2 * 23 ^ e3 * tailProd ysR) (y := powerSum 17 e2 * powerSum 23 e3 * tailSigma ysR) hfk1
          have h1 : 9 * 5 ^ e1 * (17 ^ e2 * 23 ^ e3 * tailProd ysR) = n := by rw [hn_eq]; dsimp [m0]; ring
          have h2 : 13 * powerSum 5 e1 * (powerSum 17 e2 * powerSum 23 e3 * tailSigma ysR) = sigma 1 n := by rw [hsig_eq]; dsimp [S0]; ring
          rwa [h1, h2] at hg
        rw [if_neg hdef1, if_neg hfk1] at hs1
        have hb2 : 9 * 5 ^ e1 * 17 ^ e2 ≤ (limit / 20025225) / 23 := by
          have hdiv : (limit / 20025225) / 23 = limit / (20025225 * 23) := Nat.div_div_eq_div_mul _ _ _
          rw [hdiv]; apply (Nat.le_div_iff_mul_le (by decide)).mpr
          have h23 : 23 ≤ 23 ^ e3 := le_pow_of_pos (by decide) he3
          have ht : 20025225 ≤ tailProd ysR := by simpa [oddProd] using htail_ge
          calc 9 * 5 ^ e1 * 17 ^ e2 * (20025225 * 23) = (9 * 5 ^ e1 * 17 ^ e2) * 23 * 20025225 := by ring
            _ ≤ (9 * 5 ^ e1 * 17 ^ e2) * 23 ^ e3 * tailProd ysR := Nat.mul_le_mul (Nat.mul_le_mul_left _ h23) ht
            _ = m0 * tailProd ysR := by dsimp [m0]; try ring
            _ ≤ limit := hlim
        have hs2 := scanPowers_sound (by decide : 0 < 17) he2 hb2 hs1
        have hdef2 : ¬ 2 * (9 * 5 ^ e1 * 17 ^ e2) ≤ 13 * powerSum 5 e1 * powerSum 17 e2 := by
          have hsig : sigma 1 (9 * 5 ^ e1 * 17 ^ e2) = 13 * powerSum 5 e1 * powerSum 17 e2 := by
            have h9 : sigma 1 (3 ^ 2) = 13 := by rw [powerSum_eq_sigma (by decide : Nat.Prime 3)]; decide
            have hcop17 : (17 : ℕ).Coprime (3 ^ 2 * 5 ^ e1) := coprime_mul_of_primes (by decide) (coprime_pow_of_ne (by decide) (by decide) (by decide))
            rw [show (9 : ℕ) = 3 ^ 2 by decide, sigma_mul_pow hcop17 (by decide), sigma_mul_pow (by decide : (5 : ℕ).Coprime (3 ^ 2)) (by decide), h9]
          have hlt2 : 9 * 5 ^ e1 * 17 ^ e2 < n := by
            have ht : 20025225 ≤ tailProd ysR := by simpa [oddProd] using htail_ge
            have hgt : 1 < 23 ^ e3 * tailProd ysR :=
              lt_of_lt_of_le (lt_of_lt_of_le (by decide : 1 < 23) (le_pow_of_pos (by decide) he3)) (Nat.le_mul_of_pos_right _ (lt_of_lt_of_le (by decide : 0 < 20025225) ht))
            calc 9 * 5 ^ e1 * 17 ^ e2 < (9 * 5 ^ e1 * 17 ^ e2) * (23 ^ e3 * tailProd ysR) := lt_mul_of_one_lt_right (by positivity) hgt
              _ = n := by rw [hn_eq]; dsimp [m0]; try ring
          have h1 := hdef_sub (9 * 5 ^ e1 * 17 ^ e2) ⟨23 ^ e3 * tailProd ysR, by rw [hn_eq]; dsimp [m0]; try ring⟩ hlt2
          rw [hsig] at h1; omega
        by_cases hfk2 : fastKill holesT (9 * 5 ^ e1 * 17 ^ e2) (13 * powerSum 5 e1 * powerSum 17 e2) = true
        · have hg := goodExcess_of_fastKill (C := C0) (x := 23 ^ e3 * tailProd ysR) (y := powerSum 23 e3 * tailSigma ysR) hfk2
          have h1 : 9 * 5 ^ e1 * 17 ^ e2 * (23 ^ e3 * tailProd ysR) = n := by rw [hn_eq]; dsimp [m0]; ring
          have h2 : 13 * powerSum 5 e1 * powerSum 17 e2 * (powerSum 23 e3 * tailSigma ysR) = sigma 1 n := by rw [hsig_eq]; dsimp [S0]; ring
          rwa [h1, h2] at hg
        rw [if_neg hdef2, if_neg hfk2] at hs2
        have hb3 : 9 * 5 ^ e1 * 17 ^ e2 * 23 ^ e3 ≤ limit / 20025225 := by
          apply (Nat.le_div_iff_mul_le (by decide)).mpr
          have ht : 20025225 ≤ tailProd ysR := by simpa [oddProd] using htail_ge
          calc 9 * 5 ^ e1 * 17 ^ e2 * 23 ^ e3 * 20025225 = m0 * 20025225 := by dsimp [m0]; try ring
            _ ≤ m0 * tailProd ysR := Nat.mul_le_mul_left m0 ht
            _ ≤ limit := hlim
        have hs3 := scanPowers_sound (by decide : 0 < 23) he3 hb3 hs2
        have hm0e : 9 * 5 ^ e1 * 17 ^ e2 * 23 ^ e3 = m0 := by dsimp [m0]; try ring
        have hS0e : 13 * powerSum 5 e1 * powerSum 17 e2 * powerSum 23 e3 = S0 := by dsimp [S0]; try ring
        rw [hm0e, hS0e] at hs3
        have hval_ct : TailValid 25 ysR := by
          simp only [TailValid, ysR, List.foldr_cons, List.foldr_nil]
          exact ⟨hq1_lo, by omega, hq1p, hq1o, hf1, hq2_lo, by omega, hq2p, hq2o, hf2, hq3_lo, by omega, hq3p, hq3o, hf3, hq4_lo, by omega, hq4p, hq4o, hf4, hq5_lo, by omega, hq5p, hq5o, hf5, trivial⟩
        have hcop_ys : ∀ y ∈ ysR, m0.Coprime y.1 := by
          intro y hy; simp only [ysR, List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl | rfl | rfl | rfl <;> exact hcop_m0 (by assumption) (by omega)
        have hres := checkTail_sound (kr := 5) (prev := 23) (by rfl) (by omega) (by decide) hval_ct hcop_ys hm0_pos hsig_m0 (by rw [← hn_eq]; exact hdef_sub) hlim (by rw [← hn_eq, ← hsig_eq]; exact habund) hs3
        rwa [← hn_eq, ← hsig_eq] at hres
      have hcovR : Covered n.properDivisors C0 (T0 * K5) := hn_mR.symm ▸ hcov5
      have hn_pos : 0 < n := hn_B0KR.symm ▸ Nat.mul_pos (by dsimp [B0]; decide) hK5_pos
      have hB0_dvd_n : B0 ∣ n := ⟨K5, hn_B0KR⟩
      have hp5_dvd_n : 5 ∣ n := (by dsimp [B0]; decide : 5 ∣ B0).trans hB0_dvd_n
      have hupper_half := excess_le_half_of_prime hweird.1 hprim (by decide : Nat.Prime 5) (by decide) hp5_dvd_n
      have hE_le : sigma 1 n - 2 * n ≤ T0 * K5 := by
        have hB0T : B0 ≤ 2 * T0 := by dsimp [B0, T0]; decide
        have h1 : n ≤ 2 * (T0 * K5) := by
          calc n = B0 * K5 := hn_B0KR
            _ ≤ (2 * T0) * K5 := Nat.mul_le_mul_right K5 hB0T
            _ = 2 * (T0 * K5) := mul_assoc 2 T0 K5
        omega
      have hsmallN : SmallCovered n C0 holesT := smallCovered_mono hB0_dvd_n hn_pos baseCoverAndSmall.2
      exact hweird.2 (pp_of_sum hweird.1 (sum_of_goodExcess hE_le hcovR hsmallN hgood))
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470S14T3

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1.H2 :=
  OMA.Erdos470S14T3.solve
