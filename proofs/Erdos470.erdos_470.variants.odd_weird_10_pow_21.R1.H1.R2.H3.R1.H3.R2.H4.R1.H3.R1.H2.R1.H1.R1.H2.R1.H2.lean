import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1

namespace OMA.Erdos470W2T2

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

private def properDivsFromFactors (initDs ps : List ℕ) (m : ℕ) : List ℕ :=
  let ds := ps.foldl (fun ds p => ds.flatMap fun d => [d, d * p]) initDs
  sortDivisors (ds.filter (· < m))

private def SmallCovered (m C : ℕ) (holes : List ℕ) : Prop :=
  ∀ x < C, x ∉ holes → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x

private def checkDivSet (initDs ps : List ℕ) (m prefLen C targetSum : ℕ) (holes : List ℕ) : Bool :=
  let ds := properDivsFromFactors initDs ps m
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

private lemma checkDivSet_sound {initDs ps : List ℕ} {m prefLen C targetSum : ℕ} {holes : List ℕ}
    (hchk : checkDivSet initDs ps m prefLen C targetSum holes = true) :
    Covered m.properDivisors C (targetSum - C) ∧ SmallCovered m C holes := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hsmall⟩, hgreedy⟩ := hchk
  set ds := properDivsFromFactors initDs ps m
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

private def HalfCover (C m : ℕ) : Prop :=
  ∃ T, m ≤ 2 * T ∧ Covered m.properDivisors C T

private lemma HalfCover.mul_pow {C m p A : ℕ} (h : HalfCover C m) (hm : 0 < m) (hp : 0 < p)
    (hres : Residues m p A) (hstep : 2 * (p * C + A) ≤ m + 2) (e : ℕ) :
    HalfCover C (m * p ^ e) := by
  obtain ⟨T, hT, hcov⟩ := h
  refine ⟨T * p ^ e, ?_, cover_mul_pow hm hp hres hcov (by omega) e⟩
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hT

private lemma HalfCover.mul_base_pow {C m m0 p A : ℕ} (h : HalfCover C m) (hm : 0 < m)
    (hp : 0 < p) (hbase : m0 ∣ m) (hres : Residues m0 p A)
    (hstep : 2 * (p * C + A) ≤ m0 + 2) (e : ℕ) : HalfCover C (m * p ^ e) :=
  h.mul_pow hm hp (residues_mono hbase hm hres)
    (hstep.trans (Nat.add_le_add_right (Nat.le_of_dvd hm hbase) 2)) e

private lemma HalfCover.mul_new_pow {C m p : ℕ} (h : HalfCover C m) (hm : 0 < m) (hp : 0 < p)
    (hnp : ¬ p ∣ m) (hstep : (2 * C + 2) * p + 2 * C ≤ m) (e : ℕ) : HalfCover C (m * p ^ e) := by
  obtain ⟨T, hT, hcov⟩ := h
  have hT1 : C + p - 1 ≤ T := by
    have h1 : 2 * p ≤ (2 * C + 2) * p := Nat.mul_le_mul_right p (by omega)
    omega
  have hr := residues_of_cover hp hnp hT1 hcov
  have hlin : 2 * (p * C + (C + p - 1)) ≤ (2 * C + 2) * p + 2 * C := by
    have h1 : 2 * (p * C + (C + p - 1)) ≤ 2 * (p * C + C + p) := by omega
    have h2 : 2 * (p * C + C + p) = (2 * C + 2) * p + 2 * C := by ring
    omega
  exact HalfCover.mul_pow ⟨T, hT, hcov⟩ hm hp hr (by omega) e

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

private def limit : ℕ := 10 ^ 21 - 1

private def checkPowers (p baseSum bound : ℕ) (check : ℕ → ℕ → Bool) :
    ℕ → ℕ → ℕ → Bool
  | 0, m, _ => decide (bound < m)
  | fuel + 1, m, S =>
    if bound < m then true
    else check m S && checkPowers p baseSum bound check fuel (m * p) (S * p + baseSum)

private def scanPowers (p m S bound first : ℕ) (check : ℕ → ℕ → Bool) : Bool :=
  checkPowers p S bound check 45 (m * p ^ first) (S * powerSum p first)

private def checkOddsBound (limA : ℕ) (check : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | first, fuel + 1 =>
    if limA < first * first then true
    else check first && checkOddsBound limA check (first + 2) fuel

private def admissible (p : ℕ) : Bool :=
  (p % 2 == 1) && (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) &&
    (p % 11 != 0) && (p % 13 != 0) && (p % 17 != 0) &&
    (p % 19 != 0) && (p % 23 != 0) && (p % 29 != 0)

private def GoodExcess (C : ℕ) (holes : List ℕ) (E : ℕ) : Prop :=
  C ≤ E ∨ E ∉ holes

private def wideExcess (C : ℕ) (holes : List ℕ) (m S : ℕ) : Bool :=
  decide (S ≤ 2 * m) || decide (2 * m + C ≤ S) || !(holes.any (· == S - 2 * m))

private def fastGcd : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, a, b => if b == 0 then a else fastGcd fuel b (a % b)

private lemma fastGcd_dvd : ∀ (fuel a b : ℕ), fastGcd fuel a b ∣ a ∧ fastGcd fuel a b ∣ b
  | 0, _, _ => ⟨one_dvd _, one_dvd _⟩
  | fuel + 1, a, b => by
    unfold fastGcd
    by_cases hb : b = 0
    · subst hb; simp
    · rw [if_neg (by simpa [beq_iff_eq] using hb)]
      have ⟨h1, h2⟩ := fastGcd_dvd fuel b (a % b)
      refine ⟨?_, h1⟩
      have h3 : fastGcd fuel b (a % b) ∣ b * (a / b) + a % b :=
        Nat.dvd_add (dvd_mul_of_dvd_left h1 _) h2
      rwa [Nat.div_add_mod] at h3

private def fastKill (holes : List ℕ) (A S : ℕ) : Bool :=
  let g := fastGcd 110 S (2 * A)
  holes.all (fun h => h % g != 0)

private def checkLast (C : ℕ) (holes : List ℕ) (r B S : ℕ) : Bool :=
  if 2 * B ≤ S then true
  else if fastKill holes B S then true
  else
    let k := S / (2 * B - S)
    (if r + 2 ≤ k ∧ admissible k = true ∧ B * k ≤ limit then
      wideExcess C holes (B * k) (S * (k + 1)) else true) &&
    (if r + 2 ≤ k + 1 ∧ admissible (k + 1) = true then
      scanPowers (k + 1) B S limit 2 (wideExcess C holes) else true)

private def checkDeficit (Dmin m S : ℕ) : Bool :=
  decide (2 * m ≤ S) || decide (S + Dmin ≤ 2 * m)

private def checkPrefix (C : ℕ) (holes : List ℕ) (Dmin qlast A S : ℕ) : Bool :=
  if 2 * A ≤ S then true
  else if S * (qlast + 2) * (qlast + 4) ≤ 2 * A * (qlast + 1) * (qlast + 3) then true
  else
    let D := 2 * A - S
    let near := S / D + 1
    let limA := limit / A
    let hi := 2 * S / D + 2
    let lo0 := max (qlast + 2) near
    let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
    decide (Dmin ≤ D) &&
    (if qlast + 2 ≤ near ∧ near * near ≤ limA ∧ admissible near = true then
      scanPowers near A S (limit / (near + 2)) 1 (checkDeficit Dmin) else true) &&
    (fastKill holes A S ||
      if hi < lo then true
      else
        checkOddsBound limA (fun r => if admissible r then
          scanPowers r A S (limit / (r + 2)) 1 (checkLast C holes r) else true)
          lo ((hi - lo) / 2 + 1))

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

private lemma checkOddsBound_sound {limA : ℕ} {check : ℕ → Bool} {first count i : ℕ}
    (h : checkOddsBound limA check first count = true) (hi : i < count)
    (hsq : (first + 2 * i) * (first + 2 * i) ≤ limA) :
    check (first + 2 * i) = true := by
  induction count generalizing first i with
  | zero => omega
  | succ count ih =>
    have hfirst : first * first ≤ limA :=
      (Nat.mul_le_mul (by omega) (by omega)).trans hsq
    simp only [checkOddsBound, if_neg hfirst.not_gt, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      rw [show first + 2 * (i + 1) = first + 2 + 2 * i by omega] at hsq ⊢
      exact ih h.2 (by omega) hsq

private lemma admissible_prime {p : ℕ} (hp : p.Prime) (hp29 : 29 < p) :
    admissible p = true := by
  have hmod (k : ℕ) (hk : 2 ≤ k) (hkp : k < p) : p % k ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  have h2 := hmod 2 (by decide) (by omega)
  simp only [admissible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨by omega, hmod 3 (by decide) (by omega)⟩,
    hmod 5 (by decide) (by omega)⟩, hmod 7 (by decide) (by omega)⟩,
    hmod 11 (by decide) (by omega)⟩, hmod 13 (by decide) (by omega)⟩,
    hmod 17 (by decide) (by omega)⟩, hmod 19 (by decide) (by omega)⟩,
    hmod 23 (by decide) (by omega)⟩, hmod 29 (by decide) (by omega)⟩

private lemma goodExcess_of_fastKill {C : ℕ} {holes : List ℕ} {A S x y : ℕ}
    (h : fastKill holes A S = true) :
    GoodExcess C holes (S * y - 2 * (A * x)) := by
  apply Or.inr
  intro hmem
  simp only [fastKill, List.all_eq_true, bne_iff_ne] at h
  have hne := h _ hmem
  have ⟨hS, hA⟩ := fastGcd_dvd 110 S (2 * A)
  have hgS : fastGcd 110 S (2 * A) ∣ S * y := dvd_mul_of_dvd_left hS y
  have hgA : fastGcd 110 S (2 * A) ∣ 2 * (A * x) := by
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left hA x
  exact hne (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hgS hgA))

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

private lemma one_prime_bound {B S p e : ℕ} (hp : 2 ≤ p) (hd : S < 2 * B)
    (hab : 2 * (B * p ^ e) < S * powerSum p e) : (2 * B - S) * (p - 1) < S := by
  have hpred : 0 < p - 1 := by omega
  have h : (2 * B) * (p - 1) < S * p := by
    apply Nat.lt_of_mul_lt_mul_right (a := p ^ e)
    calc
      (2 * B) * (p - 1) * p ^ e = (2 * (B * p ^ e)) * (p - 1) := by ring
      _ < (S * powerSum p e) * (p - 1) := Nat.mul_lt_mul_of_pos_right hab hpred
      _ = S * (powerSum p e * (p - 1)) := by ring
      _ ≤ S * (p * p ^ e) := Nat.mul_le_mul_left _ (powerSum_floor hp le_rfl _)
      _ = S * p * p ^ e := by ring
  have hp' : p - 1 + 1 = p := by omega
  have hs : S * (p - 1) + S = S * p := by
    calc
      _ = S * (p - 1 + 1) := by ring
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
    calc
      (2 * A) * (r - 1) ^ 2 * (r ^ f * s ^ g) =
          2 * (A * r ^ f * s ^ g) * (r - 1) ^ 2 := by ring
      _ < (S * powerSum r f * powerSum s g) * (r - 1) ^ 2 :=
        Nat.mul_lt_mul_of_pos_right hab (pow_pos hpred _)
      _ = S * ((powerSum r f * (r - 1)) * (powerSum s g * (r - 1))) := by ring
      _ ≤ S * ((r * r ^ f) * (r * s ^ g)) := Nat.mul_le_mul_left _ hmul
      _ = S * r ^ 2 * (r ^ f * s ^ g) := by ring
  have hr' : r ^ 2 = (r - 1) ^ 2 + (2 * r - 1) := by
    have h2r : 2 * r - 1 = 2 * (r - 1) + 1 := by omega
    have hrt : r = (r - 1) + 1 := by omega
    rw [h2r]
    conv_lhs => rw [hrt]
    ring
  have hfull : (2 * A - S) * (r - 1) ^ 2 + S * (r - 1) ^ 2 =
      (2 * A) * (r - 1) ^ 2 := by
    rw [← add_mul, Nat.sub_add_cancel hd.le]
  rw [hr', mul_add] at h
  omega

private lemma two_prime_bound {A S r s f g : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (hd : S < 2 * A) (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    (2 * A - S) * (r - 1) < 3 * S := by
  have h' := two_prime_sq_bound hr hrs hd hab
  apply Nat.lt_of_mul_lt_mul_right (a := r - 1)
  calc
    (2 * A - S) * (r - 1) * (r - 1) = (2 * A - S) * (r - 1) ^ 2 := by ring
    _ < S * (2 * r - 1) := h'
    _ ≤ S * (3 * (r - 1)) := Nat.mul_le_mul_left _ (by omega)
    _ = 3 * S * (r - 1) := by ring

private lemma two_prime_bound_tight {A S r s f g : ℕ} (hr : 3 ≤ r) (hrs : r ≤ s)
    (hd : S < 2 * A) (hab : 2 * (A * r ^ f * s ^ g) < S * powerSum r f * powerSum s g) :
    (2 * A - S) * (r - 2) < 2 * S := by
  have h' := two_prime_sq_bound (by omega : 2 ≤ r) hrs hd hab
  have hpoly : (2 * r - 1) * (r - 2) ≤ 2 * (r - 1) ^ 2 := by
    have hr1 : r - 1 = (r - 2) + 1 := by omega
    have h2r : 2 * r - 1 = 2 * (r - 2) + 3 := by omega
    rw [hr1, h2r]
    have heq : (2 * (r - 2) + 3) * (r - 2) + (r - 2) + 2 = 2 * ((r - 2) + 1) ^ 2 := by ring
    omega
  apply Nat.lt_of_mul_lt_mul_right (a := (r - 1) ^ 2)
  calc
    (2 * A - S) * (r - 2) * (r - 1) ^ 2 = (2 * A - S) * (r - 1) ^ 2 * (r - 2) := by ring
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
  calc
    2 * A * (q + 1) * (q + 3) * (r ^ f * s ^ g) =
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

private lemma checkLast_sound {C Dmin r B S s g : ℕ} {holes : List ℕ}
    (h : checkLast C holes r B S = true) (hCD : C ≤ Dmin)
    (hrs : r + 2 ≤ s) (hs : s.Prime) (hs29 : 29 < s)
    (hg : 1 ≤ g) (hd : S < 2 * B) (hD : Dmin ≤ 2 * B - S)
    (hsize : B * s ^ g ≤ limit) (hab : 2 * (B * s ^ g) < S * powerSum s g)
    (hfirst : 1 < g → S * (s + 1) < 2 * (B * s)) :
    GoodExcess C holes (S * powerSum s g - 2 * (B * s ^ g)) := by
  have hS : ¬ 2 * B ≤ S := Nat.not_le.mpr hd
  dsimp only [checkLast] at h
  rw [if_neg hS] at h
  by_cases hkill : fastKill holes B S = true
  · exact goodExcess_of_fastKill hkill
  rw [if_neg hkill] at h
  simp only [Bool.and_eq_true] at h
  have hsadm := admissible_prime hs hs29
  have hDpos : 0 < 2 * B - S := by omega
  by_cases hg1 : g = 1
  · subst g
    simp only [pow_one] at hsize hab ⊢
    rw [show powerSum s 1 = s + 1 by simp [powerSum, Nat.add_comm]] at hab ⊢
    by_cases hCE : C ≤ S * (s + 1) - 2 * (B * s)
    · exact Or.inl hCE
    have hsplit : 2 * (B * s) = (2 * B - S) * s + S * s := by
      rw [← add_mul, Nat.sub_add_cancel hd.le]
      ring
    have hsum : S * (s + 1) = S * s + S := by ring
    have hnext : (s + 1) * (2 * B - S) = (2 * B - S) * s + (2 * B - S) := by ring
    have hk : S / (2 * B - S) = s := div_eq_of_lower_upper hDpos
      (by rw [mul_comm]; omega) (by rw [hnext]; omega)
    rw [hk, if_pos ⟨hrs, hsadm, hsize⟩] at h
    exact goodExcess_of_wideExcess h.1 hab
  · have hb := one_prime_bound hs.two_le hd hab
    have hl := first_prime_deficit hd (hfirst (by omega : 1 < g))
    have hk : S / (2 * B - S) = s - 1 := div_eq_of_lower_upper hDpos
      (by rw [mul_comm]; exact hb.le)
      (by rwa [Nat.sub_add_cancel (by omega : 1 ≤ s), mul_comm])
    rw [hk, Nat.sub_add_cancel (by omega : 1 ≤ s)] at h
    have hcheck := h.2
    rw [if_pos ⟨hrs, hsadm⟩] at hcheck
    have hh := scanPowers_sound hs.pos (by omega : 2 ≤ g) hsize hcheck
    exact goodExcess_of_wideExcess hh hab

private lemma deficit_bound_of_ge {A S r : ℕ} (hr : 0 < r) (hd : S < 2 * A)
    (h : S ≤ (r - 1) * (2 * A - S)) (i : ℕ) :
    S * powerSum r i + (2 * A - S) ≤ 2 * (A * r ^ i) := by
  have h' : S + (2 * A - S) ≤ (2 * A - S) * r := by
    have heq : r - 1 + 1 = r := by omega
    calc
      _ ≤ (r - 1) * (2 * A - S) + (2 * A - S) := Nat.add_le_add_right h _
      _ = (2 * A - S) * (r - 1 + 1) := by ring
      _ = _ := by rw [heq]
  induction i with
  | zero => simp [powerSum]; omega
  | succ i ih =>
    calc
      S * powerSum r (i + 1) + (2 * A - S) =
          S * powerSum r i * r + (S + (2 * A - S)) := by rw [powerSum]; ring
      _ ≤ (S * powerSum r i + (2 * A - S)) * r := by
        rw [add_mul]
        exact Nat.add_le_add_left h' _
      _ ≤ (2 * (A * r ^ i)) * r := Nat.mul_le_mul_right _ ih
      _ = 2 * (A * r ^ (i + 1)) := by rw [pow_succ]; ring

private structure TailFacts (qlast A S r s f g : ℕ) : Prop where
  qLarge : 29 ≤ qlast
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

private lemma checkPrefix_sound {C Dmin qlast A S r s f g : ℕ} {holes : List ℕ}
    (h : checkPrefix C holes Dmin qlast A S = true) (hCD : C ≤ Dmin)
    (ht : TailFacts qlast A S r s f g) :
    Dmin ≤ 2 * A - S ∧ Dmin ≤ 2 * (A * r ^ f) - S * powerSum r f ∧
      GoodExcess C holes (S * powerSum r f * powerSum s g - 2 * (A * r ^ f * s ^ g)) := by
  let D := 2 * A - S
  let near := S / D + 1
  let limA := limit / A
  let hi := 2 * S / D + 2
  let lo0 := max (qlast + 2) near
  let lo := if lo0 % 2 == 0 then lo0 + 1 else lo0
  have hA := ht.deficientA
  have hD : 0 < D := by dsimp [D]; omega
  have hApos : 0 < A := by omega
  have hr29 : 29 < r := by have := ht.qLarge; have := ht.qr; omega
  have hs29 : 29 < s := by have := ht.rs; omega
  have hqr := ht.qr
  have hradm := admissible_prime ht.rPrime hr29
  have hceil := two_prime_abundancy_ceil (by have := ht.qLarge; omega : 1 ≤ qlast)
    ht.qr ht.rs ht.abundant
  have hrsq : r * r ≤ limA :=
    (Nat.le_div_iff_mul_le hApos).mpr (by simpa only [mul_comm A] using ht.prefix_size (k := r) le_rfl)
  have hloAr := first_prime_deficit hA ht.deficientAr
  have hkl : S / D < r := (Nat.div_lt_iff_lt_mul hD).mpr (by rw [mul_comm]; exact hloAr)
  have hnear_le : near ≤ r := by dsimp [near]; omega
  have hrhi : r ≤ hi := by
    have hp := two_prime_bound_tight (by omega : 3 ≤ r) (by have := ht.rs; omega)
      ht.deficientA ht.abundant
    have hdiv2 : r - 2 ≤ 2 * S / D :=
      (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hp.le)
    dsimp [hi]; omega
  unfold checkPrefix at h
  rw [if_neg hA.not_ge, if_neg hceil.not_ge] at h
  change ((decide (Dmin ≤ D) &&
      (if qlast + 2 ≤ near ∧ near * near ≤ limA ∧ admissible near = true then
        scanPowers near A S (limit / (near + 2)) 1 (checkDeficit Dmin) else true)) &&
      (fastKill holes A S ||
        if hi < lo then true
        else
          checkOddsBound limA (fun r => if admissible r then
            scanPowers r A S (limit / (r + 2)) 1 (checkLast C holes r) else true)
            lo ((hi - lo) / 2 + 1))) = true at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hDa, hnear⟩, hexcess⟩ := h
  have hDb : Dmin ≤ 2 * (A * r ^ f) - S * powerSum r f := by
    by_cases hrk : r = near
    · rw [← hrk, if_pos ⟨hqr, hrsq, hradm⟩] at hnear
      have hh := scanPowers_sound ht.rPrime.pos ht.fpos ht.six_size hnear
      simp only [checkDeficit, Bool.or_eq_true, decide_eq_true_eq] at hh
      have := ht.deficientB
      omega
    · have hk : S / D + 1 < r := by dsimp [near] at hrk; omega
      have hu : S ≤ (r - 1) * D := by
        have hlt : S / D < r - 1 := by omega
        exact ((Nat.div_lt_iff_lt_mul hD).mp hlt).le
      have hb := deficit_bound_of_ge ht.rPrime.pos hA hu f
      change S * powerSum r f + D ≤ 2 * (A * r ^ f) at hb
      omega
  refine ⟨hDa, hDb, ?_⟩
  rcases hexcess with hfk | hO
  · have hg := goodExcess_of_fastKill (C := C) (x := r ^ f * s ^ g)
      (y := powerSum r f * powerSum s g) hfk
    simpa only [mul_assoc] using hg
  · have hro : r % 2 = 1 := by
      simp only [admissible, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hradm
      exact hradm.1.1.1.1.1.1.1.1.1
    have hlo_le : lo ≤ r := by
      dsimp only [lo, lo0]
      split_ifs with hev
      · have hmod : max (qlast + 2) near % 2 = 0 := beq_iff_eq.mp hev
        have hmax : max (qlast + 2) near ≤ r := max_le hqr hnear_le
        omega
      · exact max_le hqr hnear_le
    have hlo_odd : lo % 2 = 1 := by
      dsimp only [lo]
      split_ifs with hev
      · have hmod : lo0 % 2 = 0 := beq_iff_eq.mp hev
        omega
      · have hmod : lo0 % 2 ≠ 0 := by intro hc; exact hev (beq_iff_eq.mpr hc)
        omega
    have hnotlt : ¬ hi < lo := by omega
    rw [if_neg hnotlt] at hO
    let i := (r - lo) / 2
    have hri : lo + 2 * i = r := by dsimp [i]; omega
    have hii : i < (hi - lo) / 2 + 1 := by dsimp [i]; omega
    have hscan := checkOddsBound_sound hO hii (by rw [hri]; exact hrsq)
    rw [hri, if_pos hradm] at hscan
    have hlast := scanPowers_sound ht.rPrime.pos ht.fpos ht.six_size hscan
    exact checkLast_sound hlast hCD ht.rs ht.sPrime hs29 ht.gpos ht.deficientB
      hDb ht.size ht.abundant ht.deficientBs

private lemma size_for_lift {C Dmin m S p : ℕ} (hDpos : 0 < Dmin)
    (hCD : (12 * C + 12) * m + (4 * C + 2) * Dmin ≤ Dmin * m)
    (hD : Dmin ≤ 2 * m - S) (hdef : S < 2 * m)
    (h : (2 * m - S) * (p - 1) < 3 * S) :
    (2 * C + 2) * p + 2 * C ≤ m := by
  have hDp : Dmin * (p - 1) < 6 * m := by
    have hh := Nat.mul_le_mul_right (p - 1) hD
    omega
  have hDp2 : Dmin * p ≤ 6 * m + Dmin := by
    cases p with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel] at hDp
      rw [mul_add, mul_one]
      omega
  have hmul : Dmin * ((2 * C + 2) * p + 2 * C) ≤ Dmin * m := by
    calc Dmin * ((2 * C + 2) * p + 2 * C)
        = (2 * C + 2) * (Dmin * p) + 2 * C * Dmin := by ring
      _ ≤ (2 * C + 2) * (6 * m + Dmin) + 2 * C * Dmin :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hDp2) _
      _ = (12 * C + 12) * m + (4 * C + 2) * Dmin := by ring
      _ ≤ Dmin * m := hCD
  exact Nat.le_of_mul_le_mul_left hmul hDpos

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
    calc
      p * v = p ^ ((k - 1) + 1) * u := by dsimp [v]; rw [pow_succ']; ring
      _ = n := by rw [hk1, hn]
  have hvpos : 0 < v := Nat.mul_pos (pow_pos hp.pos _) hu
  have hvlt : v < n := by
    have h5v : 5 * v ≤ p * v := Nat.mul_le_mul_right v hp5
    omega
  have hvdef : sigma 1 v < 2 * v := deficient_sigma (hd v (Nat.mem_properDivisors.mpr
    ⟨⟨p, by rw [← hv, mul_comm]⟩, hvlt⟩))
  have hcop := Nat.coprime_ordCompl hp ha.pos.ne'
  have hsig (e : ℕ) : sigma 1 (p ^ e * u) = powerSum p e * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime (hcop.pow_left e),
      powerSum_eq_sigma hp]
  have hsn := (congrArg (sigma 1) hn).symm.trans (hsig k)
  have hsv : sigma 1 v = powerSum p (k - 1) * sigma 1 u := hsig (k - 1)
  have hrec : powerSum p k = 1 + p * powerSum p (k - 1) := by
    rw [← hk1]
    simp only [powerSum, Nat.add_sub_cancel]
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

private lemma sum_of_goodExcess {n C T E : ℕ} {holes : List ℕ}
    (hET : E ≤ T) (hcov : Covered n.properDivisors C T)
    (hsmall : SmallCovered n C holes) (hgood : GoodExcess C holes E) :
    ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = E := by
  by_cases hC : C ≤ E
  · exact hcov E hC hET
  · rcases hgood with h | hnot
    · omega
    · exact hsmall E (by omega) hnot

private lemma ceil_mul_bound {A1 B1 A2 B2 C1 D1 C2 D2 : ℕ}
    (h1 : A1 * B1 ≤ C1 * D1) (h2 : A2 * B2 ≤ C2 * D2) :
    (A1 * A2) * (B1 * B2) ≤ (C1 * C2) * (D1 * D2) := by
  calc (A1 * A2) * (B1 * B2) = (A1 * B1) * (A2 * B2) := by ring
    _ ≤ (C1 * D1) * (C2 * D2) := Nat.mul_le_mul h1 h2
    _ = (C1 * C2) * (D1 * D2) := by ring


private def holesT2 : List ℕ := [2, 5, 6, 7, 8, 11, 15, 38]

private lemma baseCoverAndSmall :
    Covered (2607579 : ℕ).properDivisors 39 2230782 ∧ SmallCovered 2607579 39 holesT2 := by
  have h : checkDivSet [1, 3, 9, 27] [13, 17, 19, 23] 2607579 9 39 2230821 holesT2 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma baseHalfCover : HalfCover 39 2607579 :=
  ⟨2230782, by decide, baseCoverAndSmall.1⟩

private lemma res3 : Residues 2607579 3 14 :=
  checkResidues_sound (ds := [1, 13]) (by decide)

private lemma res13 : Residues 2607579 13 37 :=
  checkResidues_sound (ds := [1, 3, 9, 17, 19]) (by decide)

private lemma res17 : Residues 2607579 17 41 :=
  checkResidues_sound (ds := [1, 3, 9, 13, 19]) (by decide)

private lemma res19 : Residues 2607579 19 43 :=
  checkResidues_sound (ds := [1, 3, 9, 13, 17]) (by decide)

private lemma res23 : Residues 2607579 23 61 :=
  checkResidues_sound (ds := [1, 3, 9, 13, 17, 19]) (by decide)

private def checkHead (q : ℕ) : Bool :=
  let bound := limit / ((q + 2) * (q + 2))
  scanPowers 3 1 1 (bound / (13 * 17 * 19 * 23 * q)) 3 fun m S =>
    scanPowers 13 m S (bound / (17 * 19 * 23 * q)) 1 fun m S =>
      scanPowers 17 m S (bound / (19 * 23 * q)) 1 fun m S =>
        scanPowers 19 m S (bound / (23 * q)) 1 fun m S =>
          scanPowers 23 m S (bound / q) 1 fun m S =>
            scanPowers q m S bound 1 (checkPrefix 39 holesT2 1024 q)

set_option maxHeartbeats 8000000 in
private lemma checkQ_31 : checkHead 31 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma checkQ_37 : checkHead 37 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma checkQ_41 : checkHead 41 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma checkQ_43 : checkHead 43 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma checkQ_47 : checkHead 47 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma checkQ_53 : checkHead 53 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
private lemma checkQ_59 : checkHead 59 = true := by decide +kernel

private def validQs : List ℕ := [31, 37, 41, 43, 47, 53, 59]

private lemma checkHead_ok {q : ℕ} (hq : q ∈ validQs) : checkHead q = true := by
  simp only [validQs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact checkQ_31
  · exact checkQ_37
  · exact checkQ_41
  · exact checkQ_43
  · exact checkQ_47
  · exact checkQ_53
  · exact checkQ_59

private lemma q_mem_validQs {q : ℕ} (hlo : 31 ≤ q) (hhi : q < 61) (hp : q.Prime) :
    q ∈ validQs := by
  have hall : (List.range 61).all (fun x => decide (x < 31) || !decide x.Prime || validQs.any (· == x)) = true := by
    decide
  have h1 := List.all_eq_true.mp hall q (List.mem_range.mpr hhi)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not] at h1
  rcases h1 with (h | h) | h
  · omega
  · exact (h hp).elim
  · obtain ⟨y, hy, hyq⟩ := List.any_eq_true.mp h
    exact (beq_iff_eq.mp hyq) ▸ hy

private lemma halfCover_base_pows {a b c d e : ℕ}
    (ha : 3 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) (he : 1 ≤ e) :
    HalfCover 39 (3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d * 23 ^ e) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hc
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le he
  let m0 : ℕ := 2607579
  let m1 := m0 * 3 ^ a
  let m2 := m1 * 13 ^ b
  let m3 := m2 * 17 ^ c
  let m4 := m3 * 19 ^ d
  have hm0 : 0 < m0 := by decide
  have hm1 : 0 < m1 := Nat.mul_pos hm0 (pow_pos (by decide) _)
  have hm2 : 0 < m2 := Nat.mul_pos hm1 (pow_pos (by decide) _)
  have hm3 : 0 < m3 := Nat.mul_pos hm2 (pow_pos (by decide) _)
  have hm4 : 0 < m4 := Nat.mul_pos hm3 (pow_pos (by decide) _)
  have hd0 : m0 ∣ m0 := dvd_rfl
  have hd1 : m0 ∣ m1 := dvd_mul_right _ _
  have hd2 : m0 ∣ m2 := hd1.trans (dvd_mul_right _ _)
  have hd3 : m0 ∣ m3 := hd2.trans (dvd_mul_right _ _)
  have hd4 : m0 ∣ m4 := hd3.trans (dvd_mul_right _ _)
  have h1 := baseHalfCover.mul_base_pow hm0 (by decide) hd0 res3 (by decide) a
  have h2 := h1.mul_base_pow hm1 (by decide) hd1 res13 (by decide) b
  have h3 := h2.mul_base_pow hm2 (by decide) hd2 res17 (by decide) c
  have h4 := h3.mul_base_pow hm3 (by decide) hd3 res19 (by decide) d
  have h5 := h4.mul_base_pow hm4 (by decide) hd4 res23 (by decide) e
  have heq : m4 * 23 ^ e = 3 ^ (3 + a) * 13 ^ (1 + b) * 17 ^ (1 + c) * 19 ^ (1 + d) * 23 ^ (1 + e) := by
    dsimp [m4, m3, m2, m1, m0]
    simp only [pow_add, pow_one]
    ring
  exact heq ▸ h5

private lemma solve : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro xs ys ⟨hfa, hfold, hlen⟩ ⟨_hprimes, _hpw⟩ n hlt hweird hprim
  rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | _⟩⟩⟩⟩⟩
  · cases hfa
  · cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa
  · rcases hfa with _ | ⟨h0, hfa⟩
    rcases hfa with _ | ⟨h1, hfa⟩
    rcases hfa with _ | ⟨h2, hfa⟩
    rcases hfa with _ | ⟨h3, hfa⟩
    rcases hfa with _ | ⟨h4, _⟩
    rcases x0 with ⟨p3, a⟩; rcases x1 with ⟨p13, b⟩; rcases x2 with ⟨p17, c⟩
    rcases x3 with ⟨p19, d⟩; rcases x4 with ⟨p23, e⟩
    have hp3 : p3 = 3 := h0.2.1.symm; have ha : 3 ≤ a := h0.2.2.1
    have hp13 : p13 = 13 := h1.2.1.symm; have hb : 1 ≤ b := h1.2.2.1
    have hp17 : p17 = 17 := h2.2.1.symm; have hc : 1 ≤ c := h2.2.2.1
    have hp19 : p19 = 19 := h3.2.1.symm; have hd : 1 ≤ d := h3.2.2.1
    have hp23 : p23 = 23 := h4.2.1.symm; have he : 1 ≤ e := h4.2.2.1
    subst hp3; subst hp13; subst hp17; subst hp19; subst hp23
    rcases ys with _ | ⟨y1, _ | ⟨y2, _ | ⟨y3, _ | _⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · rcases y1 with ⟨q, eq⟩; rcases y2 with ⟨r, f⟩; rcases y3 with ⟨s, g⟩
      simp only [List.foldr_cons, List.foldr_nil] at hfold
      rcases hfold with ⟨hq_lo, _, hqp, _, heq, hr_lo, _, hrp, _, hf, hs_lo, _, hsp, _, hg, _⟩
      let U := 3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d * 23 ^ e
      let A := U * q ^ eq
      let B := A * r ^ f
      let SU := powerSum 3 a * powerSum 13 b * powerSum 17 c * powerSum 19 d * powerSum 23 e
      let S := SU * powerSum q eq
      have hnprod : B * s ^ g = n := by
        dsimp only [n, B, A, U]
        simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
          List.prod_cons, List.prod_nil, mul_one]
        ring
      have hUpos : 0 < U :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
          (pow_pos (by decide) _) (pow_pos (by decide) _)) (pow_pos (by decide) _))
          (pow_pos (by decide) _)) (pow_pos (by decide) _)
      have hApos : 0 < A := Nat.mul_pos hUpos (pow_pos hqp.pos _)
      have hBpos : 0 < B := Nat.mul_pos hApos (pow_pos hrp.pos _)
      have hcopU_q : q.Coprime U := by
        dsimp only [U]
        exact coprime_mul_of_primes (coprime_mul_of_primes (coprime_mul_of_primes (coprime_mul_of_primes
          (coprime_pow_of_ne hqp (by decide) (by omega)) (coprime_pow_of_ne hqp (by decide) (by omega)))
          (coprime_pow_of_ne hqp (by decide) (by omega))) (coprime_pow_of_ne hqp (by decide) (by omega)))
          (coprime_pow_of_ne hqp (by decide) (by omega))
      have hcopA_r : r.Coprime A := by
        dsimp only [A, U]
        exact coprime_mul_of_primes (coprime_mul_of_primes (coprime_mul_of_primes (coprime_mul_of_primes
          (coprime_mul_of_primes (coprime_pow_of_ne hrp (by decide) (by omega))
            (coprime_pow_of_ne hrp (by decide) (by omega)))
          (coprime_pow_of_ne hrp (by decide) (by omega))) (coprime_pow_of_ne hrp (by decide) (by omega)))
          (coprime_pow_of_ne hrp (by decide) (by omega))) (coprime_pow_of_ne hrp hqp (by omega))
      have hcopB_s : s.Coprime B := by
        dsimp only [B, A, U]
        exact coprime_mul_of_primes (coprime_mul_of_primes (coprime_mul_of_primes (coprime_mul_of_primes
          (coprime_mul_of_primes (coprime_mul_of_primes (coprime_pow_of_ne hsp (by decide) (by omega))
            (coprime_pow_of_ne hsp (by decide) (by omega)))
          (coprime_pow_of_ne hsp (by decide) (by omega))) (coprime_pow_of_ne hsp (by decide) (by omega)))
          (coprime_pow_of_ne hsp (by decide) (by omega))) (coprime_pow_of_ne hsp hqp (by omega)))
          (coprime_pow_of_ne hsp hrp (by omega))
      have hsigU : sigma 1 U = SU := by
        dsimp only [U, SU]
        have h13 : (13 : ℕ).Coprime (3 ^ a) := coprime_pow_of_ne (by decide) (by decide) (by decide)
        have h17 : (17 : ℕ).Coprime (3 ^ a * 13 ^ b) :=
          coprime_mul_of_primes (coprime_pow_of_ne (by decide) (by decide) (by decide))
            (coprime_pow_of_ne (by decide) (by decide) (by decide))
        have h19 : (19 : ℕ).Coprime (3 ^ a * 13 ^ b * 17 ^ c) :=
          coprime_mul_of_primes (coprime_mul_of_primes
            (coprime_pow_of_ne (by decide) (by decide) (by decide))
            (coprime_pow_of_ne (by decide) (by decide) (by decide)))
            (coprime_pow_of_ne (by decide) (by decide) (by decide))
        have h23 : (23 : ℕ).Coprime (3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d) :=
          coprime_mul_of_primes (coprime_mul_of_primes (coprime_mul_of_primes
            (coprime_pow_of_ne (by decide) (by decide) (by decide))
            (coprime_pow_of_ne (by decide) (by decide) (by decide)))
            (coprime_pow_of_ne (by decide) (by decide) (by decide)))
            (coprime_pow_of_ne (by decide) (by decide) (by decide))
        rw [sigma_mul_pow h23 (by decide), sigma_mul_pow h19 (by decide),
          sigma_mul_pow h17 (by decide), sigma_mul_pow h13 (by decide),
          powerSum_eq_sigma (by decide)]
      have hsigA : sigma 1 A = S := by rw [show A = U * q ^ eq from rfl, sigma_mul_pow hcopU_q hqp, hsigU]
      have hsigB : sigma 1 B = S * powerSum r f := by
        rw [show B = A * r ^ f from rfl, sigma_mul_pow hcopA_r hrp, hsigA]
      have hsigN : sigma 1 n = S * powerSum r f * powerSum s g := by
        rw [← hnprod, sigma_mul_pow hcopB_s hsp, hsigB]
      have habForm : 2 * (B * s ^ g) < S * powerSum r f * powerSum s g := by
        rw [hnprod, ← hsigN]; exact abundant_sigma hweird.1
      have hq_lt61 : q < 61 := by
        by_contra hge
        have h1 := ceil_mul_bound (ceil_mul_bound (ceil_mul_bound (ceil_mul_bound
          (powerSum_floor (b := 3) (by decide) le_rfl a)
          (powerSum_floor (b := 13) (by decide) le_rfl b))
          (powerSum_floor (b := 17) (by decide) le_rfl c))
          (powerSum_floor (b := 19) (by decide) le_rfl d))
          (powerSum_floor (b := 23) (by decide) le_rfl e)
        have h2 := ceil_mul_bound (ceil_mul_bound
          (powerSum_floor (p := q) (b := 61) (by decide) (by omega) eq)
          (powerSum_floor (p := r) (b := 63) (by decide) (by omega) f))
          (powerSum_floor (p := s) (b := 65) (by decide) (by omega) g)
        have hall := ceil_mul_bound h1 h2
        have hlhs : S * powerSum r f * powerSum s g * (2 * 12 * 16 * 18 * 22 * (60 * 62 * 64)) ≤
            3 * 13 * 17 * 19 * 23 * (61 * 63 * 65) * (B * s ^ g) := by
          dsimp only [B, A, U, S, SU] at hall ⊢
          calc _ = (powerSum 3 a * powerSum 13 b * powerSum 17 c * powerSum 19 d * powerSum 23 e *
              (powerSum q eq * powerSum r f * powerSum s g)) *
              (2 * 12 * 16 * 18 * 22 * (60 * 62 * 64)) := by ring
            _ ≤ (3 * 13 * 17 * 19 * 23 * (61 * 63 * 65)) *
              (3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d * 23 ^ e * (q ^ eq * r ^ f * s ^ g)) := hall
            _ = _ := by ring
        have hlt2 : 2 * (B * s ^ g) * (2 * 12 * 16 * 18 * 22 * (60 * 62 * 64)) <
            3 * 13 * 17 * 19 * 23 * (61 * 63 * 65) * (B * s ^ g) :=
          lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right habForm (by decide)) hlhs
        have hbad : 3 * 13 * 17 * 19 * 23 * (61 * 63 * 65) ≤
            2 * (2 * 12 * 16 * 18 * 22 * (60 * 62 * 64)) := by decide
        have hBsg : 0 < B * s ^ g := Nat.mul_pos hBpos (pow_pos hsp.pos _)
        have hle2 := Nat.mul_le_mul_right (B * s ^ g) hbad
        have heq1 : 2 * (B * s ^ g) * (2 * 12 * 16 * 18 * 22 * (60 * 62 * 64)) =
            2 * (2 * 12 * 16 * 18 * 22 * (60 * 62 * 64)) * (B * s ^ g) := by ring
        omega
      have hqValid : q ∈ validQs := q_mem_validQs hq_lo hq_lt61 hqp
      have hsPow : s ≤ s ^ g := le_pow_of_pos hsp.pos hg
      have hBn : B < n := by
        rw [← hnprod]
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left (hsp.one_lt.trans_le hsPow) hBpos
      have hdef (m : ℕ) (hm : m ∣ B) : sigma 1 m < 2 * m :=
        deficient_sigma (hprim m (Nat.mem_properDivisors.mpr
          ⟨hm.trans ⟨s ^ g, hnprod.symm⟩, (Nat.le_of_dvd hBpos hm).trans_lt hBn⟩))
      have hdefA : S < 2 * A := by rw [← hsigA]; exact hdef A (dvd_mul_right _ _)
      have hdefAr : S * (r + 1) < 2 * (A * r) := by
        have hdiv : A * r ∣ B := by simpa only [pow_one] using mul_dvd_mul_left A (pow_dvd_pow r hf)
        have hval : sigma 1 (A * r) = S * (r + 1) := by
          have h := sigma_mul_pow (e := 1) hcopA_r hrp
          simpa [powerSum, hsigA, add_comm] using h
        rw [← hval]; exact hdef _ hdiv
      have hdefB : S * powerSum r f < 2 * B := by rw [← hsigB]; exact hdef B dvd_rfl
      have hdefBs (hg1 : 1 < g) : S * powerSum r f * (s + 1) < 2 * (B * s) := by
        have hdiv : B * s ∣ n := by
          rw [← hnprod]; simpa only [pow_one] using mul_dvd_mul_left B (pow_dvd_pow s hg1.le)
        have hltBs : B * s < n := by
          rw [← hnprod]
          apply Nat.mul_lt_mul_of_pos_left _ hBpos
          simpa only [pow_one] using Nat.pow_lt_pow_right hsp.one_lt hg1
        have hval : sigma 1 (B * s) = S * powerSum r f * (s + 1) := by
          have h := sigma_mul_pow (e := 1) hcopB_s hsp
          simpa [powerSum, hsigB, add_comm] using h
        rw [← hval]
        exact deficient_sigma (hprim _ (Nat.mem_properDivisors.mpr ⟨hdiv, hltBs⟩))
      have hnlimit : n ≤ limit := Nat.le_sub_one_of_lt hlt
      have ht : TailFacts q A S r s f g :=
        ⟨by omega, hrp, hsp, hr_lo, hs_lo, hf, hg, hnprod.symm ▸ hnlimit,
          hdefA, hdefAr, hdefB, hdefBs, habForm⟩
      have hchk := checkHead_ok hqValid
      let bound := limit / ((q + 2) * (q + 2))
      have hbound : A ≤ bound :=
        (Nat.le_div_iff_mul_le (Nat.mul_pos (by omega) (by omega))).mpr (ht.prefix_size ht.qr)
      have hqPow := le_pow_of_pos hqp.pos heq
      have h23Pow := le_pow_of_pos (by decide : 0 < 23) he
      have h19Pow := le_pow_of_pos (by decide : 0 < 19) hd
      have h17Pow := le_pow_of_pos (by decide : 0 < 17) hc
      have h13Pow := le_pow_of_pos (by decide : 0 < 13) hb
      have hb3 : 1 * 3 ^ a ≤ bound / (13 * 17 * 19 * 23 * q) := by
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hqp.pos)).mpr
        rw [one_mul]
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          h13Pow h17Pow) h19Pow) h23Pow) hqPow
        have hle := Nat.mul_le_mul_left (3 ^ a) hmul
        exact (by simpa only [A, U, mul_assoc] using hle : 3 ^ a * (13 * 17 * 19 * 23 * q) ≤ A).trans hbound
      have hb13 : 1 * 3 ^ a * 13 ^ b ≤ bound / (17 * 19 * 23 * q) := by
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hqp.pos)).mpr
        rw [one_mul]
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h17Pow h19Pow) h23Pow) hqPow
        have hle := Nat.mul_le_mul_left (3 ^ a * 13 ^ b) hmul
        exact (by simpa only [A, U, mul_assoc] using hle : 3 ^ a * 13 ^ b * (17 * 19 * 23 * q) ≤ A).trans hbound
      have hb17 : 1 * 3 ^ a * 13 ^ b * 17 ^ c ≤ bound / (19 * 23 * q) := by
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hqp.pos)).mpr
        rw [one_mul]
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul h19Pow h23Pow) hqPow
        have hle := Nat.mul_le_mul_left (3 ^ a * 13 ^ b * 17 ^ c) hmul
        exact (by simpa only [A, U, mul_assoc] using hle : 3 ^ a * 13 ^ b * 17 ^ c * (19 * 23 * q) ≤ A).trans hbound
      have hb19 : 1 * 3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d ≤ bound / (23 * q) := by
        apply (Nat.le_div_iff_mul_le (Nat.mul_pos (by decide) hqp.pos)).mpr
        rw [one_mul]
        have hmul := Nat.mul_le_mul h23Pow hqPow
        have hle := Nat.mul_le_mul_left (3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d) hmul
        exact (by simpa only [A, U, mul_assoc] using hle : 3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d * (23 * q) ≤ A).trans hbound
      have hb23 : 1 * 3 ^ a * 13 ^ b * 17 ^ c * 19 ^ d * 23 ^ e ≤ bound / q := by
        apply (Nat.le_div_iff_mul_le hqp.pos).mpr
        rw [one_mul]
        exact (Nat.mul_le_mul_left U hqPow).trans hbound
      have h1 := scanPowers_sound (by decide : 0 < 3) ha hb3 hchk
      have h2 := scanPowers_sound (by decide : 0 < 13) hb hb13 h1
      have h3 := scanPowers_sound (by decide : 0 < 17) hc hb17 h2
      have h4 := scanPowers_sound (by decide : 0 < 19) hd hb19 h3
      have h5 := scanPowers_sound (by decide : 0 < 23) he hb23 h4
      have h6 := scanPowers_sound hqp.pos heq (by simpa only [one_mul] using hbound) h5
      simp only [one_mul] at h6
      obtain ⟨hDA, hDB, hE⟩ := checkPrefix_sound h6 (by decide) ht
      have hUge : 2607579 ≤ U := by
        have ha3 : 27 ≤ 3 ^ a := Nat.pow_le_pow_right (by decide : 0 < 3) ha
        have hmul := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          ha3 h13Pow) h17Pow) h19Pow) h23Pow
        exact le_trans (by decide) hmul
      have hUA : U ≤ A := Nat.le_mul_of_pos_right _ (pow_pos hqp.pos _)
      have hAB : A ≤ B := Nat.le_mul_of_pos_right _ (pow_pos hrp.pos _)
      have hstepR : (2 * 39 + 2) * r + 2 * 39 ≤ A :=
        size_for_lift (by decide) (by omega) hDA hdefA
          (two_prime_bound hrp.two_le (by omega) hdefA habForm)
      have hstepS : (2 * 39 + 2) * s + 2 * 39 ≤ B :=
        size_for_lift (by decide) (by omega) hDB hdefB
          (lt_of_lt_of_le (one_prime_bound hsp.two_le hdefB habForm)
            (Nat.le_mul_of_pos_left _ (by decide)))
      have hUc : HalfCover 39 U := halfCover_base_pows ha hb hc hd he
      have hAc : HalfCover 39 A := hUc.mul_new_pow hUpos hqp.pos
        (hqp.coprime_iff_not_dvd.mp hcopU_q) (by omega) eq
      have hBc : HalfCover 39 B := hAc.mul_new_pow hApos hrp.pos
        (hrp.coprime_iff_not_dvd.mp hcopA_r) hstepR f
      have hNc : HalfCover 39 n := hnprod ▸ hBc.mul_new_pow hBpos hsp.pos
        (hsp.coprime_iff_not_dvd.mp hcopB_s) hstepS g
      obtain ⟨T, hT, hcov⟩ := hNc
      have hbaseDvdU : 2607579 ∣ U := by
        have h3d : 27 ∣ 3 ^ a := pow_dvd_pow 3 ha
        have h13d : 13 ∣ 13 ^ b := by simpa only [pow_one] using pow_dvd_pow 13 hb
        have h17d : 17 ∣ 17 ^ c := by simpa only [pow_one] using pow_dvd_pow 17 hc
        have h19d : 19 ∣ 19 ^ d := by simpa only [pow_one] using pow_dvd_pow 19 hd
        have h23d : 23 ∣ 23 ^ e := by simpa only [pow_one] using pow_dvd_pow 23 he
        have hm := mul_dvd_mul (mul_dvd_mul (mul_dvd_mul (mul_dvd_mul h3d h13d) h17d) h19d) h23d
        exact (show (2607579 : ℕ) = 27 * 13 * 17 * 19 * 23 by decide) ▸ hm
      have hbaseDvdN : 2607579 ∣ n :=
        hbaseDvdU.trans ((dvd_mul_right U _).trans ((dvd_mul_right A _).trans ⟨s ^ g, hnprod.symm⟩))
      have h13dvdN : 13 ∣ n := (by decide : 13 ∣ 2607579).trans hbaseDvdN
      have hupper := excess_le_half_of_prime hweird.1 hprim (by decide : Nat.Prime 13) (by decide) h13dvdN
      have hsmallN : SmallCovered n 39 holesT2 :=
        smallCovered_mono hbaseDvdN hweird.1.pos baseCoverAndSmall.2
      rw [hnprod, ← hsigN] at hE
      exact hweird.2 (pp_of_sum hweird.1 (sum_of_goodExcess (by omega) hcov hsmallN hE))
    · simp at hlen
  · cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa with | cons _ hfa => cases hfa

end OMA.Erdos470W2T2

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := OMA.Erdos470W2T2.solve
