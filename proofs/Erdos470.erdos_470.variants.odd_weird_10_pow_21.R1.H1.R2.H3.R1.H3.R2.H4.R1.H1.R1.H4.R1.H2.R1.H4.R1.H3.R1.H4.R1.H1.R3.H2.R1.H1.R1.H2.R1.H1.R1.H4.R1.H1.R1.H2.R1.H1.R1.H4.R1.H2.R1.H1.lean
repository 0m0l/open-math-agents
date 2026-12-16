import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H4.R1.H1.R3.H2.R1.H1.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1.R1.H4.R1.H2.R1.H1:
closes [(3,2,true),(5,2,true),(11,2,false)] 195 5 (10^21) ->
closes [(3,2,true),(5,2,true),(11,2,false)] 181 5 (10^21).
Dispatches p1 >= 195 to premise leaving p1 in {181, 191, 193}.
Certifies HalfCover 23 + SmallCovered holes23=[2,7,22] on M0 = 27225, lifts across 11^(b-2),
p1^e1, p2^e2, p3^e3, p4^e4 using abundancy bounds p2 < 712, p3 < 712 and size bound on p4,
plus lastPrime_excess_le_22 + 4|sigma(C) forcing E in {2, 22} and 3,5 not dividing sigma(n),
then refutes all remaining tuples via kernel-verified decide+kernel checkAll_ok.
-/

namespace OMA.Erdos470S262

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
      intro x hx hm
      rcases Finset.mem_insert.mp hm with rfl | hxd
      · exact hnot hx
      · exact hdisj x (List.mem_cons_of_mem d hx) hxd
    have hrest := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hset : D ∪ (d :: rest).toFinset = insert d D ∪ rest.toFinset := by
      ext x; simp only [List.toFinset_cons, Finset.mem_union, Finset.mem_insert]
      tauto
    rw [hset, List.sum_cons, ← Nat.add_assoc]
    exact hrest

private lemma properDivisors_mono {m n : ℕ} (hmn : m ∣ n) (hn : 0 < n) :
    m.properDivisors ⊆ n.properDivisors := by
  intro d hd
  obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
  exact Nat.mem_properDivisors.mpr ⟨hdiv.trans hmn, hlt.trans_le (Nat.le_of_dvd hn hmn)⟩

private def SmallCovered (m C : ℕ) (holes : List ℕ) : Prop :=
  ∀ x, x < C → x ∉ holes → ∃ t ⊆ m.properDivisors, ∑ d ∈ t, d = x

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

private def holes23 : List ℕ := [2, 7, 22]

private def m0SmallDivs : List ℕ := [1, 3, 5, 9, 11, 15, 25, 33]

private def m0LargeDivs : List ℕ :=
  [45, 55, 75, 99, 121, 165, 225, 275, 363, 495, 605, 825, 1089, 1815, 2475, 3025, 5445, 9075]

private def m0AllDivs : List ℕ := m0SmallDivs ++ m0LargeDivs

private lemma m0All_ok :
    strictlyInc m0AllDivs = true ∧
    m0AllDivs.all (fun d => decide (d ∣ 27225 ∧ d < 27225)) = true ∧
    (List.range 23).all (fun x => holes23.elem x || (subsetMask m0SmallDivs).testBit x) = true ∧
    (List.range' 23 57).all (fun x => (subsetMask m0SmallDivs).testBit x) = true ∧
    checkGreedy 23 102 m0LargeDivs = true := by
  decide +kernel

private lemma baseCoverAndSmall :
    Covered (27225 : ℕ).properDivisors 23 26351 ∧ SmallCovered 27225 23 holes23 := by
  rcases m0All_ok with ⟨hinc, hdiv, hholes, hsmall, hgreedy⟩
  have hnd : m0AllDivs.Nodup := strictlyInc_nodup hinc
  have hnd_s : m0SmallDivs.Nodup := hnd.sublist (List.sublist_append_left _ _)
  have hnd_l : m0LargeDivs.Nodup := hnd.sublist (List.sublist_append_right _ _)
  have hdisj : ∀ d ∈ m0LargeDivs, d ∉ m0SmallDivs.toFinset := by
    intro d hd hmem
    have h1 := List.nodup_append.mp hnd
    exact h1.2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hsub_all : m0AllDivs.toFinset ⊆ (27225 : ℕ).properDivisors := by
    intro d hd
    have hd' : d ∈ m0AllDivs := List.mem_toFinset.mp hd
    have h1 := List.all_eq_true.mp hdiv d hd'
    simp only [decide_eq_true_eq] at h1
    exact Nat.mem_properDivisors.mpr h1
  have hsub_s : m0SmallDivs.toFinset ⊆ (27225 : ℕ).properDivisors := by
    intro d hd
    exact hsub_all (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp hd)))
  have hcov_s : Covered m0SmallDivs.toFinset 23 (102 - 23) := by
    intro x hx1 hx2
    have hmem : x ∈ List.range' 23 57 := List.mem_range'.mpr ⟨x - 23, by omega, by omega⟩
    have htb := List.all_eq_true.mp hsmall x hmem
    exact subsetSum_of_testBit hnd_s htb
  have hcov_all : Covered (m0SmallDivs.toFinset ∪ m0LargeDivs.toFinset) 23
      (102 + m0LargeDivs.sum - 23) :=
    checkGreedy_sound hgreedy hnd_l hdisj (by decide) hcov_s
  have hset_eq : m0SmallDivs.toFinset ∪ m0LargeDivs.toFinset = m0AllDivs.toFinset := by
    ext x; simp [m0AllDivs]
  have hsum_eq : 102 + m0LargeDivs.sum - 23 = 26351 := by decide
  refine ⟨?_, ?_⟩
  · intro x hx1 hx2
    rw [← hsum_eq] at hx2
    obtain ⟨t, ht, hsum⟩ := hcov_all x hx1 hx2
    rw [hset_eq] at ht
    exact ⟨t, ht.trans hsub_all, hsum⟩
  · intro x hx hnh
    have hmem : x ∈ List.range 23 := List.mem_range.mpr hx
    have h1 := List.all_eq_true.mp hholes x hmem
    simp only [Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at h1
    rcases h1 with hm | htb
    · exact absurd hm hnh
    · obtain ⟨t, ht, hsum⟩ := subsetSum_of_testBit hnd_s htb
      exact ⟨t, ht.trans hsub_s, hsum⟩

private lemma baseHalfCover : HalfCover 23 27225 :=
  ⟨26351, by decide, baseCoverAndSmall.1⟩

private def res11Divs : List ℕ := [1, 3, 5, 9, 15, 25, 45, 75, 225]

private lemma res11 : Residues 27225 11 35 :=
  checkResidues_sound (ds := res11Divs) (by decide +kernel)

private lemma halfCover_base_pows {b : ℕ} (hb : 2 ≤ b) : HalfCover 23 (9 * 25 * 11 ^ b) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
  have hm0 : (0 : ℕ) < 27225 := by decide
  have h1 := baseHalfCover.mul_base_pow hm0 (by decide) dvd_rfl res11 (by decide) b'
  have heq : 27225 * 11 ^ b' = 9 * 25 * 11 ^ (2 + b') := by
    simp only [pow_add]; ring
  exact heq ▸ h1

private def powerSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => 1 + p * powerSum p e

private lemma powerSum_eq_sum (p e : ℕ) :
    powerSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih =>
    rw [powerSum, ih, Finset.mul_sum, Finset.sum_range_succ' (fun i => p ^ i) (e + 1),
      pow_zero, Nat.add_comm 1]
    simp [pow_succ']

private lemma powerSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) = powerSum p e := by
  rw [sigma_one_apply_prime_pow hp, powerSum_eq_sum]

private lemma powerSum_pos (p e : ℕ) : 0 < powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ _ _ => simp [powerSum]

private lemma powerSum_ratio_mono {p k e : ℕ} (_hp : 0 < p) (hke : k ≤ e) :
    powerSum p k * p ^ e ≤ powerSum p e * p ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hke
  have h : ∀ m, powerSum p k * p ^ m ≤ powerSum p (k + m) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, powerSum, pow_succ]
      calc powerSum p k * (p ^ m * p) = p * (powerSum p k * p ^ m) := by ring
        _ ≤ p * powerSum p (k + m) := Nat.mul_le_mul_left p ih
        _ ≤ 1 + p * powerSum p (k + m) := Nat.le_add_left _ _
  rw [pow_add]
  calc powerSum p k * (p ^ k * p ^ m) = (powerSum p k * p ^ m) * p ^ k := by ring
    _ ≤ powerSum p (k + m) * p ^ k := Nat.mul_le_mul_right _ (h m)

private lemma sigma_mul_pow {m p e : ℕ} (h : p.Coprime m) (hp : p.Prime) :
    sigma 1 (m * p ^ e) = sigma 1 m * powerSum p e := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (h.pow_left e).symm, powerSum_eq_sigma hp]

private lemma coprime_mul_of_primes {p a b : ℕ} (ha : p.Coprime a) (hb : p.Coprime b) :
    p.Coprime (a * b) := ha.mul_right hb

private lemma coprime_pow_of_ne {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    p.Coprime (q ^ e) := ((Nat.coprime_primes hp hq).mpr hne).pow_right e

private lemma le_pow_of_pos {p e : ℕ} (hp : 0 < p) (he : 1 ≤ e) : p ≤ p ^ e := by
  simpa only [pow_one] using Nat.pow_le_pow_right hp he

private lemma deficient_sigma {m : ℕ} (h : m.Deficient) : sigma 1 m < 2 * m := by
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  unfold Nat.Deficient at h
  omega

private lemma abundant_sigma {m : ℕ} (h : m.Abundant) : 2 * m < sigma 1 m := by
  simpa only [sigma_one_apply] using Nat.abundant_iff_sum_divisors.mp h

private lemma pred_mul_powerSum_lt {p : ℕ} (hp : 0 < p) (e : ℕ) :
    (p - 1) * powerSum p e < p * p ^ e := by
  induction e with
  | zero =>
    simp only [powerSum, pow_zero, mul_one]
    omega
  | succ e ih =>
    rw [powerSum, pow_succ']
    have h1 : (p - 1) * (1 + p * powerSum p e) = p * ((p - 1) * powerSum p e) + (p - 1) := by ring
    have h2 : p * ((p - 1) * powerSum p e) + p ≤ p * (p * p ^ e) := by
      calc p * ((p - 1) * powerSum p e) + p
          = p * ((p - 1) * powerSum p e + 1) := by ring
        _ ≤ p * (p * p ^ e) := Nat.mul_le_mul_left p ih
    omega

private lemma pp_of_sum {n : ℕ} (ha : n.Abundant)
    (h : ∃ t ⊆ n.properDivisors, ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  obtain ⟨t, ht, hsum⟩ := h
  refine ⟨ha.pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  unfold Nat.Abundant at ha
  omega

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

private lemma covered_complement {C T : ℕ} (hC : 0 < C) (hcov : Covered C.properDivisors 23 T)
    (hSC_lt : sigma 1 C < 2 * C) (hSC_ge : 2 * C ≤ sigma 1 C + 96) (hCT : C ≤ 2 * T) :
    Covered C.properDivisors 23 (C - 119) := by
  intro x hx1 hx2
  by_cases hxT : x ≤ T
  · exact hcov x hx1 hxT
  · have htot : ∑ d ∈ C.properDivisors, d = sigma 1 C - C := by
      have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := C)
      rw [← sigma_one_apply] at h1
      omega
    have hy1 : 23 ≤ sigma 1 C - C - x := by omega
    have hy2 : sigma 1 C - C - x ≤ T := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (sigma 1 C - C - x) hy1 hy2
    refine ⟨C.properDivisors \ t, Finset.sdiff_subset, ?_⟩
    have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
    omega

private lemma lastPrime_excess_le_22 {C s h : ℕ} (hCbig : 1000000000 ≤ C) (hs : 199 ≤ s)
    (hh : 1 ≤ h) (hs_prime : s.Prime) (hnsC : ¬ s ∣ C) (_hCodd : C % 2 = 1)
    (hSC4 : 4 ∣ sigma 1 C) (hSCdef : sigma 1 C < 2 * C)
    (hcC : HalfCover 23 C)
    (hn_lt : C * s ^ h < 10 ^ 21)
    (hw : (C * s ^ h).Weird) (hdef : ∀ d ∈ (C * s ^ h).properDivisors, d.Deficient) :
    sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≤ 22 := by
  set n := C * s ^ h
  have hcop : s.Coprime C := hs_prime.coprime_iff_not_dvd.mpr hnsC
  have hsn : sigma 1 n = sigma 1 C * powerSum s h := by
    dsimp [n]; rw [sigma_mul_pow hcop hs_prime]
  have hsig_pos : 2 * n < sigma 1 n := abundant_sigma hw.1
  have h2le : 2 ≤ 2 * C - sigma 1 C := by
    obtain ⟨k, hk⟩ := hSC4
    omega
  by_cases hh2 : 2 ≤ h
  · have hs2 : s ^ 2 ≤ s ^ h := Nat.pow_le_pow_right hs_prime.pos hh2
    have hCs2 : C * s ^ 2 < 10 ^ 21 := (Nat.mul_le_mul_left C hs2).trans_lt hn_lt
    have hs_ub : s ≤ 1000000 := by
      by_contra hbig
      have h1 : 1000000000 * 1000001 ^ 2 ≤ C * s ^ 2 :=
        Nat.mul_le_mul hCbig (Nat.pow_le_pow_left (by omega) 2)
      have h2 : 10 ^ 21 ≤ 1000000000 * 1000001 ^ 2 := by decide
      omega
    have hstep : 48 * s + 46 ≤ C := by omega
    have hCn : HalfCover 23 n := hcC.mul_new_pow (by omega) hs_prime.pos hnsC hstep h
    obtain ⟨T, hT, hcov⟩ := hCn
    have hs_dvd : s ∣ n := dvd_mul_of_dvd_right (dvd_pow_self s (by omega)) C
    have hex_le := excess_le_half_of_prime hw.1 hdef hs_prime (by omega) hs_dvd
    by_contra h23
    obtain ⟨t, ht, hsum⟩ := hcov (sigma 1 n - 2 * n) (by omega) (by omega)
    exact hw.2 (pp_of_sum hw.1 ⟨t, ht, hsum⟩)
  · have hh1 : h = 1 := by omega
    subst hh1
    have hns : n = C * s := by dsimp [n]; ring
    have hsn1 : sigma 1 n = sigma 1 C * (s + 1) := by
      rw [hsn]; simp [powerSum, Nat.add_comm]
    have hE_eq : sigma 1 n - 2 * n = sigma 1 C - (2 * C - sigma 1 C) * s := by
      rw [hsn1, hns]
      have h1 : sigma 1 C * (s + 1) = sigma 1 C * s + sigma 1 C := by ring
      have h2 : (2 * C - sigma 1 C) * s + sigma 1 C * s = 2 * (C * s) := by
        rw [← add_mul, Nat.sub_add_cancel hSCdef.le]; ring
      omega
    by_cases hgap : 98 ≤ 2 * C - sigma 1 C
    · have hs_lt : 98 * s < 2 * C := by
        have h1 : (2 * C - sigma 1 C) * s < sigma 1 C := by omega
        have h2 : 98 * s ≤ (2 * C - sigma 1 C) * s := Nat.mul_le_mul_right s hgap
        omega
      have hstep : 48 * s + 46 ≤ C := by omega
      have hCn : HalfCover 23 n := hcC.mul_new_pow (by omega) hs_prime.pos hnsC hstep 1
      obtain ⟨T, hT, hcov⟩ := hCn
      have hs_dvd : s ∣ n := by rw [hns]; exact dvd_mul_left s C
      have hex_le := excess_le_half_of_prime hw.1 hdef hs_prime (by omega) hs_dvd
      by_contra h23
      obtain ⟨t, ht, hsum⟩ := hcov (sigma 1 n - 2 * n) (by omega) (by omega)
      exact hw.2 (pp_of_sum hw.1 ⟨t, ht, hsum⟩)
    · have hgap_le : 2 * C ≤ sigma 1 C + 96 := by
        obtain ⟨k, hk⟩ := hSC4
        omega
      obtain ⟨T, hT, hcovT⟩ := hcC
      have hcovC := covered_complement (by omega) hcovT hSCdef hgap_le hT
      have hC_dvd : C ∣ n := by rw [hns]; exact dvd_mul_right C s
      have hCn_pos : 0 < n := by rw [hns]; exact Nat.mul_pos (by omega) hs_prime.pos
      have hC_prop : C.properDivisors ⊆ n.properDivisors := properDivisors_mono hC_dvd hCn_pos
      set S := sigma 1 C
      set E := sigma 1 n - 2 * n
      have hprod_le : (2 * C - S) * s ≤ 96 * s := Nat.mul_le_mul_right s (by omega)
      have hprod_ge : 2 * s ≤ (2 * C - S) * s := Nat.mul_le_mul_right s h2le
      have hE_ub : E ≤ 2 * C - 119 := by
        change sigma 1 n - 2 * n ≤ 2 * C - 119
        omega
      by_contra h23
      by_cases hE1 : E ≤ C - 119
      · obtain ⟨t, ht, hsum⟩ := hcovC E (by omega) hE1
        exact hw.2 (pp_of_sum hw.1 ⟨t, ht.trans hC_prop, hsum⟩)
      · by_cases hE2 : C + 23 ≤ E
        · obtain ⟨t, ht, hsum⟩ := hcovC (E - C) (by omega) (by omega)
          have hC_mem : C ∈ n.properDivisors := by
            rw [hns]
            exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right C s, lt_mul_of_one_lt_right (by omega) hs_prime.one_lt⟩
          have hC_not : C ∉ t := fun hm => (Nat.mem_properDivisors.mp (ht hm)).2.ne rfl
          refine hw.2 (pp_of_sum hw.1 ⟨insert C t, Finset.insert_subset_iff.mpr ⟨hC_mem, ht.trans hC_prop⟩, ?_⟩)
          rw [Finset.sum_insert hC_not, hsum]; omega
        · have hs_big : 1000000 ≤ s := by omega
          have h2s : 2 * s ≤ C + 118 := by omega
          obtain ⟨t, ht, hsum⟩ := hcovC (E - s) (by omega) (by omega)
          have hs_mem : s ∈ n.properDivisors := by
            rw [hns]
            exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left s C, lt_mul_of_one_lt_left hs_prime.pos (by omega)⟩
          have hs_not : s ∉ t := fun hm => hnsC (Nat.mem_properDivisors.mp (ht hm)).1
          refine hw.2 (pp_of_sum hw.1 ⟨insert s t, Finset.insert_subset_iff.mpr ⟨hs_mem, ht.trans hC_prop⟩, ?_⟩)
          rw [Finset.sum_insert hs_not, hsum]; omega

private lemma excess_in_holes23 {C s h : ℕ} (hCbig : 1000000000 ≤ C) (hs : 199 ≤ s)
    (hh : 1 ≤ h) (hs_prime : s.Prime) (hnsC : ¬ s ∣ C) (_hCodd : C % 2 = 1)
    (hSC4 : 4 ∣ sigma 1 C) (hSCdef : sigma 1 C < 2 * C)
    (hcC : HalfCover 23 C) (hsmC : SmallCovered C 23 holes23)
    (hn_lt : C * s ^ h < 10 ^ 21)
    (hw : (C * s ^ h).Weird) (hdef : ∀ d ∈ (C * s ^ h).properDivisors, d.Deficient) :
    sigma 1 (C * s ^ h) - 2 * (C * s ^ h) = 2 ∨
      sigma 1 (C * s ^ h) - 2 * (C * s ^ h) = 22 := by
  have hle := lastPrime_excess_le_22 hCbig hs hh hs_prime hnsC _hCodd hSC4 hSCdef hcC hn_lt hw hdef
  have hcop : s.Coprime C := hs_prime.coprime_iff_not_dvd.mpr hnsC
  have hsn : sigma 1 (C * s ^ h) = sigma 1 C * powerSum s h := sigma_mul_pow hcop hs_prime
  have h2sig : 2 ∣ sigma 1 (C * s ^ h) := by
    rw [hsn]
    exact dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) hSC4) _
  have hE_even : (sigma 1 (C * s ^ h) - 2 * (C * s ^ h)) % 2 = 0 := by
    obtain ⟨k, hk⟩ := h2sig
    rw [hk, ← Nat.mul_sub_left_distrib, Nat.mul_mod_right]
  by_contra hnot
  have h23 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) < 23 := Nat.lt_succ_of_le hle
  have hne2 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≠ 2 := fun h => hnot (Or.inl h)
  have hne22 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≠ 22 := fun h => hnot (Or.inr h)
  have hne7 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≠ 7 := fun h => by
    rw [h] at hE_even; simp at hE_even
  have hnot_mem : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ∉ holes23 := by
    intro hmem
    simp only [holes23, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h2 | h7 | h22
    · exact hne2 h2
    · exact hne7 h7
    · exact hne22 h22
  have hCpos : 0 < C := Nat.lt_of_lt_of_le (by decide : 0 < 1000000000) hCbig
  have hsm_n : SmallCovered (C * s ^ h) 23 holes23 :=
    smallCovered_mono (dvd_mul_right C (s ^ h)) (Nat.mul_pos hCpos (pow_pos hs_prime.pos _)) hsmC
  obtain ⟨t, ht, hsum⟩ := hsm_n (sigma 1 (C * s ^ h) - 2 * (C * s ^ h)) h23 hnot_mem
  exact hw.2 (pp_of_sum hw.1 ⟨t, ht, hsum⟩)

private lemma ratio_mono {a b x y : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : 2 * b * y < a * (y + 1)) : 2 * b * x < a * (x + 1) := by
  have hcross : (y + 1) * x ≤ (x + 1) * y := by
    calc (y + 1) * x = x * y + x := by ring
      _ ≤ x * y + y := Nat.add_le_add_left hxy _
      _ = (x + 1) * y := by ring
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hmul : 2 * b * x * y < a * (x + 1) * y := by
    calc 2 * b * x * y = 2 * b * y * x := by ring
      _ < a * (y + 1) * x := Nat.mul_lt_mul_of_pos_right h hx
      _ = a * ((y + 1) * x) := by ring
      _ ≤ a * ((x + 1) * y) := Nat.mul_le_mul_left a hcross
      _ = a * (x + 1) * y := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ratio2_mono {a b x y : ℕ} (hx : 1 < x) (hxy : x ≤ y)
    (h : b * (y - 1) * (y + 1) < a * y * (y + 2)) :
    b * (x - 1) * (x + 1) < a * x * (x + 2) := by
  have hy : 1 < y := lt_of_lt_of_le hx hxy
  have hcross : (x - 1) * (x + 1) * (y * (y + 2)) ≤ (y - 1) * (y + 1) * (x * (x + 2)) := by
    have hd : (0 : ℤ) ≤ ((y : ℤ) - x) * (2 * x * y + y + x + 2) :=
      mul_nonneg (by omega) (by positivity)
    zify [hx.le, hy.le]
    linarith
  have hxpos : 0 < x * (x + 2) := by positivity
  have hmul : b * (x - 1) * (x + 1) * (y * (y + 2)) < a * x * (x + 2) * (y * (y + 2)) := by
    calc b * (x - 1) * (x + 1) * (y * (y + 2))
        = b * ((x - 1) * (x + 1) * (y * (y + 2))) := by ring
      _ ≤ b * ((y - 1) * (y + 1) * (x * (x + 2))) := Nat.mul_le_mul_left b hcross
      _ = (b * (y - 1) * (y + 1)) * (x * (x + 2)) := by ring
      _ < (a * y * (y + 2)) * (x * (x + 2)) := Nat.mul_lt_mul_of_pos_right h hxpos
      _ = a * x * (x + 2) * (y * (y + 2)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private def limit21 : ℕ := 10 ^ 21

private def adm11 (x : ℕ) : Bool :=
  x % 2 == 1 && x % 3 != 0 && x % 5 != 0 && x % 11 != 0

private lemma adm11_of_prime {x : ℕ} (hp : x.Prime) (hx : 13 ≤ x) : adm11 x = true := by
  have h2 : x % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have h3 : x % 3 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h3 <;> omega
  have h5 : x % 5 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h5 <;> omega
  have h11 : x % 11 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h1 | h11 <;> omega
  simp [adm11, h2, h3, h5, h11]

private def p23List : List ℕ :=
  [191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397,
   401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503,
   509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619,
   631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709]

private lemma prime_in_p23List {p : ℕ} (hp191 : 191 ≤ p) (hp709 : p ≤ 709) (hp : p.Prime) :
    p ∈ p23List := by
  have hall : (List.range' 191 519).all (fun x => !decide x.Prime || p23List.elem x) = true := by
    decide +kernel
  have hmem : p ∈ List.range' 191 519 := List.mem_range'.mpr ⟨p - 191, by omega, by omega⟩
  have h1 := List.all_eq_true.mp hall p hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.elem_eq_mem,
    decide_eq_true_eq] at h1
  exact h1.resolve_left (fun h => h hp)

private def checkH1 (C SC p5 : ℕ) : Bool :=
  let A2 := 2 * C - SC
  if A2 == 0 then true
  else
    let chk := fun E =>
      if SC ≤ E then false
      else if (SC - E) % A2 != 0 then true
      else
        let s := (SC - E) / A2
        !(p5 ≤ s && adm11 s && C * s < limit21)
    chk 2 && chk 22

private lemma checkH1_sound {C SC p5 s E : ℕ}
    (hchk : checkH1 C SC p5 = true) (hE : E = 2 ∨ E = 22)
    (hSC_lt : SC < 2 * C) (hE_le : E ≤ SC) (hs_lo : p5 ≤ s)
    (hadm : adm11 s = true) (hsize : C * s < limit21)
    (heq : SC * (s + 1) = 2 * (C * s) + E) : False := by
  unfold checkH1 at hchk
  have hA2_pos : 0 < 2 * C - SC := Nat.sub_pos_of_lt hSC_lt
  have hA2_ne : (2 * C - SC == 0) = false := beq_false_of_ne hA2_pos.ne'
  rw [if_neg (by simp [hA2_ne]), Bool.and_eq_true] at hchk
  have hA2_mul : (2 * C - SC) * s = SC - E := by
    zify [hSC_lt.le, hE_le] at heq ⊢
    linarith
  have hmod : (SC - E) % (2 * C - SC) = 0 := by
    rw [← hA2_mul, Nat.mul_mod_right]
  have hdiv : (SC - E) / (2 * C - SC) = s := by
    rw [← hA2_mul, Nat.mul_div_cancel_left _ hA2_pos]
  have hE_lt : E < SC := by
    rcases Nat.eq_or_lt_of_le hE_le with hEq | hLt
    · have hsub0 : SC - E = 0 := Nat.sub_eq_zero_of_le hEq.ge
      rw [hsub0, Nat.mul_eq_zero] at hA2_mul
      rcases hA2_mul with hz | hs0
      · exact absurd hz hA2_pos.ne'
      · subst hs0; simp [adm11] at hadm
    · exact hLt
  rcases hE with rfl | rfl
  · have h1 := hchk.1
    dsimp only at h1
    rw [if_neg (Nat.not_le.mpr hE_lt), if_neg (by simp [hmod])] at h1
    rw [hdiv] at h1
    simp [hs_lo, hadm, hsize] at h1
  · have h2 := hchk.2
    dsimp only at h2
    rw [if_neg (Nat.not_le.mpr hE_lt), if_neg (by simp [hmod])] at h2
    rw [hdiv] at h2
    simp [hs_lo, hadm, hsize] at h2

private def checkHge2Loop (C SC s pw ps5 : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if limit21 ≤ C * pw then true
    else
      let lhs := SC * ps5
      let rhs := 2 * C * pw
      (if lhs == rhs + 2 || lhs == rhs + 22 then false else true) &&
        checkHge2Loop C SC s (pw * s) (1 + s * ps5) fuel

private def checkHge2 (C SC r : ℕ) : Bool :=
  let A2 := 2 * C - SC
  if A2 == 0 then true
  else
    let s := SC / A2 + 1
    if s < r + 2 then true
    else if limit21 ≤ C * (s * s) then true
    else if !adm11 s then true
    else checkHge2Loop C SC s (s * s) (1 + s + s * s) 40

private lemma checkHge2Loop_sound {C SC s h E : ℕ}
    (hs_pos : 0 < s) (hE : E = 2 ∨ E = 22) (hsize : C * s ^ h < limit21)
    (heq : SC * powerSum s h = 2 * (C * s ^ h) + E) :
    ∀ fuel h0, h0 ≤ h → 2 ≤ h0 →
      checkHge2Loop C SC s (s ^ h0) (powerSum s h0) fuel = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hchk; simp [checkHge2Loop] at hchk
  | succ fuel ih =>
    intro h0 hle hh0 hchk
    unfold checkHge2Loop at hchk
    have hpow_le : s ^ h0 ≤ s ^ h := Nat.pow_le_pow_right hs_pos hle
    have hnot_lim : ¬ limit21 ≤ C * s ^ h0 := by
      exact Nat.not_le.mpr ((Nat.mul_le_mul_left C hpow_le).trans_lt hsize)
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    by_cases heqh : h0 = h
    · subst heqh
      have hbody := hchk.1
      have hcond : (SC * powerSum s h0 == 2 * C * s ^ h0 + 2 ||
          SC * powerSum s h0 == 2 * C * s ^ h0 + 22) = true := by
        rcases hE with rfl | rfl
        · simp [heq, mul_assoc]
        · simp [heq, mul_assoc]
      rw [if_pos hcond] at hbody
      exact Bool.false_ne_true hbody
    · have ih' := ih (h0 + 1) (by omega) (by omega)
      have hpw : s ^ h0 * s = s ^ (h0 + 1) := (pow_succ s h0).symm
      have hps : 1 + s * powerSum s h0 = powerSum s (h0 + 1) := rfl
      rw [hpw, hps] at hchk
      exact ih' hchk.2

private lemma checkHge2_sound {C SC r s h E : ℕ}
    (hchk : checkHge2 C SC r = true) (hE : E = 2 ∨ E = 22)
    (hSC_lt : SC < 2 * C) (hSC_big : 100 ≤ SC) (hh : 2 ≤ h)
    (hrs : r + 2 ≤ s) (hadm : adm11 s = true) (hr_big : 193 ≤ r)
    (hsize : C * s ^ h < limit21)
    (heq : SC * powerSum s h = 2 * (C * s ^ h) + E) : False := by
  unfold checkHge2 at hchk
  have hA2_pos : 0 < 2 * C - SC := Nat.sub_pos_of_lt hSC_lt
  have hA2_ne : (2 * C - SC == 0) = false := beq_false_of_ne hA2_pos.ne'
  rw [if_neg (by simp [hA2_ne])] at hchk
  have hs_lo : SC / (2 * C - SC) + 1 ≤ s := by
    have hlow : s ^ h + s ^ (h - 1) + 1 ≤ powerSum s h := by
      have hsub : ∀ k, 2 ≤ k → s ^ k + s ^ (k - 1) + 1 ≤ powerSum s k := by
        intro k hk
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
        have : ∀ e, s ^ (2 + e) + s ^ (2 + e - 1) + 1 ≤ powerSum s (2 + e) := by
          intro e
          induction e with
          | zero => simp [powerSum]; ring_nf; omega
          | succ e ihe =>
            have h1 : 2 + (e + 1) - 1 = 2 + e := by omega
            have h2 : powerSum s (2 + (e + 1)) = 1 + s * powerSum s (2 + e) := rfl
            rw [h1, h2, show s ^ (2 + (e + 1)) = s ^ (2 + e) * s by
              rw [show 2 + (e + 1) = (2 + e) + 1 by omega, pow_succ]]
            have h3 : s * (s ^ (2 + e) + s ^ (2 + e - 1) + 1) ≤ s * powerSum s (2 + e) :=
              Nat.mul_le_mul_left s ihe
            have hpow_eq : s * s ^ (2 + e - 1) = s ^ (2 + e) := by
              rw [mul_comm, ← pow_succ, show 2 + e - 1 + 1 = 2 + e by omega]
            have h4 : s ^ (2 + e) * s + s ^ (2 + e) + 1 ≤ 1 + s * (s ^ (2 + e) + s ^ (2 + e - 1) + 1) := by
              have hs1 : 1 ≤ s := by omega
              rw [mul_add, mul_add, mul_one, hpow_eq, mul_comm s (s ^ (2 + e))]
              omega
            omega
        exact this m
      exact hsub h hh
    have hmul : SC * (s ^ h + s ^ (h - 1) + 1) ≤ 2 * C * s ^ h + E :=
      (Nat.mul_le_mul_left SC hlow).trans (by rw [heq]; ring_nf; exact le_rfl)
    have h1 : SC * s ^ (h - 1) + (SC - E) ≤ (2 * C - SC) * s ^ h := by
      zify [hSC_lt.le, (by omega : E ≤ SC)] at hmul ⊢
      linarith
    have hgt : SC * s ^ (h - 1) < (2 * C - SC) * s ^ h := by omega
    have hpow_eq : s ^ h = s ^ (h - 1) * s := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    rw [hpow_eq, ← mul_assoc] at hgt
    have hlt_s : SC < (2 * C - SC) * s := Nat.lt_of_mul_lt_mul_left (by
      calc s ^ (h - 1) * SC = SC * s ^ (h - 1) := Nat.mul_comm _ _
        _ < (2 * C - SC) * s ^ (h - 1) * s := hgt
        _ = s ^ (h - 1) * ((2 * C - SC) * s) := by ring)
    exact Nat.div_lt_of_lt_mul hlt_s
  have hs_hi : s ≤ SC / (2 * C - SC) + 1 := by
    have hps_lt := pred_mul_powerSum_lt (by omega : 0 < s) h
    have h1 : (s - 1) * (2 * C * s ^ h + E) < SC * (s * s ^ h) := by
      rw [mul_assoc 2 C (s ^ h), ← heq]
      calc (s - 1) * (SC * powerSum s h) = SC * ((s - 1) * powerSum s h) := by ring
        _ < SC * (s * s ^ h) := (Nat.mul_lt_mul_left (by omega)).mpr hps_lt
    have h2 : 2 * C * (s - 1) * s ^ h < SC * s * s ^ h := by
      have hE0 : 0 ≤ (s - 1) * E := Nat.zero_le _
      zify at h1 hE0 ⊢
      nlinarith
    have h3 : 2 * C * (s - 1) < SC * s := Nat.lt_of_mul_lt_mul_right h2
    have h4 : (2 * C - SC) * (s - 1) < SC := by
      zify [hSC_lt.le, (by omega : 1 ≤ s)] at h3 ⊢
      linarith
    have h5 : s - 1 < SC / (2 * C - SC) + 1 := by
      rw [Nat.lt_succ_iff]
      exact (Nat.le_div_iff_mul_le hA2_pos).mpr (by rw [mul_comm]; exact h4.le)
    omega
  have hs_eq : SC / (2 * C - SC) + 1 = s := le_antisymm hs_lo hs_hi
  rw [hs_eq] at hchk
  have hns : ¬ s < r + 2 := by omega
  have hnot_lim : ¬ limit21 ≤ C * (s * s) := by
    have hs2 : s * s ≤ s ^ h := by
      rw [← sq]; exact Nat.pow_le_pow_right (by omega) hh
    exact Nat.not_le.mpr ((Nat.mul_le_mul_left C hs2).trans_lt hsize)
  rw [if_neg hns, if_neg hnot_lim, if_neg (by simp [hadm])] at hchk
  have hp2 : s * s = s ^ 2 := by ring
  have hps2 : 1 + s + s ^ 2 = powerSum s 2 := by simp [powerSum]; ring
  rw [hp2, hps2] at hchk
  exact checkHge2Loop_sound (by omega : 0 < s) hE hsize heq 40 2 hh le_rfl hchk

private def checkCNode (P4 S4 p4 : ℕ) : Bool :=
  if 2 * P4 ≤ S4 then true
  else if S4 % 3 == 0 || S4 % 5 == 0 then true
  else if 2 * P4 * (p4 + 1) ≥ S4 * (p4 + 2) then true
  else checkH1 P4 S4 (p4 + 2) && checkHge2 P4 S4 p4

private lemma checkCNode_sound {P4 S4 p4 p5 e5 E : ℕ}
    (hchk : checkCNode P4 S4 p4 = true)
    (hS4_lt : S4 < 2 * P4) (hS4_mod3 : S4 % 3 ≠ 0) (hS4_mod5 : S4 % 5 ≠ 0)
    (hab_p4 : 2 * P4 * (p4 + 1) < S4 * (p4 + 2))
    (hS4_big : 100 ≤ S4) (hE : E = 2 ∨ E = 22) (hE_le : E ≤ S4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true) (hp4_big : 193 ≤ p4)
    (hsize : P4 * p5 ^ e5 < limit21)
    (heq : S4 * powerSum p5 e5 = 2 * (P4 * p5 ^ e5) + E) : False := by
  unfold checkCNode at hchk
  have h3f : (S4 % 3 == 0) = false := beq_false_of_ne hS4_mod3
  have h5f : (S4 % 5 == 0) = false := beq_false_of_ne hS4_mod5
  rw [if_neg (Nat.not_le.mpr hS4_lt), if_neg (by simp [h3f, h5f]),
    if_neg (Nat.not_le.mpr hab_p4), Bool.and_eq_true] at hchk
  by_cases he5_1 : e5 = 1
  · subst he5_1
    have heq1 : S4 * (p5 + 1) = 2 * (P4 * p5) + E := by
      simpa [powerSum, Nat.add_comm] using heq
    exact checkH1_sound hchk.1 hE hS4_lt hE_le hp45 hadm5 (by simpa using hsize) heq1
  · exact checkHge2_sound hchk.2 hE hS4_lt hS4_big (by omega) hp45 hadm5 hp4_big hsize heq

private def checkE4 (P3 S3 p4 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e4 =>
    let P4 := P3 * p4 ^ e4
    if limit21 ≤ P4 * (p4 + 2) then true
    else checkCNode P4 (S3 * powerSum p4 e4) p4 && checkE4 P3 S3 p4 fuel (e4 + 1)

private lemma checkE4_sound {P3 S3 p4 e4 p5 e5 E : ℕ}
    (hS4_lt : S3 * powerSum p4 e4 < 2 * (P3 * p4 ^ e4))
    (hS4_mod3 : (S3 * powerSum p4 e4) % 3 ≠ 0)
    (hS4_mod5 : (S3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (P3 * p4 ^ e4) * (p4 + 1) < S3 * powerSum p4 e4 * (p4 + 2))
    (hS4_big : 100 ≤ S3 * powerSum p4 e4) (hE : E = 2 ∨ E = 22)
    (hE_le : E ≤ S3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true) (hp4_big : 193 ≤ p4)
    (hsize : P3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : S3 * powerSum p4 e4 * powerSum p5 e5 = 2 * (P3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ fuel e4_0, e4_0 ≤ e4 → 1 ≤ e4_0 → checkE4 P3 S3 p4 fuel e4_0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkE4] at h
  | succ fuel ih =>
    intro e4_0 hle he0 hchk
    unfold checkE4 at hchk
    have hnot_lim : ¬ limit21 ≤ P3 * p4 ^ e4_0 * (p4 + 2) := by
      have h1 : p4 ^ e4_0 ≤ p4 ^ e4 := Nat.pow_le_pow_right (by omega) hle
      have h2 : p4 + 2 ≤ p5 ^ e5 := hp45.trans (le_pow_of_pos (by omega) he5)
      have h3 : P3 * p4 ^ e4_0 * (p4 + 2) ≤ P3 * p4 ^ e4 * p5 ^ e5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left P3 h1) h2
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    by_cases heqe : e4_0 = e4
    · subst heqe
      exact checkCNode_sound hchk.1 hS4_lt hS4_mod3 hS4_mod5 hab_p4 hS4_big hE hE_le
        he5 hp45 hadm5 hp4_big hsize heq
    · exact ih (e4_0 + 1) (by omega) (by omega) hchk.2

private def p4Start (P3 S3 p3 : ℕ) : ℕ :=
  let r0 := S3 / (2 * P3 - S3) + 1
  let r1 := if r0 ≤ p3 + 2 then p3 + 2 else r0
  if r1 % 2 == 1 then r1 else r1 + 1

private def findP4Max (P3 S3 lo hi : ℕ) : ℕ → ℕ
  | 0 => lo
  | fuel + 1 =>
    if hi ≤ lo then lo
    else
      let mid := (lo + hi + 1) / 2
      if limit21 ≤ P3 * mid * (mid + 2) || S3 * mid * (mid + 2) ≤ 2 * P3 * (mid - 1) * (mid + 1) then
        findP4Max P3 S3 lo (mid - 1) fuel
      else
        findP4Max P3 S3 mid hi fuel

private def checkP4Wheel6 (P3 S3 p1 p2 p3 p4Max : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p4 =>
    if p4Max < p4 then
      (limit21 ≤ P3 * p4 * (p4 + 2) || S3 * p4 * (p4 + 2) ≤ 2 * P3 * (p4 - 1) * (p4 + 1))
    else
      (if p4 % 5 != 0 && p4 % 5 != 4 && p4 % 11 != 0 && p4 % p1 != 0 && p4 % p2 != 0 && p4 % p3 != 0 then
         checkH1 (P3 * p4) (S3 * (p4 + 1)) (p4 + 2)
       else true) &&
        checkP4Wheel6 P3 S3 p1 p2 p3 p4Max fuel (p4 + 6)

private def checkP4Small (P3 S3 p1 p2 p3 p4Max : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p4 =>
    if p4Max < p4 then
      (limit21 ≤ P3 * p4 * (p4 + 2) || S3 * p4 * (p4 + 2) ≤ 2 * P3 * (p4 - 1) * (p4 + 1))
    else if 1765 < p4 then
      let rem := p4 % 6
      let p4w := if rem == 1 then p4 else if rem == 3 then p4 + 4 else p4 + 2
      checkP4Wheel6 P3 S3 p1 p2 p3 p4Max 1000 p4w
    else
      (if adm11 p4 && p4 % p1 != 0 && p4 % p2 != 0 && p4 % p3 != 0 then
         (if p4 % 3 != 2 && p4 % 5 != 4 then checkCNode (P3 * p4) (S3 * (p4 + 1)) p4 else true) &&
         checkE4 P3 S3 p4 20 2
       else true) &&
        checkP4Small P3 S3 p1 p2 p3 p4Max fuel (p4 + 2)

private lemma checkP4Wheel6_sound {P3 S3 p1 p2 p3 p4Max p4 p5 E : ℕ}
    (hp4_big : 193 ≤ p4) (hp4_mod6 : p4 % 6 = 1)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (hS4_lt : S3 * (p4 + 1) < 2 * (P3 * p4))
    (hS4_mod5 : (S3 * (p4 + 1)) % 5 ≠ 0)
    (hS4_big : 100 ≤ S3 * (p4 + 1))
    (hab_p4_tail : 2 * P3 * (p4 - 1) * (p4 + 1) < S3 * p4 * (p4 + 2))
    (hE : E = 2 ∨ E = 22) (hE_le : E ≤ S3 * (p4 + 1))
    (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : P3 * p4 * p5 < limit21)
    (heq : S3 * (p4 + 1) * (p5 + 1) = 2 * (P3 * p4 * p5) + E) :
    ∀ fuel c4, c4 ≤ p4 → c4 % 6 = 1 → 193 ≤ c4 →
      checkP4Wheel6 P3 S3 p1 p2 p3 p4Max fuel c4 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [checkP4Wheel6] at h
  | succ fuel ih =>
    intro c4 hle hmod6 hc4_big hchk
    unfold checkP4Wheel6 at hchk
    by_cases hgt : p4Max < c4
    · rw [if_pos hgt] at hchk
      have hnot_lim : ¬ limit21 ≤ P3 * c4 * (c4 + 2) := by
        have h1 : c4 ≤ p4 := hle
        have h2 : c4 + 2 ≤ p5 := by omega
        have h3 : P3 * c4 * (c4 + 2) ≤ P3 * p4 * p5 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left P3 h1) h2
        omega
      have hnot_ab : ¬ S3 * c4 * (c4 + 2) ≤ 2 * P3 * (c4 - 1) * (c4 + 1) :=
        Nat.not_le.mpr (ratio2_mono (by omega : 1 < c4) hle hab_p4_tail)
      simp [hnot_lim, hnot_ab] at hchk
    · rw [if_neg hgt, Bool.and_eq_true] at hchk
      by_cases heqc : c4 = p4
      · subst heqc
        have hbody := hchk.1
        have hadm' := hadm4
        simp only [adm11, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hadm'
        have h5_4 : c4 % 5 ≠ 4 := by
          intro h4
          apply hS4_mod5
          have h5dvd : 5 ∣ c4 + 1 := Nat.dvd_of_mod_eq_zero (by omega)
          exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h5dvd _)
        have hcond : (c4 % 5 != 0 && c4 % 5 != 4 && c4 % 11 != 0 &&
            c4 % p1 != 0 && c4 % p2 != 0 && c4 % p3 != 0) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne]
          exact ⟨⟨⟨⟨⟨hadm'.1.2, h5_4⟩, hadm'.2⟩, hp41⟩, hp42⟩, hp43⟩
        rw [if_pos hcond] at hbody
        exact checkH1_sound hbody hE hS4_lt hE_le hp45 hadm5 (by simpa [mul_assoc] using hsize)
          (by simpa [mul_assoc] using heq)
      · have hle' : c4 + 6 ≤ p4 := by
          have hdvd : 6 ∣ p4 - c4 := (Nat.modEq_iff_dvd' hle).mp (hmod6.trans hp4_mod6.symm)
          obtain ⟨k, hk⟩ := hdvd
          have hk0 : k ≠ 0 := fun hz => by subst hz; omega
          omega
        exact ih (c4 + 6) hle' (by omega) (by omega) hchk.2

private lemma checkP4Small_sound {P3 S3 p1 p2 p3 p4Max p4 e4 p5 e5 E : ℕ}
    (hP3_big : 181650726675 ≤ P3) (hp4_big : 193 ≤ p4)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (he4 : 1 ≤ e4) (hS4_lt : S3 * powerSum p4 e4 < 2 * (P3 * p4 ^ e4))
    (hS4_mod3 : (S3 * powerSum p4 e4) % 3 ≠ 0) (hS4_mod5 : (S3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (P3 * p4 ^ e4) * (p4 + 1) < S3 * powerSum p4 e4 * (p4 + 2))
    (hab_p4_tail : 2 * P3 * (p4 - 1) * (p4 + 1) < S3 * p4 * (p4 + 2))
    (hS4_big : 100 ≤ S3 * powerSum p4 e4)
    (hE : E = 2 ∨ E = 22) (hE_le : E ≤ S3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : P3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : S3 * powerSum p4 e4 * powerSum p5 e5 = 2 * (P3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ fuel c4, c4 ≤ p4 → (p4 - c4) % 2 = 0 → c4 % 2 = 1 → 193 ≤ c4 →
      checkP4Small P3 S3 p1 p2 p3 p4Max fuel c4 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [checkP4Small] at h
  | succ fuel ih =>
    intro c4 hle hmod2 hc4_odd hc4_big hchk
    unfold checkP4Small at hchk
    by_cases hgt : p4Max < c4
    · rw [if_pos hgt] at hchk
      have hnot_lim : ¬ limit21 ≤ P3 * c4 * (c4 + 2) := by
        have h1 : c4 ≤ p4 ^ e4 := hle.trans (le_pow_of_pos (by omega) he4)
        have h2 : c4 + 2 ≤ p5 ^ e5 := (by omega : c4 + 2 ≤ p5).trans (le_pow_of_pos (by omega) he5)
        have h3 : P3 * c4 * (c4 + 2) ≤ P3 * p4 ^ e4 * p5 ^ e5 :=
          Nat.mul_le_mul (Nat.mul_le_mul_left P3 h1) h2
        omega
      have hnot_ab : ¬ S3 * c4 * (c4 + 2) ≤ 2 * P3 * (c4 - 1) * (c4 + 1) := by
        have h2 := ratio2_mono (by omega : 1 < c4) hle hab_p4_tail
        omega
      simp [hnot_lim, hnot_ab] at hchk
    · rw [if_neg hgt] at hchk
      by_cases hbig : 1765 < c4
      · rw [if_pos hbig] at hchk
        have hp4_1766 : 1766 ≤ p4 := by omega
        have he4_1 : e4 = 1 := by
          by_contra hne
          have he4_2 : 2 ≤ e4 := by omega
          have hpow4 : 1766 ^ 2 ≤ p4 ^ e4 :=
            (Nat.pow_le_pow_left hp4_1766 2).trans (Nat.pow_le_pow_right (by omega) he4_2)
          have hp5_1766 : 1766 ≤ p5 ^ e5 :=
            (by omega : 1766 ≤ p5).trans (le_pow_of_pos (by omega) he5)
          have h1 : 181650726675 * 1766 ^ 3 ≤ P3 * p4 ^ e4 * p5 ^ e5 := by
            calc 181650726675 * 1766 ^ 3 = 181650726675 * 1766 ^ 2 * 1766 := by ring
              _ ≤ P3 * p4 ^ e4 * p5 ^ e5 :=
                  Nat.mul_le_mul (Nat.mul_le_mul hP3_big hpow4) hp5_1766
          have h2 : limit21 ≤ 181650726675 * 1766 ^ 3 := by decide
          omega
        have he5_1 : e5 = 1 := by
          by_contra hne
          have he5_2 : 2 ≤ e5 := by omega
          have hp4_pow : 1766 ≤ p4 ^ e4 := hp4_1766.trans (le_pow_of_pos (by omega) he4)
          have hp5_pow : 1766 ^ 2 ≤ p5 ^ e5 :=
            (Nat.pow_le_pow_left (by omega : 1766 ≤ p5) 2).trans (Nat.pow_le_pow_right (by omega) he5_2)
          have h1 : 181650726675 * 1766 ^ 3 ≤ P3 * p4 ^ e4 * p5 ^ e5 := by
            calc 181650726675 * 1766 ^ 3 = 181650726675 * 1766 * 1766 ^ 2 := by ring
              _ ≤ P3 * p4 ^ e4 * p5 ^ e5 :=
                  Nat.mul_le_mul (Nat.mul_le_mul hP3_big hp4_pow) hp5_pow
          have h2 : limit21 ≤ 181650726675 * 1766 ^ 3 := by decide
          omega
        subst he4_1; subst he5_1
        have hp4_mod6 : p4 % 6 = 1 := by
          have hadm' := hadm4
          simp only [adm11, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hadm'
          have h3_2 : p4 % 3 ≠ 2 := by
            intro h2
            apply hS4_mod3
            have hps1 : powerSum p4 1 = p4 + 1 := by simp [powerSum, Nat.add_comm]
            rw [hps1]
            have h3d : 3 ∣ p4 + 1 := Nat.dvd_of_mod_eq_zero (by omega)
            exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right h3d _)
          have h3_0 := hadm'.1.1.2
          have h2_1 := hadm'.1.1.1
          omega
        set rem := c4 % 6
        set p4w := if rem == 1 then c4 else if rem == 3 then c4 + 4 else c4 + 2
        have hw_props : c4 ≤ p4w ∧ p4w ≤ p4 ∧ p4w % 6 = 1 := by
          have hc6 : rem = 1 ∨ rem = 3 ∨ rem = 5 := by dsimp [rem]; omega
          rcases hc6 with hr1 | hr3 | hr5
          · have hp4w : p4w = c4 := by dsimp [p4w]; rw [if_pos (by simp [hr1])]
            rw [hp4w]; exact ⟨le_rfl, hle, hr1⟩
          · have hp4w : p4w = c4 + 4 := by
              dsimp [p4w]; rw [if_neg (by simp [hr3]), if_pos (by simp [hr3])]
            rw [hp4w]; refine ⟨by omega, ?_, by omega⟩
            omega
          · have hp4w : p4w = c4 + 2 := by
              dsimp [p4w]; rw [if_neg (by simp [hr5]), if_neg (by simp [hr5])]
            rw [hp4w]; refine ⟨by omega, ?_, by omega⟩
            omega
        have hS4_1 : powerSum p4 1 = p4 + 1 := by simp [powerSum, Nat.add_comm]
        have hP4_1 : p4 ^ 1 = p4 := pow_one p4
        have hP5_1 : p5 ^ 1 = p5 := pow_one p5
        simp only [hS4_1, hP4_1] at hS4_lt hS4_big hE_le
        have hS4_mod5' : (S3 * (p4 + 1)) % 5 ≠ 0 := by simpa [hS4_1] using hS4_mod5
        have hps5_1 : powerSum p5 1 = p5 + 1 := by simp [powerSum, Nat.add_comm]
        simp only [hS4_1, hP4_1, hP5_1, hps5_1] at hsize heq
        exact checkP4Wheel6_sound (by omega) hp4_mod6 hadm4 hp41 hp42 hp43
          hS4_lt hS4_mod5' hS4_big hab_p4_tail hE hE_le hp45 hadm5 hsize heq
          1000 p4w hw_props.2.1 hw_props.2.2 (by omega) hchk
      · rw [if_neg hbig, Bool.and_eq_true] at hchk
        by_cases heqc : c4 = p4
        · subst heqc
          have hbody := hchk.1
          have hadm' := hadm4
          simp only [adm11, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hadm'
          have hcond : (adm11 c4 && c4 % p1 != 0 && c4 % p2 != 0 && c4 % p3 != 0) = true := by
            simp only [Bool.and_eq_true, bne_iff_ne]
            exact ⟨⟨⟨hadm4, hp41⟩, hp42⟩, hp43⟩
          rw [if_pos hcond, Bool.and_eq_true] at hbody
          by_cases he4_1 : e4 = 1
          · subst he4_1
            have h3n : c4 % 3 ≠ 2 := by
              intro h2
              apply hS4_mod3
              have hps1 : powerSum c4 1 = c4 + 1 := by simp [powerSum, Nat.add_comm]
              rw [hps1]
              exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _)
            have h5n : c4 % 5 ≠ 4 := by
              intro h4
              apply hS4_mod5
              have hps1 : powerSum c4 1 = c4 + 1 := by simp [powerSum, Nat.add_comm]
              rw [hps1]
              exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _)
            have hc1 : (c4 % 3 != 2 && c4 % 5 != 4) = true := by
              simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨h3n, h5n⟩
            have h1 := hbody.1
            rw [if_pos hc1] at h1
            have hps1 : powerSum c4 1 = c4 + 1 := by simp [powerSum, Nat.add_comm]
            have hp1 : c4 ^ 1 = c4 := pow_one c4
            simp only [hps1, hp1] at hS4_lt hS4_mod3 hS4_mod5 hab_p4 hS4_big hE_le hsize heq
            exact checkCNode_sound h1 hS4_lt hS4_mod3 hS4_mod5 hab_p4 hS4_big hE hE_le
              he5 hp45 hadm5 hp4_big hsize heq
          · have he4_2 : 2 ≤ e4 := by omega
            exact checkE4_sound hS4_lt hS4_mod3 hS4_mod5 hab_p4 hS4_big hE hE_le
              he5 hp45 hadm5 hp4_big hsize heq 20 2 he4_2 (by decide) hbody.2
        · exact ih (c4 + 2) (by omega) (by omega) (by omega) (by omega) hchk.2

private lemma ratio3_mono {a b x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (h : b * (y - 1) * (y + 1) * (y + 3) < a * y * (y + 2) * (y + 4)) :
    b * (x - 1) * (x + 1) * (x + 3) < a * x * (x + 2) * (x + 4) := by
  have hy : 1 ≤ y := le_trans hx hxy
  have c1 : (x - 1) * y ≤ (y - 1) * x := by zify [hx, hy]; nlinarith
  have c2 : (x + 1) * (y + 2) ≤ (y + 1) * (x + 2) := by zify; nlinarith
  have c3 : (x + 3) * (y + 4) ≤ (y + 3) * (x + 4) := by zify; nlinarith
  have hcross : (x - 1) * (x + 1) * (x + 3) * (y * (y + 2) * (y + 4)) ≤
      (y - 1) * (y + 1) * (y + 3) * (x * (x + 2) * (x + 4)) := by
    calc (x - 1) * (x + 1) * (x + 3) * (y * (y + 2) * (y + 4))
        = ((x - 1) * y) * ((x + 1) * (y + 2)) * ((x + 3) * (y + 4)) := by ring
      _ ≤ ((y - 1) * x) * ((y + 1) * (x + 2)) * ((y + 3) * (x + 4)) := by gcongr
      _ = (y - 1) * (y + 1) * (y + 3) * (x * (x + 2) * (x + 4)) := by ring
  have hpos : 0 < x * (x + 2) * (x + 4) := by positivity
  have hmul : b * (x - 1) * (x + 1) * (x + 3) * (y * (y + 2) * (y + 4)) <
      a * x * (x + 2) * (x + 4) * (y * (y + 2) * (y + 4)) := by
    calc b * (x - 1) * (x + 1) * (x + 3) * (y * (y + 2) * (y + 4))
        = b * ((x - 1) * (x + 1) * (x + 3) * (y * (y + 2) * (y + 4))) := by ring
      _ ≤ b * ((y - 1) * (y + 1) * (y + 3) * (x * (x + 2) * (x + 4))) := Nat.mul_le_mul_left b hcross
      _ = (b * (y - 1) * (y + 1) * (y + 3)) * (x * (x + 2) * (x + 4)) := by ring
      _ < (a * y * (y + 2) * (y + 4)) * (x * (x + 2) * (x + 4)) := Nat.mul_lt_mul_of_pos_right h hpos
      _ = a * x * (x + 2) * (x + 4) * (y * (y + 2) * (y + 4)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma ratio4_mono {a b x y : ℕ} (hx : 1 ≤ x) (hxy : x ≤ y)
    (h : b * (y - 1) * (y + 1) * (y + 3) * (y + 5) < a * y * (y + 2) * (y + 4) * (y + 6)) :
    b * (x - 1) * (x + 1) * (x + 3) * (x + 5) < a * x * (x + 2) * (x + 4) * (x + 6) := by
  have hy : 1 ≤ y := le_trans hx hxy
  have c1 : (x - 1) * y ≤ (y - 1) * x := by zify [hx, hy]; nlinarith
  have c2 : (x + 1) * (y + 2) ≤ (y + 1) * (x + 2) := by zify; nlinarith
  have c3 : (x + 3) * (y + 4) ≤ (y + 3) * (x + 4) := by zify; nlinarith
  have c4 : (x + 5) * (y + 6) ≤ (y + 5) * (x + 6) := by zify; nlinarith
  have hcross : (x - 1) * (x + 1) * (x + 3) * (x + 5) * (y * (y + 2) * (y + 4) * (y + 6)) ≤
      (y - 1) * (y + 1) * (y + 3) * (y + 5) * (x * (x + 2) * (x + 4) * (x + 6)) := by
    calc (x - 1) * (x + 1) * (x + 3) * (x + 5) * (y * (y + 2) * (y + 4) * (y + 6))
        = ((x - 1) * y) * ((x + 1) * (y + 2)) * ((x + 3) * (y + 4)) * ((x + 5) * (y + 6)) := by ring
      _ ≤ ((y - 1) * x) * ((y + 1) * (x + 2)) * ((y + 3) * (x + 4)) * ((y + 5) * (x + 6)) := by gcongr
      _ = (y - 1) * (y + 1) * (y + 3) * (y + 5) * (x * (x + 2) * (x + 4) * (x + 6)) := by ring
  have hpos : 0 < x * (x + 2) * (x + 4) * (x + 6) := by positivity
  have hmul : b * (x - 1) * (x + 1) * (x + 3) * (x + 5) * (y * (y + 2) * (y + 4) * (y + 6)) <
      a * x * (x + 2) * (x + 4) * (x + 6) * (y * (y + 2) * (y + 4) * (y + 6)) := by
    calc b * (x - 1) * (x + 1) * (x + 3) * (x + 5) * (y * (y + 2) * (y + 4) * (y + 6))
        = b * ((x - 1) * (x + 1) * (x + 3) * (x + 5) * (y * (y + 2) * (y + 4) * (y + 6))) := by ring
      _ ≤ b * ((y - 1) * (y + 1) * (y + 3) * (y + 5) * (x * (x + 2) * (x + 4) * (x + 6))) :=
          Nat.mul_le_mul_left b hcross
      _ = (b * (y - 1) * (y + 1) * (y + 3) * (y + 5)) * (x * (x + 2) * (x + 4) * (x + 6)) := by ring
      _ < (a * y * (y + 2) * (y + 4) * (y + 6)) * (x * (x + 2) * (x + 4) * (x + 6)) :=
          Nat.mul_lt_mul_of_pos_right h hpos
      _ = a * x * (x + 2) * (x + 4) * (x + 6) * (y * (y + 2) * (y + 4) * (y + 6)) := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private lemma p23List_inc : strictlyInc p23List = true := by decide +kernel

private def checkE3 (P2 S2 p1 p2 p3 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e3 =>
    let P3 := P2 * p3 ^ e3
    if limit21 ≤ P3 * (p3 + 2) * (p3 + 4) then true
    else
      let S3 := S2 * powerSum p3 e3
      (if S3 % 3 != 0 && S3 % 5 != 0 && 2 * P3 > S3 &&
          S3 * (p3 + 2) * (p3 + 4) > 2 * P3 * (p3 + 1) * (p3 + 3) then
         let s0 := p4Start P3 S3 p3
         let mx := findP4Max P3 S3 (s0 - 1) (s0 + 4000) 15
         checkP4Small P3 S3 p1 p2 p3 mx 1000 s0
       else true) && checkE3 P2 S2 p1 p2 p3 fuel (e3 + 1)

private def checkP3List (P2 S2 p1 p2 : ℕ) : List ℕ → Bool
  | [] => true
  | p3 :: rest =>
    if p3 ≤ p2 then checkP3List P2 S2 p1 p2 rest
    else if limit21 ≤ P2 * p3 * (p3 + 2) * (p3 + 4) then true
    else if S2 * p3 * (p3 + 2) * (p3 + 4) ≤ 2 * P2 * (p3 - 1) * (p3 + 1) * (p3 + 3) then true
    else checkE3 P2 S2 p1 p2 p3 20 1 && checkP3List P2 S2 p1 p2 rest

private def checkE2 (P1 S1 p1 p2 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e2 =>
    let P2 := P1 * p2 ^ e2
    if limit21 ≤ P2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true
    else
      let S2 := S1 * powerSum p2 e2
      (if S2 % 3 != 0 && S2 % 5 != 0 && 2 * P2 > S2 then
         checkP3List P2 S2 p1 p2 p23List
       else true) && checkE2 P1 S1 p1 p2 fuel (e2 + 1)

private def checkP2List (P1 S1 p1 : ℕ) : List ℕ → Bool
  | [] => true
  | p2 :: rest =>
    if p2 ≤ p1 then checkP2List P1 S1 p1 rest
    else if limit21 ≤ P1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) then true
    else if S1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤ 2 * P1 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) then true
    else checkE2 P1 S1 p1 p2 20 1 && checkP2List P1 S1 p1 rest

private def checkE1 (U SU p1 : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, e1 =>
    let P1 := U * p1 ^ e1
    if limit21 ≤ P1 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) then true
    else
      let S1 := SU * powerSum p1 e1
      (if S1 % 3 != 0 && S1 % 5 != 0 && 2 * P1 > S1 then
         checkP2List P1 S1 p1 p23List
       else true) && checkE1 U SU p1 fuel (e1 + 1)

private def checkBexp : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, b =>
    let U := 9 * 25 * 11 ^ b
    if limit21 ≤ U * 181 * 191 * 193 * 197 * 199 then true
    else
      let SU := 13 * 31 * powerSum 11 b
      (if SU % 3 != 0 && SU % 5 != 0 then
         [181, 191, 193].all (fun p1 => checkE1 U SU p1 20 1)
       else true) && checkBexp fuel (b + 1)

private lemma checkAll_ok : checkBexp 20 2 = true := by decide +kernel

private lemma checkE3_sound {P2 S2 p1 p2 p3 e3 p4 e4 p5 e5 E : ℕ}
    (hP3_big : 181650726675 ≤ P2 * p3 ^ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4_odd : p4 % 2 = 1) (hp3_big : 191 ≤ p3)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (hS3_lt : S2 * powerSum p3 e3 < 2 * (P2 * p3 ^ e3))
    (hS3_mod3 : (S2 * powerSum p3 e3) % 3 ≠ 0) (hS3_mod5 : (S2 * powerSum p3 e3) % 5 ≠ 0)
    (he4 : 1 ≤ e4) (hS4_lt : S2 * powerSum p3 e3 * powerSum p4 e4 < 2 * (P2 * p3 ^ e3 * p4 ^ e4))
    (hS4_mod3 : (S2 * powerSum p3 e3 * powerSum p4 e4) % 3 ≠ 0)
    (hS4_mod5 : (S2 * powerSum p3 e3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (P2 * p3 ^ e3 * p4 ^ e4) * (p4 + 1) <
      S2 * powerSum p3 e3 * powerSum p4 e4 * (p4 + 2))
    (hab_p4_tail : 2 * (P2 * p3 ^ e3) * (p4 - 1) * (p4 + 1) <
      S2 * powerSum p3 e3 * p4 * (p4 + 2))
    (hS4_big : 100 ≤ S2 * powerSum p3 e3 * powerSum p4 e4)
    (hE : E = 2 ∨ E = 22) (hE_le : E ≤ S2 * powerSum p3 e3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : P2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : S2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 =
      2 * (P2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ fuel e3_0, e3_0 ≤ e3 → 1 ≤ e3_0 → checkE3 P2 S2 p1 p2 p3 fuel e3_0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkE3] at h
  | succ fuel ih =>
    intro e3_0 hle he0 hchk
    unfold checkE3 at hchk
    have hnot_lim : ¬ limit21 ≤ P2 * p3 ^ e3_0 * (p3 + 2) * (p3 + 4) := by
      have h1 : p3 ^ e3_0 ≤ p3 ^ e3 := Nat.pow_le_pow_right (by omega) hle
      have h2 : p3 + 2 ≤ p4 ^ e4 := hp34.trans (le_pow_of_pos (by omega) he4)
      have h3 : p3 + 4 ≤ p5 ^ e5 := (by omega : p3 + 4 ≤ p5).trans (le_pow_of_pos (by omega) he5)
      have h4 : P2 * p3 ^ e3_0 * (p3 + 2) * (p3 + 4) ≤ P2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P2 h1) h2) h3
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    by_cases heqe : e3_0 = e3
    · subst heqe
      set P3 := P2 * p3 ^ e3_0
      set S3 := S2 * powerSum p3 e3_0
      have hab_p3_tail : 2 * P3 * (p3 + 1) * (p3 + 3) < S3 * (p3 + 2) * (p3 + 4) := by
        have h1 : 2 * P3 * (p4 - 1) * (p4 + 1) < S3 * p4 * (p4 + 2) := by simpa [mul_assoc] using hab_p4_tail
        have h2 := ratio2_mono (by omega : 1 < p3 + 2) hp34 h1
        simpa [mul_assoc] using h2
      have hcond : (S3 % 3 != 0 && S3 % 5 != 0 && 2 * P3 > S3 &&
          S3 * (p3 + 2) * (p3 + 4) > 2 * P3 * (p3 + 1) * (p3 + 3)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨⟨⟨hS3_mod3, hS3_mod5⟩, hS3_lt⟩, hab_p3_tail⟩
      have hbody := hchk.1
      rw [if_pos hcond] at hbody
      have hS3_p4 : S3 * (p4 + 1) < 2 * P3 * p4 := by
        have hm := powerSum_ratio_mono (by omega : 0 < p4) he4
        have hps1 : powerSum p4 1 = p4 + 1 := by simp [powerSum, Nat.add_comm]
        rw [hps1, pow_one] at hm
        have h1 : S3 * (p4 + 1) * p4 ^ e4 ≤ S3 * (powerSum p4 e4 * p4) := by
          calc S3 * (p4 + 1) * p4 ^ e4 = S3 * ((p4 + 1) * p4 ^ e4) := by ring
            _ ≤ S3 * (powerSum p4 e4 * p4) := Nat.mul_le_mul_left S3 hm
        have h2 : S3 * (powerSum p4 e4 * p4) < 2 * (P3 * p4 ^ e4) * p4 := by
          calc S3 * (powerSum p4 e4 * p4) = (S3 * powerSum p4 e4) * p4 := by ring
            _ < (2 * (P3 * p4 ^ e4)) * p4 := Nat.mul_lt_mul_of_pos_right hS4_lt (by omega)
        have hlt := h1.trans_lt h2
        have hL : S3 * (p4 + 1) * p4 ^ e4 = (S3 * (p4 + 1)) * p4 ^ e4 := by ring
        have hR : 2 * (P3 * p4 ^ e4) * p4 = (2 * P3 * p4) * p4 ^ e4 := by ring
        rw [hL, hR] at hlt
        exact Nat.lt_of_mul_lt_mul_right hlt
      have hdiv_p4 : S3 / (2 * P3 - S3) < p4 := by
        apply Nat.div_lt_of_lt_mul
        have h1 : (2 * P3 - S3) * p4 + S3 * p4 = 2 * P3 * p4 := by
          rw [← add_mul, Nat.sub_add_cancel hS3_lt.le]
        zify [hS3_lt.le] at h1 hS3_p4 ⊢
        linarith
      have hdiv_le : S3 / (2 * P3 - S3) + 1 ≤ p4 := hdiv_p4
      have hs0_bounds : p3 + 2 ≤ p4Start P3 S3 p3 ∧ p4Start P3 S3 p3 ≤ p4 ∧
          (p4 - p4Start P3 S3 p3) % 2 = 0 ∧ p4Start P3 S3 p3 % 2 = 1 := by
        set r0 := S3 / (2 * P3 - S3) + 1
        set r1 := if r0 ≤ p3 + 2 then p3 + 2 else r0
        have hr1_ge : p3 + 2 ≤ r1 := by dsimp [r1]; split_ifs <;> omega
        have hr1_le : r1 ≤ p4 := by dsimp [r1]; split_ifs <;> omega
        change p3 + 2 ≤ (if r1 % 2 == 1 then r1 else r1 + 1) ∧
          (if r1 % 2 == 1 then r1 else r1 + 1) ≤ p4 ∧
          (p4 - (if r1 % 2 == 1 then r1 else r1 + 1)) % 2 = 0 ∧
          (if r1 % 2 == 1 then r1 else r1 + 1) % 2 = 1
        rcases Nat.mod_two_eq_zero_or_one r1 with hm | hm
        · have hf : (r1 % 2 == 1) = false := by simp [hm]
          rw [if_neg (by simp [hf])]
          have hne : r1 ≠ p4 := fun heq => by rw [heq, hp4_odd] at hm; exact absurd hm (by decide)
          refine ⟨by omega, by omega, by omega, by omega⟩
        · have ht : (r1 % 2 == 1) = true := by simp [hm]
          rw [if_pos ht]
          exact ⟨hr1_ge, hr1_le, by omega, hm⟩
      exact checkP4Small_sound hP3_big (by omega) hadm4 hp41 hp42 hp43
        he4 hS4_lt hS4_mod3 hS4_mod5 hab_p4 hab_p4_tail hS4_big hE hE_le
        he5 hp45 hadm5 hsize heq 1000 (p4Start P3 S3 p3)
        hs0_bounds.2.1 hs0_bounds.2.2.1 hs0_bounds.2.2.2 (by omega) hbody
    · exact ih (e3_0 + 1) (by omega) (by omega) hchk.2

private lemma checkP3List_sound {P2 S2 p1 p2 p3 e3 p4 e4 p5 e5 E : ℕ}
    (hp23 : p2 + 2 ≤ p3) (hP3_big : 181650726675 ≤ P2 * p3 ^ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4_odd : p4 % 2 = 1) (hp3_big : 191 ≤ p3)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (he3 : 1 ≤ e3) (hS3_lt : S2 * powerSum p3 e3 < 2 * (P2 * p3 ^ e3))
    (hS3_mod3 : (S2 * powerSum p3 e3) % 3 ≠ 0) (hS3_mod5 : (S2 * powerSum p3 e3) % 5 ≠ 0)
    (hab_p3_tail : 2 * P2 * (p3 - 1) * (p3 + 1) * (p3 + 3) < S2 * p3 * (p3 + 2) * (p3 + 4))
    (he4 : 1 ≤ e4) (hS4_lt : S2 * powerSum p3 e3 * powerSum p4 e4 < 2 * (P2 * p3 ^ e3 * p4 ^ e4))
    (hS4_mod3 : (S2 * powerSum p3 e3 * powerSum p4 e4) % 3 ≠ 0)
    (hS4_mod5 : (S2 * powerSum p3 e3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (P2 * p3 ^ e3 * p4 ^ e4) * (p4 + 1) <
      S2 * powerSum p3 e3 * powerSum p4 e4 * (p4 + 2))
    (hab_p4_tail : 2 * (P2 * p3 ^ e3) * (p4 - 1) * (p4 + 1) <
      S2 * powerSum p3 e3 * p4 * (p4 + 2))
    (hS4_big : 100 ≤ S2 * powerSum p3 e3 * powerSum p4 e4)
    (hE : E = 2 ∨ E = 22) (hE_le : E ≤ S2 * powerSum p3 e3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : P2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : S2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 =
      2 * (P2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ l, strictlyInc l = true → p3 ∈ l → checkP3List P2 S2 p1 p2 l = true → False := by
  intro l
  induction l with
  | nil => intro _ hmem; simp at hmem
  | cons q3 rest ih =>
    intro hl_inc hmem hchk
    unfold checkP3List at hchk
    by_cases hq3_le : q3 ≤ p2
    · rw [if_pos hq3_le] at hchk
      rcases List.mem_cons.mp hmem with rfl | hr
      · omega
      · have hinc' : strictlyInc rest = true := by
          cases rest with
          | nil => rfl
          | cons _ _ =>
            simp only [strictlyInc, Bool.and_eq_true] at hl_inc
            exact hl_inc.2
        exact ih hinc' hr hchk
    · rw [if_neg hq3_le] at hchk
      have hq3_le_p3 : q3 ≤ p3 := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_rfl
        · exact Nat.le_of_lt ((List.pairwise_cons.mp (strictlyInc_pairwise hl_inc)).1 p3 hr)
      have hnot_lim1 : ¬ limit21 ≤ P2 * q3 * (q3 + 2) * (q3 + 4) := by
        have h1 : q3 ≤ p3 ^ e3 := hq3_le_p3.trans (le_pow_of_pos (by omega) he3)
        have h2 : q3 + 2 ≤ p4 ^ e4 := (by omega : q3 + 2 ≤ p4).trans (le_pow_of_pos (by omega) he4)
        have h3 : q3 + 4 ≤ p5 ^ e5 := (by omega : q3 + 4 ≤ p5).trans (le_pow_of_pos (by omega) he5)
        have h4 : P2 * q3 * (q3 + 2) * (q3 + 4) ≤ P2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P2 h1) h2) h3
        omega
      have hnot_ab1 : ¬ S2 * q3 * (q3 + 2) * (q3 + 4) ≤ 2 * P2 * (q3 - 1) * (q3 + 1) * (q3 + 3) := by
        have h1 := ratio3_mono (by omega : 1 ≤ q3) hq3_le_p3 hab_p3_tail
        omega
      rw [if_neg hnot_lim1, if_neg hnot_ab1, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact checkE3_sound hP3_big hp34 hp4_odd hp3_big hadm4 hp41 hp42 hp43
          hS3_lt hS3_mod3 hS3_mod5 he4 hS4_lt hS4_mod3 hS4_mod5 hab_p4 hab_p4_tail
          hS4_big hE hE_le he5 hp45 hadm5 hsize heq 20 1 he3 le_rfl hchk.1
      · have hinc' : strictlyInc rest = true := by
          cases rest with
          | nil => rfl
          | cons _ _ =>
            simp only [strictlyInc, Bool.and_eq_true] at hl_inc
            exact hl_inc.2
        exact ih hinc' hr hchk.2

private lemma checkE2_sound {P1 S1 p1 p2 e2 p3 e3 p4 e4 p5 e5 E : ℕ}
    (hp3_mem : p3 ∈ p23List)
    (hp23 : p2 + 2 ≤ p3) (hp2_pos : 0 < p2)
    (hP3_big : 181650726675 ≤ P1 * p2 ^ e2 * p3 ^ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4_odd : p4 % 2 = 1) (hp3_big : 191 ≤ p3)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (hS2_lt : S1 * powerSum p2 e2 < 2 * (P1 * p2 ^ e2))
    (hS2_mod3 : (S1 * powerSum p2 e2) % 3 ≠ 0) (hS2_mod5 : (S1 * powerSum p2 e2) % 5 ≠ 0)
    (he3 : 1 ≤ e3) (hS3_lt : S1 * powerSum p2 e2 * powerSum p3 e3 < 2 * (P1 * p2 ^ e2 * p3 ^ e3))
    (hS3_mod3 : (S1 * powerSum p2 e2 * powerSum p3 e3) % 3 ≠ 0)
    (hS3_mod5 : (S1 * powerSum p2 e2 * powerSum p3 e3) % 5 ≠ 0)
    (hab_p3_tail : 2 * (P1 * p2 ^ e2) * (p3 - 1) * (p3 + 1) * (p3 + 3) <
      S1 * powerSum p2 e2 * p3 * (p3 + 2) * (p3 + 4))
    (he4 : 1 ≤ e4) (hS4_lt : S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 <
      2 * (P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hS4_mod3 : (S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 3 ≠ 0)
    (hS4_mod5 : (S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p4 + 1) <
      S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * (p4 + 2))
    (hab_p4_tail : 2 * (P1 * p2 ^ e2 * p3 ^ e3) * (p4 - 1) * (p4 + 1) <
      S1 * powerSum p2 e2 * powerSum p3 e3 * p4 * (p4 + 2))
    (hS4_big : 100 ≤ S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (hE : E = 2 ∨ E = 22) (hE_le : E ≤ S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 =
      2 * (P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ fuel e2_0, e2_0 ≤ e2 → 1 ≤ e2_0 → checkE2 P1 S1 p1 p2 fuel e2_0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkE2] at h
  | succ fuel ih =>
    intro e2_0 hle he0 hchk
    unfold checkE2 at hchk
    have hnot_lim : ¬ limit21 ≤ P1 * p2 ^ e2_0 * (p2 + 2) * (p2 + 4) * (p2 + 6) := by
      have h1 : p2 ^ e2_0 ≤ p2 ^ e2 := Nat.pow_le_pow_right hp2_pos hle
      have h2 : p2 + 2 ≤ p3 ^ e3 := hp23.trans (le_pow_of_pos (by omega) he3)
      have h3 : p2 + 4 ≤ p4 ^ e4 := (by omega : p2 + 4 ≤ p4).trans (le_pow_of_pos (by omega) he4)
      have h4 : p2 + 6 ≤ p5 ^ e5 := (by omega : p2 + 6 ≤ p5).trans (le_pow_of_pos (by omega) he5)
      have h5 : P1 * p2 ^ e2_0 * (p2 + 2) * (p2 + 4) * (p2 + 6) ≤
          P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P1 h1) h2) h3) h4
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    by_cases heqe : e2_0 = e2
    · subst heqe
      have hcond : ((S1 * powerSum p2 e2_0) % 3 != 0 && (S1 * powerSum p2 e2_0) % 5 != 0 &&
          2 * (P1 * p2 ^ e2_0) > S1 * powerSum p2 e2_0) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨⟨hS2_mod3, hS2_mod5⟩, hS2_lt⟩
      have hbody := hchk.1
      rw [if_pos hcond] at hbody
      exact checkP3List_sound hp23 hP3_big hp34 hp4_odd hp3_big hadm4 hp41 hp42 hp43
        he3 hS3_lt hS3_mod3 hS3_mod5 hab_p3_tail he4 hS4_lt hS4_mod3 hS4_mod5
        hab_p4 hab_p4_tail hS4_big hE hE_le he5 hp45 hadm5 hsize heq p23List p23List_inc hp3_mem hbody
    · exact ih (e2_0 + 1) (by omega) (by omega) hchk.2

private lemma checkP2List_sound {P1 S1 p1 p2 e2 p3 e3 p4 e4 p5 e5 E : ℕ}
    (hp3_mem : p3 ∈ p23List)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp2_pos : 0 < p2)
    (hP3_big : 181650726675 ≤ P1 * p2 ^ e2 * p3 ^ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4_odd : p4 % 2 = 1) (hp3_big : 191 ≤ p3)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (he2 : 1 ≤ e2) (hS2_lt : S1 * powerSum p2 e2 < 2 * (P1 * p2 ^ e2))
    (hS2_mod3 : (S1 * powerSum p2 e2) % 3 ≠ 0) (hS2_mod5 : (S1 * powerSum p2 e2) % 5 ≠ 0)
    (hab_p2_tail : 2 * P1 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) <
      S1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6))
    (he3 : 1 ≤ e3) (hS3_lt : S1 * powerSum p2 e2 * powerSum p3 e3 < 2 * (P1 * p2 ^ e2 * p3 ^ e3))
    (hS3_mod3 : (S1 * powerSum p2 e2 * powerSum p3 e3) % 3 ≠ 0)
    (hS3_mod5 : (S1 * powerSum p2 e2 * powerSum p3 e3) % 5 ≠ 0)
    (hab_p3_tail : 2 * (P1 * p2 ^ e2) * (p3 - 1) * (p3 + 1) * (p3 + 3) <
      S1 * powerSum p2 e2 * p3 * (p3 + 2) * (p3 + 4))
    (he4 : 1 ≤ e4) (hS4_lt : S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 <
      2 * (P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hS4_mod3 : (S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 3 ≠ 0)
    (hS4_mod5 : (S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p4 + 1) <
      S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * (p4 + 2))
    (hab_p4_tail : 2 * (P1 * p2 ^ e2 * p3 ^ e3) * (p4 - 1) * (p4 + 1) <
      S1 * powerSum p2 e2 * powerSum p3 e3 * p4 * (p4 + 2))
    (hS4_big : 100 ≤ S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (hE : E = 2 ∨ E = 22) (hE_le : E ≤ S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : S1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 =
      2 * (P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ l, strictlyInc l = true → p2 ∈ l → checkP2List P1 S1 p1 l = true → False := by
  intro l
  induction l with
  | nil => intro _ hmem; simp at hmem
  | cons q2 rest ih =>
    intro hl_inc hmem hchk
    unfold checkP2List at hchk
    by_cases hq2_le : q2 ≤ p1
    · rw [if_pos hq2_le] at hchk
      rcases List.mem_cons.mp hmem with rfl | hr
      · omega
      · have hinc' : strictlyInc rest = true := by
          cases rest with
          | nil => rfl
          | cons _ _ =>
            simp only [strictlyInc, Bool.and_eq_true] at hl_inc
            exact hl_inc.2
        exact ih hinc' hr hchk
    · rw [if_neg hq2_le] at hchk
      have hq2_le_p2 : q2 ≤ p2 := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_rfl
        · exact Nat.le_of_lt ((List.pairwise_cons.mp (strictlyInc_pairwise hl_inc)).1 p2 hr)
      have hnot_lim1 : ¬ limit21 ≤ P1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) := by
        have h1 : q2 ≤ p2 ^ e2 := hq2_le_p2.trans (le_pow_of_pos hp2_pos he2)
        have h2 : q2 + 2 ≤ p3 ^ e3 := (by omega : q2 + 2 ≤ p3).trans (le_pow_of_pos (by omega) he3)
        have h3 : q2 + 4 ≤ p4 ^ e4 := (by omega : q2 + 4 ≤ p4).trans (le_pow_of_pos (by omega) he4)
        have h4 : q2 + 6 ≤ p5 ^ e5 := (by omega : q2 + 6 ≤ p5).trans (le_pow_of_pos (by omega) he5)
        have h5 : P1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) ≤
            P1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left P1 h1) h2) h3) h4
        omega
      have hnot_ab1 : ¬ S1 * q2 * (q2 + 2) * (q2 + 4) * (q2 + 6) ≤
          2 * P1 * (q2 - 1) * (q2 + 1) * (q2 + 3) * (q2 + 5) := by
        have h1 := ratio4_mono (by omega : 1 ≤ q2) hq2_le_p2 hab_p2_tail
        omega
      rw [if_neg hnot_lim1, if_neg hnot_ab1, Bool.and_eq_true] at hchk
      rcases List.mem_cons.mp hmem with rfl | hr
      · exact checkE2_sound hp3_mem hp23 hp2_pos hP3_big hp34 hp4_odd hp3_big hadm4 hp41 hp42 hp43
          hS2_lt hS2_mod3 hS2_mod5 he3 hS3_lt hS3_mod3 hS3_mod5 hab_p3_tail he4
          hS4_lt hS4_mod3 hS4_mod5 hab_p4 hab_p4_tail hS4_big hE hE_le he5 hp45 hadm5
          hsize heq 20 1 he2 le_rfl hchk.1
      · have hinc' : strictlyInc rest = true := by
          cases rest with
          | nil => rfl
          | cons _ _ =>
            simp only [strictlyInc, Bool.and_eq_true] at hl_inc
            exact hl_inc.2
        exact ih hinc' hr hchk.2

private lemma checkE1_sound {U SU p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 E : ℕ}
    (hp2_mem : p2 ∈ p23List) (hp3_mem : p3 ∈ p23List)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp1_pos : 0 < p1) (hp2_pos : 0 < p2)
    (hP3_big : 181650726675 ≤ U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4_odd : p4 % 2 = 1) (hp3_big : 191 ≤ p3)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (hS1_lt : SU * powerSum p1 e1 < 2 * (U * p1 ^ e1))
    (hS1_mod3 : (SU * powerSum p1 e1) % 3 ≠ 0) (hS1_mod5 : (SU * powerSum p1 e1) % 5 ≠ 0)
    (he2 : 1 ≤ e2) (hS2_lt : SU * powerSum p1 e1 * powerSum p2 e2 < 2 * (U * p1 ^ e1 * p2 ^ e2))
    (hS2_mod3 : (SU * powerSum p1 e1 * powerSum p2 e2) % 3 ≠ 0)
    (hS2_mod5 : (SU * powerSum p1 e1 * powerSum p2 e2) % 5 ≠ 0)
    (hab_p2_tail : 2 * (U * p1 ^ e1) * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) <
      SU * powerSum p1 e1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6))
    (he3 : 1 ≤ e3) (hS3_lt : SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 <
      2 * (U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3))
    (hS3_mod3 : (SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3) % 3 ≠ 0)
    (hS3_mod5 : (SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3) % 5 ≠ 0)
    (hab_p3_tail : 2 * (U * p1 ^ e1 * p2 ^ e2) * (p3 - 1) * (p3 + 1) * (p3 + 3) <
      SU * powerSum p1 e1 * powerSum p2 e2 * p3 * (p3 + 2) * (p3 + 4))
    (he4 : 1 ≤ e4) (hS4_lt : SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 <
      2 * (U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hS4_mod3 : (SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 3 ≠ 0)
    (hS4_mod5 : (SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p4 + 1) <
      SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * (p4 + 2))
    (hab_p4_tail : 2 * (U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * (p4 - 1) * (p4 + 1) <
      SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * p4 * (p4 + 2))
    (hS4_big : 100 ≤ SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (hE : E = 2 ∨ E = 22)
    (hE_le : E ≤ SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : SU * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 =
      2 * (U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ fuel e1_0, e1_0 ≤ e1 → 1 ≤ e1_0 → checkE1 U SU p1 fuel e1_0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkE1] at h
  | succ fuel ih =>
    intro e1_0 hle he0 hchk
    unfold checkE1 at hchk
    have hnot_lim : ¬ limit21 ≤ U * p1 ^ e1_0 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) := by
      have h1 : p1 ^ e1_0 ≤ p1 ^ e1 := Nat.pow_le_pow_right hp1_pos hle
      have h2 : p1 + 2 ≤ p2 ^ e2 := hp12.trans (le_pow_of_pos hp2_pos he2)
      have h3 : p1 + 4 ≤ p3 ^ e3 := (by omega : p1 + 4 ≤ p3).trans (le_pow_of_pos (by omega) he3)
      have h4 : p1 + 6 ≤ p4 ^ e4 := (by omega : p1 + 6 ≤ p4).trans (le_pow_of_pos (by omega) he4)
      have h5 : p1 + 8 ≤ p5 ^ e5 := (by omega : p1 + 8 ≤ p5).trans (le_pow_of_pos (by omega) he5)
      have h6 : U * p1 ^ e1_0 * (p1 + 2) * (p1 + 4) * (p1 + 6) * (p1 + 8) ≤
          U * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left U h1) h2) h3) h4) h5
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    by_cases heqe : e1_0 = e1
    · subst heqe
      have hcond : ((SU * powerSum p1 e1_0) % 3 != 0 && (SU * powerSum p1 e1_0) % 5 != 0 &&
          2 * (U * p1 ^ e1_0) > SU * powerSum p1 e1_0) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
        exact ⟨⟨hS1_mod3, hS1_mod5⟩, hS1_lt⟩
      have hbody := hchk.1
      rw [if_pos hcond] at hbody
      exact checkP2List_sound hp3_mem hp12 hp23 hp2_pos hP3_big hp34 hp4_odd hp3_big
        hadm4 hp41 hp42 hp43 he2 hS2_lt hS2_mod3 hS2_mod5 hab_p2_tail
        he3 hS3_lt hS3_mod3 hS3_mod5 hab_p3_tail he4 hS4_lt hS4_mod3 hS4_mod5
        hab_p4 hab_p4_tail hS4_big hE hE_le he5 hp45 hadm5 hsize heq p23List p23List_inc hp2_mem hbody
    · exact ih (e1_0 + 1) (by omega) (by omega) hchk.2

private lemma checkBexp_sound {b p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 E : ℕ}
    (hb : 2 ≤ b) (hp1_mem : p1 ∈ [181, 191, 193]) (hp2_mem : p2 ∈ p23List) (hp3_mem : p3 ∈ p23List)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3)
    (hp2_191 : 191 ≤ p2) (hp3_193 : 193 ≤ p3) (hp4_197 : 197 ≤ p4)
    (hP3_big : 181650726675 ≤ 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3)
    (hp34 : p3 + 2 ≤ p4) (hp4_odd : p4 % 2 = 1)
    (hadm4 : adm11 p4 = true) (hp41 : p4 % p1 ≠ 0) (hp42 : p4 % p2 ≠ 0) (hp43 : p4 % p3 ≠ 0)
    (hSU_mod3 : (13 * 31 * powerSum 11 b) % 3 ≠ 0)
    (hSU_mod5 : (13 * 31 * powerSum 11 b) % 5 ≠ 0)
    (he1 : 1 ≤ e1) (hS1_lt : 13 * 31 * powerSum 11 b * powerSum p1 e1 < 2 * (9 * 25 * 11 ^ b * p1 ^ e1))
    (hS1_mod3 : (13 * 31 * powerSum 11 b * powerSum p1 e1) % 3 ≠ 0)
    (hS1_mod5 : (13 * 31 * powerSum 11 b * powerSum p1 e1) % 5 ≠ 0)
    (he2 : 1 ≤ e2) (hS2_lt : 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 <
      2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2))
    (hS2_mod3 : (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2) % 3 ≠ 0)
    (hS2_mod5 : (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2) % 5 ≠ 0)
    (hab_p2_tail : 2 * (9 * 25 * 11 ^ b * p1 ^ e1) * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) <
      13 * 31 * powerSum 11 b * powerSum p1 e1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6))
    (he3 : 1 ≤ e3) (hS3_lt : 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 <
      2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3))
    (hS3_mod3 : (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3) % 3 ≠ 0)
    (hS3_mod5 : (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3) % 5 ≠ 0)
    (hab_p3_tail : 2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2) * (p3 - 1) * (p3 + 1) * (p3 + 3) <
      13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * p3 * (p3 + 2) * (p3 + 4))
    (he4 : 1 ≤ e4)
    (hS4_lt : 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 <
      2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4))
    (hS4_mod3 : (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 3 ≠ 0)
    (hS4_mod5 : (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4) % 5 ≠ 0)
    (hab_p4 : 2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * (p4 + 1) <
      13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * (p4 + 2))
    (hab_p4_tail : 2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * (p4 - 1) * (p4 + 1) <
      13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * p4 * (p4 + 2))
    (hS4_big : 100 ≤ 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (hE : E = 2 ∨ E = 22)
    (hE_le : E ≤ 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4)
    (he5 : 1 ≤ e5) (hp45 : p4 + 2 ≤ p5) (hadm5 : adm11 p5 = true)
    (hsize : 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < limit21)
    (heq : 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 =
      2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) + E) :
    ∀ fuel b0, b0 ≤ b → 2 ≤ b0 → checkBexp fuel b0 = true → False := by
  have hp1_ge : 181 ≤ p1 := by
    rcases List.mem_cons.mp hp1_mem with rfl | h1
    · decide
    · rcases List.mem_cons.mp h1 with rfl | h2
      · decide
      · rcases List.mem_cons.mp h2 with rfl | h3
        · decide
        · simp at h3
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; simp [checkBexp] at h
  | succ fuel ih =>
    intro b0 hle hb0 hchk
    unfold checkBexp at hchk
    have hnot_lim : ¬ limit21 ≤ 9 * 25 * 11 ^ b0 * 181 * 191 * 193 * 197 * 199 := by
      have h1 : 11 ^ b0 ≤ 11 ^ b := Nat.pow_le_pow_right (by decide) hle
      have h2 : 181 ≤ p1 ^ e1 := hp1_ge.trans (le_pow_of_pos (by omega) he1)
      have h3 : 191 ≤ p2 ^ e2 := hp2_191.trans (le_pow_of_pos (by omega) he2)
      have h4 : 193 ≤ p3 ^ e3 := hp3_193.trans (le_pow_of_pos (by omega) he3)
      have h5 : 197 ≤ p4 ^ e4 := hp4_197.trans (le_pow_of_pos (by omega) he4)
      have h6 : 199 ≤ p5 ^ e5 := (by omega : 199 ≤ p5).trans (le_pow_of_pos (by omega) he5)
      have h7 : 9 * 25 * 11 ^ b0 * 181 * 191 * 193 * 197 * 199 ≤
          9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (9 * 25) h1) h2) h3) h4) h5) h6
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    by_cases heqb : b0 = b
    · subst heqb
      have hcond : ((13 * 31 * powerSum 11 b0) % 3 != 0 &&
          (13 * 31 * powerSum 11 b0) % 5 != 0) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]; exact ⟨hSU_mod3, hSU_mod5⟩
      have hbody := hchk.1
      rw [if_pos hcond] at hbody
      have h1 := List.all_eq_true.mp hbody p1 hp1_mem
      exact checkE1_sound hp2_mem hp3_mem hp12 hp23 (by omega) (by omega) hP3_big
        hp34 hp4_odd (le_trans (by decide : 191 ≤ 193) hp3_193) hadm4 hp41 hp42 hp43
        hS1_lt hS1_mod3 hS1_mod5 he2 hS2_lt hS2_mod3 hS2_mod5 hab_p2_tail
        he3 hS3_lt hS3_mod3 hS3_mod5 hab_p3_tail he4 hS4_lt hS4_mod3 hS4_mod5
        hab_p4 hab_p4_tail hS4_big hE hE_le he5 hp45 hadm5 hsize heq 20 1 he1 le_rfl h1
    · exact ih (b0 + 1) (by omega) (by omega) hchk.2

private lemma four_dvd_sigma_C {b p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (hb : 2 ≤ b) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp1 : 181 ≤ p1) (hp2 : 191 ≤ p2) (hp3 : 193 ≤ p3) (hp4 : 197 ≤ p4) (hp5 : 199 ≤ p5)
    (hp1_odd : p1 % 2 = 1) (hp2_odd : p2 % 2 = 1) (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (hbound : 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21) :
    4 ∣ 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 := by
  have h11 : 27225 ≤ 9 * 25 * 11 ^ b := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    have hpow : 11 ^ 2 ≤ 11 ^ (2 + b') := Nat.pow_le_pow_right (by decide) (Nat.le_add_right 2 b')
    have hmul : 9 * 25 * 11 ^ 2 ≤ 9 * 25 * 11 ^ (2 + b') := Nat.mul_le_mul_left (9 * 25) hpow
    exact le_trans (by decide : 27225 ≤ 9 * 25 * 11 ^ 2) hmul
  have hp5_ge : 199 ≤ p5 ^ e5 := hp5.trans (le_pow_of_pos (lt_of_lt_of_le (by decide) hp5) he5)
  have hp1_ge : 181 ≤ p1 ^ e1 := hp1.trans (le_pow_of_pos (lt_of_lt_of_le (by decide) hp1) he1)
  have hp2_ge : 191 ≤ p2 ^ e2 := hp2.trans (le_pow_of_pos (lt_of_lt_of_le (by decide) hp2) he2)
  have hp3_ge : 193 ≤ p3 ^ e3 := hp3.trans (le_pow_of_pos (lt_of_lt_of_le (by decide) hp3) he3)
  have hp4_ge : 197 ≤ p4 ^ e4 := hp4.trans (le_pow_of_pos (lt_of_lt_of_le (by decide) hp4) he4)
  have hps1 : ∀ p, p % 2 = 1 → 2 ∣ powerSum p 1 := fun p hp => by
    have : powerSum p 1 = p + 1 := by simp [powerSum, Nat.add_comm]
    rw [this]; exact Nat.dvd_of_mod_eq_zero (by omega)
  by_cases h1 : 2 ≤ e1
  · have h1p : 181 ^ 2 ≤ p1 ^ e1 := (Nat.pow_le_pow_left hp1 2).trans (Nat.pow_le_pow_right (by omega) h1)
    by_cases h2 : 2 ≤ e2
    · have h2p : 191 ^ 2 ≤ p2 ^ e2 := (Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right (by omega) h2)
      by_cases h3 : 2 ≤ e3
      · have h3p : 193 ^ 2 ≤ p3 ^ e3 := (Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right (by omega) h3)
        have hbig : 10 ^ 21 ≤ 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
          le_trans (by decide : 10 ^ 21 ≤ 27225 * 181 ^ 2 * 191 ^ 2 * 193 ^ 2 * 197 * 199)
            (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              h11 h1p) h2p) h3p) hp4_ge) hp5_ge)
        exact absurd (hbig.trans_lt hbound) (Nat.lt_irrefl _)
      · by_cases h4 : 2 ≤ e4
        · have h4p : 197 ^ 2 ≤ p4 ^ e4 := (Nat.pow_le_pow_left hp4 2).trans (Nat.pow_le_pow_right (by omega) h4)
          have hbig : 10 ^ 21 ≤ 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
            le_trans (by decide : 10 ^ 21 ≤ 27225 * 181 ^ 2 * 191 ^ 2 * 193 * 197 ^ 2 * 199)
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                h11 h1p) h2p) hp3_ge) h4p) hp5_ge)
          exact absurd (hbig.trans_lt hbound) (Nat.lt_irrefl _)
        · have he3_1 : e3 = 1 := by clear hbound; omega
          have he4_1 : e4 = 1 := by clear hbound; omega
          rw [he3_1, he4_1]
          have d3 := hps1 p3 hp3_odd
          have d4 := hps1 p4 hp4_odd
          rw [show 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 1 * powerSum p4 1 =
            (powerSum p3 1 * powerSum p4 1) * (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2) by ring]
          exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d3 d4) _
    · have he2_1 : e2 = 1 := by clear hbound; omega
      by_cases h3 : 2 ≤ e3
      · have h3p : 193 ^ 2 ≤ p3 ^ e3 := (Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right (by omega) h3)
        by_cases h4 : 2 ≤ e4
        · have h4p : 197 ^ 2 ≤ p4 ^ e4 := (Nat.pow_le_pow_left hp4 2).trans (Nat.pow_le_pow_right (by omega) h4)
          have hbig : 10 ^ 21 ≤ 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
            le_trans (by decide : 10 ^ 21 ≤ 27225 * 181 ^ 2 * 191 * 193 ^ 2 * 197 ^ 2 * 199)
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                h11 h1p) hp2_ge) h3p) h4p) hp5_ge)
          exact absurd (hbig.trans_lt hbound) (Nat.lt_irrefl _)
        · have he4_1 : e4 = 1 := by clear hbound; omega
          rw [he2_1, he4_1]
          have d2 := hps1 p2 hp2_odd
          have d4 := hps1 p4 hp4_odd
          rw [show 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 1 * powerSum p3 e3 * powerSum p4 1 =
            (powerSum p2 1 * powerSum p4 1) * (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p3 e3) by ring]
          exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d2 d4) _
      · have he3_1 : e3 = 1 := by clear hbound; omega
        rw [he2_1, he3_1]
        have d2 := hps1 p2 hp2_odd
        have d3 := hps1 p3 hp3_odd
        rw [show 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 1 * powerSum p3 1 * powerSum p4 e4 =
          (powerSum p2 1 * powerSum p3 1) * (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p4 e4) by ring]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d2 d3) _
  · have he1_1 : e1 = 1 := by clear hbound; omega
    by_cases h2 : 2 ≤ e2
    · have h2p : 191 ^ 2 ≤ p2 ^ e2 := (Nat.pow_le_pow_left hp2 2).trans (Nat.pow_le_pow_right (by omega) h2)
      by_cases h3 : 2 ≤ e3
      · have h3p : 193 ^ 2 ≤ p3 ^ e3 := (Nat.pow_le_pow_left hp3 2).trans (Nat.pow_le_pow_right (by omega) h3)
        by_cases h4 : 2 ≤ e4
        · have h4p : 197 ^ 2 ≤ p4 ^ e4 := (Nat.pow_le_pow_left hp4 2).trans (Nat.pow_le_pow_right (by omega) h4)
          have hbig : 10 ^ 21 ≤ 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 :=
            le_trans (by decide : 10 ^ 21 ≤ 27225 * 181 * 191 ^ 2 * 193 ^ 2 * 197 ^ 2 * 199)
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
                h11 hp1_ge) h2p) h3p) h4p) hp5_ge)
          exact absurd (hbig.trans_lt hbound) (Nat.lt_irrefl _)
        · have he4_1 : e4 = 1 := by clear hbound; omega
          rw [he1_1, he4_1]
          have d1 := hps1 p1 hp1_odd
          have d4 := hps1 p4 hp4_odd
          rw [show 13 * 31 * powerSum 11 b * powerSum p1 1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 1 =
            (powerSum p1 1 * powerSum p4 1) * (13 * 31 * powerSum 11 b * powerSum p2 e2 * powerSum p3 e3) by ring]
          exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d1 d4) _
      · have he3_1 : e3 = 1 := by clear hbound; omega
        rw [he1_1, he3_1]
        have d1 := hps1 p1 hp1_odd
        have d3 := hps1 p3 hp3_odd
        rw [show 13 * 31 * powerSum 11 b * powerSum p1 1 * powerSum p2 e2 * powerSum p3 1 * powerSum p4 e4 =
          (powerSum p1 1 * powerSum p3 1) * (13 * 31 * powerSum 11 b * powerSum p2 e2 * powerSum p4 e4) by ring]
        exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d1 d3) _
    · have he2_1 : e2 = 1 := by clear hbound; omega
      rw [he1_1, he2_1]
      have d1 := hps1 p1 hp1_odd
      have d2 := hps1 p2 hp2_odd
      rw [show 13 * 31 * powerSum 11 b * powerSum p1 1 * powerSum p2 1 * powerSum p3 e3 * powerSum p4 e4 =
        (powerSum p1 1 * powerSum p2 1) * (13 * 31 * powerSum 11 b * powerSum p3 e3 * powerSum p4 e4) by ring]
      exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul d1 d2) _

private lemma p3_le_709 {b p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (hp1 : 181 ≤ p1) (hp2 : 191 ≤ p2) (_hp23 : p2 + 2 ≤ p3) (hp3_odd : p3 % 2 = 1)
    (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hweird : (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hSU : sigma 1 (9 * 25 * 11 ^ b) = 13 * 31 * powerSum 11 b)
    (hS1 : sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1) = sigma 1 (9 * 25 * 11 ^ b) * powerSum p1 e1)
    (hS2 : sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2) =
      sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1) * powerSum p2 e2)
    (hS3 : sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) =
      sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2) * powerSum p3 e3)
    (hS4 : sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) =
      sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) * powerSum p4 e4)
    (hS5 : sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) =
      sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) * powerSum p5 e5) :
    p3 ≤ 709 := by
  by_contra hgt
  have hp3_711 : 711 ≤ p3 := by
    have : 710 ≤ p3 := Nat.lt_of_not_le hgt
    omega
  have hp1_pos : 0 < p1 := by omega
  have hp2_pos : 0 < p2 := by omega
  have hp3_pos : 0 < p3 := by omega
  have hp4_pos : 0 < p4 := by omega
  have hp5_pos : 0 < p5 := by omega
  have hsn_ab := abundant_sigma hweird.1
  have hm11 := pred_mul_powerSum_lt (by decide : 0 < 11) b
  have hmp1 := pred_mul_powerSum_lt hp1_pos e1
  have hmp2 := pred_mul_powerSum_lt hp2_pos e2
  have hmp3 := pred_mul_powerSum_lt hp3_pos e3
  have hmp4 := pred_mul_powerSum_lt hp4_pos e4
  have hmp5 := pred_mul_powerSum_lt hp5_pos e5
  have hpos_m : 0 < 10 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) := by
    have : 0 < p1 - 1 := by omega
    have : 0 < p2 - 1 := by omega
    have : 0 < p3 - 1 := by omega
    have : 0 < p4 - 1 := by omega
    have : 0 < p5 - 1 := by omega
    positivity
  have hmul : (10 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) *
      (2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)) <
      (10 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) *
      sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) :=
    (Nat.mul_lt_mul_left hpos_m).mpr hsn_ab
  have hsig : sigma 1 (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) =
      13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5 := by
    rw [hS5, hS4, hS3, hS2, hS1, hSU]
  rw [hsig] at hmul
  have hupper : (10 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) *
      (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5) <
      13 * 31 * (11 * 11 ^ b) * (p1 * p1 ^ e1) * (p2 * p2 ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) * (p5 * p5 ^ e5) := by
    calc (10 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) *
          (13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 * powerSum p5 e5)
        = 13 * 31 * (10 * powerSum 11 b) * ((p1 - 1) * powerSum p1 e1) * ((p2 - 1) * powerSum p2 e2) *
            ((p3 - 1) * powerSum p3 e3) * ((p4 - 1) * powerSum p4 e4) * ((p5 - 1) * powerSum p5 e5) := by ring
      _ < 13 * 31 * (11 * 11 ^ b) * (p1 * p1 ^ e1) * (p2 * p2 ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) * (p5 * p5 ^ e5) := by gcongr
  have hlt := hmul.trans hupper
  have hL : (10 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) *
      (2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5)) =
      (2 * 2250 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) *
      (11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by ring
  have hR : 13 * 31 * (11 * 11 ^ b) * (p1 * p1 ^ e1) * (p2 * p2 ^ e2) * (p3 * p3 ^ e3) * (p4 * p4 ^ e4) * (p5 * p5 ^ e5) =
      (4433 * p1 * p2 * p3 * p4 * p5) * (11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) := by ring
  rw [hL, hR] at hlt
  have hdiv := Nat.lt_of_mul_lt_mul_right hlt
  have hp4_713 : 713 ≤ p4 := by omega
  have hp5_715 : 715 ≤ p5 := by omega
  have h_base : 4433 * 181 * 191 * 711 * 713 * 715 ≤
      2 * 2250 * 180 * 190 * 710 * 712 * 714 := by decide
  have h1 : 180 * p1 ≤ 181 * (p1 - 1) := by omega
  have h2 : 190 * p2 ≤ 191 * (p2 - 1) := by omega
  have h3 : 710 * p3 ≤ 711 * (p3 - 1) := by omega
  have h4 : 712 * p4 ≤ 713 * (p4 - 1) := by omega
  have h5 : 714 * p5 ≤ 715 * (p5 - 1) := by omega
  have hmul2 : (180 * 190 * 710 * 712 * 714) * (4433 * p1 * p2 * p3 * p4 * p5) ≤
      (180 * 190 * 710 * 712 * 714) *
      (2 * 2250 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by
    calc (180 * 190 * 710 * 712 * 714) * (4433 * p1 * p2 * p3 * p4 * p5)
        = 4433 * (180 * p1) * (190 * p2) * (710 * p3) * (712 * p4) * (714 * p5) := by ring
      _ ≤ 4433 * (181 * (p1 - 1)) * (191 * (p2 - 1)) * (711 * (p3 - 1)) *
            (713 * (p4 - 1)) * (715 * (p5 - 1)) := by gcongr
      _ = (4433 * 181 * 191 * 711 * 713 * 715) *
            ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by ring
      _ ≤ (2 * 2250 * 180 * 190 * 710 * 712 * 714) *
            ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) :=
          Nat.mul_le_mul_right _ h_base
      _ = (180 * 190 * 710 * 712 * 714) *
            (2 * 2250 * (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1)) := by ring
  have hle := Nat.le_of_mul_le_mul_left hmul2 (by decide : 0 < 180 * 190 * 710 * 712 * 714)
  omega

private lemma solve_case {b p1 e1 p2 e2 p3 e3 p4 e4 p5 e5 : ℕ}
    (hb : 2 ≤ b) (he1 : 1 ≤ e1) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (he4 : 1 ≤ e4) (he5 : 1 ≤ e5)
    (hp1_ge : 181 ≤ p1) (hp1_le : p1 ≤ 194)
    (hp12 : p1 + 2 ≤ p2) (hp23 : p2 + 2 ≤ p3) (hp34 : p3 + 2 ≤ p4) (hp45 : p4 + 2 ≤ p5)
    (hp1p : p1.Prime) (hp2p : p2.Prime) (hp3p : p3.Prime) (hp4p : p4.Prime) (hp5p : p5.Prime)
    (hp1_odd : p1 % 2 = 1) (hp2_odd : p2 % 2 = 1) (hp3_odd : p3 % 2 = 1) (hp4_odd : p4 % 2 = 1)
    (hbound : 9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 < 10 ^ 21)
    (hweird : (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).Weird)
    (hdef : ∀ d ∈ (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5).properDivisors,
      d.Deficient)
    (hcopU_p1 : p1.Coprime (9 * 25 * 11 ^ b))
    (hcop1_p2 : p2.Coprime (9 * 25 * 11 ^ b * p1 ^ e1))
    (hcop2_p3 : p3.Coprime (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2))
    (hcop3_p4 : p4.Coprime (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3))
    (hcop4_p5 : p5.Coprime (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4)) :
    False := by
  have hp1_mem : p1 ∈ [181, 191, 193] := by
    have hall : (List.range' 181 14).all (fun x => !decide x.Prime || [181, 191, 193].elem x) = true := by
      decide +kernel
    have hmem : p1 ∈ List.range' 181 14 := by
      clear hbound hweird hdef hcopU_p1 hcop1_p2 hcop2_p3 hcop3_p4 hcop4_p5
      exact List.mem_range'.mpr ⟨p1 - 181, by omega, by omega⟩
    have h1 := List.all_eq_true.mp hall p1 hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.elem_eq_mem,
      decide_eq_true_eq] at h1
    exact h1.resolve_left (fun h => h hp1p)
  have hp2_191 : 191 ≤ p2 := by
    by_contra hlt
    have hall : (List.range' 183 8).all (fun x => !decide x.Prime) = true := by decide +kernel
    have hmem : p2 ∈ List.range' 183 8 := by
      clear hbound hweird hdef hcopU_p1 hcop1_p2 hcop2_p3 hcop3_p4 hcop4_p5
      exact List.mem_range'.mpr ⟨p2 - 183, by omega, by omega⟩
    have h1 := List.all_eq_true.mp hall p2 hmem
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact h1 hp2p
  have hp3_193 : 193 ≤ p3 := Nat.le_trans (Nat.add_le_add_right hp2_191 2) hp23
  have hp4_197 : 197 ≤ p4 := by
    have hp4_195 : 195 ≤ p4 := Nat.le_trans (Nat.add_le_add_right hp3_193 2) hp34
    by_contra hlt
    have h195_196 : p4 = 195 ∨ p4 = 196 := by
      clear hbound hweird hdef hcopU_p1 hcop1_p2 hcop2_p3 hcop3_p4 hcop4_p5
      omega
    rcases h195_196 with h | h
    · exact absurd (h ▸ hp4p) (by decide +kernel)
    · exact absurd (h ▸ hp4p) (by decide +kernel)
  have hp5_199 : 199 ≤ p5 := Nat.le_trans (Nat.add_le_add_right hp4_197 2) hp45
  let U := 9 * 25 * 11 ^ b
  let P1 := U * p1 ^ e1
  let P2 := P1 * p2 ^ e2
  let P3 := P2 * p3 ^ e3
  let P4 := P3 * p4 ^ e4
  let n := P4 * p5 ^ e5
  have hU_ge : 27225 ≤ U := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    have h1 : 9 * 25 * 11 ^ 2 ≤ 9 * 25 * 11 ^ (2 + b') :=
      Nat.mul_le_mul_left (9 * 25) (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 2 b'))
    exact le_trans (by decide : 27225 ≤ 9 * 25 * 11 ^ 2) h1
  have hU_pos : 0 < U := Nat.lt_of_lt_of_le (by decide : 0 < 27225) hU_ge
  have hP1_pos : 0 < P1 := Nat.mul_pos hU_pos (pow_pos hp1p.pos _)
  have hP2_pos : 0 < P2 := Nat.mul_pos hP1_pos (pow_pos hp2p.pos _)
  have hP3_pos : 0 < P3 := Nat.mul_pos hP2_pos (pow_pos hp3p.pos _)
  have hP4_pos : 0 < P4 := Nat.mul_pos hP3_pos (pow_pos hp4p.pos _)
  have hSU : sigma 1 U = 13 * 31 * powerSum 11 b := by
    dsimp only [U]
    have hp11 : (11 : ℕ).Prime := by decide
    have hcop11 : (11 : ℕ).Coprime (9 * 25) := by decide
    rw [show 9 * 25 * 11 ^ b = (9 * 25) * 11 ^ b by rfl, sigma_mul_pow hcop11 hp11]
    have hs : sigma 1 (9 * 25) = 13 * 31 := by decide
    rw [hs]
  have hS1 : sigma 1 P1 = sigma 1 U * powerSum p1 e1 := sigma_mul_pow hcopU_p1 hp1p
  have hS2 : sigma 1 P2 = sigma 1 P1 * powerSum p2 e2 := sigma_mul_pow hcop1_p2 hp2p
  have hS3 : sigma 1 P3 = sigma 1 P2 * powerSum p3 e3 := sigma_mul_pow hcop2_p3 hp3p
  have hS4 : sigma 1 P4 = sigma 1 P3 * powerSum p4 e4 := sigma_mul_pow hcop3_p4 hp4p
  have hS5 : sigma 1 n = sigma 1 P4 * powerSum p5 e5 := sigma_mul_pow hcop4_p5 hp5p
  have hp3_le : p3 ≤ 709 :=
    p3_le_709 hp1_ge hp2_191 hp23 hp3_odd hp34 hp45 hweird hSU hS1 hS2 hS3 hS4 hS5
  have hp2_le : p2 ≤ 709 := le_trans (Nat.le_trans (Nat.le_add_right p2 2) hp23) hp3_le
  have hp2_mem : p2 ∈ p23List := prime_in_p23List hp2_191 hp2_le hp2p
  have hp3_mem : p3 ∈ p23List := prime_in_p23List (le_trans (by decide : 191 ≤ 193) hp3_193) hp3_le hp3p
  have hP1_ge : 27225 * 181 ≤ P1 :=
    Nat.mul_le_mul hU_ge (hp1_ge.trans (le_pow_of_pos hp1p.pos he1))
  have hP2_ge : 27225 * 181 * 191 ≤ P2 :=
    Nat.mul_le_mul hP1_ge (hp2_191.trans (le_pow_of_pos hp2p.pos he2))
  have hP3_ge : 181650726675 ≤ P3 :=
    le_trans (by decide : 181650726675 ≤ 27225 * 181 * 191 * 193)
      (Nat.mul_le_mul hP2_ge (hp3_193.trans (le_pow_of_pos hp3p.pos he3)))
  have hP4_ge : 1000000000 ≤ P4 :=
    le_trans (by decide : 1000000000 ≤ 181650726675 * 197)
      (Nat.mul_le_mul hP3_ge (hp4_197.trans (le_pow_of_pos hp4p.pos he4)))
  have hp4_ub : p4 ≤ 75000 := by
    by_contra hgt
    have h1 : 75001 ≤ p4 := Nat.lt_of_not_le hgt
    have h2 : 181650726675 * 75001 * 75001 ≤ n := by
      have hg1 : 75001 ≤ p4 ^ e4 := h1.trans (le_pow_of_pos hp4p.pos he4)
      have hh1 : 75001 ≤ p5 ^ e5 :=
        (le_trans h1 (le_trans (Nat.le_add_right p4 2) hp45)).trans (le_pow_of_pos hp5p.pos he5)
      exact Nat.mul_le_mul (Nat.mul_le_mul hP3_ge hg1) hh1
    have h3 : 10 ^ 21 ≤ 181650726675 * 75001 * 75001 := by decide
    exact Nat.not_le_of_gt (h2.trans_lt hbound) h3
  have hnpU : ¬ p1 ∣ U := fun hdvd =>
    hp1p.ne_one (Nat.eq_one_of_dvd_one (hcopU_p1.symm ▸ Nat.dvd_gcd hdvd dvd_rfl))
  have hnp1 : ¬ p2 ∣ P1 := fun hdvd =>
    hp2p.ne_one (Nat.eq_one_of_dvd_one (hcop1_p2.symm ▸ Nat.dvd_gcd hdvd dvd_rfl))
  have hnp2 : ¬ p3 ∣ P2 := fun hdvd =>
    hp3p.ne_one (Nat.eq_one_of_dvd_one (hcop2_p3.symm ▸ Nat.dvd_gcd hdvd dvd_rfl))
  have hnp3 : ¬ p4 ∣ P3 := fun hdvd =>
    hp4p.ne_one (Nat.eq_one_of_dvd_one (hcop3_p4.symm ▸ Nat.dvd_gcd hdvd dvd_rfl))
  have hnp4 : ¬ p5 ∣ P4 := fun hdvd =>
    hp5p.ne_one (Nat.eq_one_of_dvd_one (hcop4_p5.symm ▸ Nat.dvd_gcd hdvd dvd_rfl))
  have hU_hc : HalfCover 23 U := halfCover_base_pows hb
  have hstep1 : (2 * 23 + 2) * p1 + 2 * 23 ≤ U :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hp1_le) 46)
      (le_trans (by decide : 48 * 194 + 46 ≤ 27225) hU_ge)
  have hP1_hc : HalfCover 23 P1 := hU_hc.mul_new_pow hU_pos hp1p.pos hnpU hstep1 e1
  have hstep2 : (2 * 23 + 2) * p2 + 2 * 23 ≤ P1 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hp2_le) 46)
      (le_trans (by decide : 48 * 709 + 46 ≤ 27225 * 181) hP1_ge)
  have hP2_hc : HalfCover 23 P2 := hP1_hc.mul_new_pow hP1_pos hp2p.pos hnp1 hstep2 e2
  have hstep3 : (2 * 23 + 2) * p3 + 2 * 23 ≤ P2 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hp3_le) 46)
      (le_trans (by decide : 48 * 709 + 46 ≤ 27225 * 181 * 191) hP2_ge)
  have hP3_hc : HalfCover 23 P3 := hP2_hc.mul_new_pow hP2_pos hp3p.pos hnp2 hstep3 e3
  have hstep4 : (2 * 23 + 2) * p4 + 2 * 23 ≤ P3 :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 48 hp4_ub) 46)
      (le_trans (by decide : 48 * 75000 + 46 ≤ 181650726675) hP3_ge)
  have hP4_hc : HalfCover 23 P4 := hP3_hc.mul_new_pow hP3_pos hp4p.pos hnp3 hstep4 e4
  have h27225_dvd_U : 27225 ∣ U := by
    obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
    refine ⟨11 ^ b', ?_⟩
    dsimp only [U]; simp only [pow_add]; ring
  have h27225_dvd_P4 : 27225 ∣ P4 :=
    h27225_dvd_U.trans (dvd_trans (dvd_mul_right _ _)
      (dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))))
  have hP4_sm : SmallCovered P4 23 holes23 :=
    smallCovered_mono h27225_dvd_P4 hP4_pos baseCoverAndSmall.2
  have hP4_odd : P4 % 2 = 1 := by
    dsimp only [P4, P3, P2, P1, U]
    have ho11 : (11 ^ b) % 2 = 1 := by simp [Nat.pow_mod]
    have hop1 : (p1 ^ e1) % 2 = 1 := by rw [Nat.pow_mod, hp1_odd]; simp
    have hop2 : (p2 ^ e2) % 2 = 1 := by rw [Nat.pow_mod, hp2_odd]; simp
    have hop3 : (p3 ^ e3) % 2 = 1 := by rw [Nat.pow_mod, hp3_odd]; simp
    have hop4 : (p4 ^ e4) % 2 = 1 := by rw [Nat.pow_mod, hp4_odd]; simp
    simp [Nat.mul_mod, ho11, hop1, hop2, hop3, hop4]
  have hgt2 : 1 < p2 ^ e2 := lt_of_lt_of_le hp2p.one_lt (le_pow_of_pos hp2p.pos he2)
  have hgt3 : 1 < p3 ^ e3 := lt_of_lt_of_le hp3p.one_lt (le_pow_of_pos hp3p.pos he3)
  have hgt4 : 1 < p4 ^ e4 := lt_of_lt_of_le hp4p.one_lt (le_pow_of_pos hp4p.pos he4)
  have hgt5 : 1 < p5 ^ e5 := lt_of_lt_of_le hp5p.one_lt (le_pow_of_pos hp5p.pos he5)
  have hP1_lt : sigma 1 P1 < 2 * P1 :=
    deficient_sigma (hdef P1 (Nat.mem_properDivisors.mpr
      ⟨dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _)
        (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _))),
       calc P1 < P1 * p2 ^ e2 := lt_mul_of_one_lt_right hP1_pos hgt2
         _ < P2 * p3 ^ e3 := lt_mul_of_one_lt_right hP2_pos hgt3
         _ < P3 * p4 ^ e4 := lt_mul_of_one_lt_right hP3_pos hgt4
         _ < P4 * p5 ^ e5 := lt_mul_of_one_lt_right hP4_pos hgt5⟩))
  have hP2_lt : sigma 1 P2 < 2 * P2 :=
    deficient_sigma (hdef P2 (Nat.mem_properDivisors.mpr
      ⟨dvd_trans (dvd_mul_right _ _) (dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _)),
       calc P2 < P2 * p3 ^ e3 := lt_mul_of_one_lt_right hP2_pos hgt3
         _ < P3 * p4 ^ e4 := lt_mul_of_one_lt_right hP3_pos hgt4
         _ < P4 * p5 ^ e5 := lt_mul_of_one_lt_right hP4_pos hgt5⟩))
  have hP3_lt : sigma 1 P3 < 2 * P3 :=
    deficient_sigma (hdef P3 (Nat.mem_properDivisors.mpr
      ⟨dvd_trans (dvd_mul_right _ _) (dvd_mul_right _ _),
       calc P3 < P3 * p4 ^ e4 := lt_mul_of_one_lt_right hP3_pos hgt4
         _ < P4 * p5 ^ e5 := lt_mul_of_one_lt_right hP4_pos hgt5⟩))
  have hP4_lt : sigma 1 P4 < 2 * P4 :=
    deficient_sigma (hdef P4 (Nat.mem_properDivisors.mpr
      ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hP4_pos hgt5⟩))
  have hS4_4 : 4 ∣ sigma 1 P4 := by
    rw [hS4, hS3, hS2, hS1, hSU]
    exact four_dvd_sigma_C hb he1 he2 he3 he4 he5 hp1_ge hp2_191 hp3_193 hp4_197 hp5_199
      hp1_odd hp2_odd hp3_odd hp4_odd hbound
  have hex := excess_in_holes23 hP4_ge hp5_199 he5 hp5p hnp4 hP4_odd
    hS4_4 hP4_lt hP4_hc hP4_sm hbound hweird hdef
  have hSn_mod3 : sigma 1 n % 3 ≠ 0 := by
    intro h3
    have h3n : 3 ∣ n := by
      refine ⟨3 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, ?_⟩
      dsimp only [n, P4, P3, P2, P1, U]; ring
    rcases Nat.dvd_of_mod_eq_zero h3 with ⟨ks, hks⟩
    rcases h3n with ⟨kn, hkn⟩
    dsimp only [n, P4, P3, P2, P1, U] at hkn
    have hadd := (Nat.add_sub_of_le (Nat.le_of_lt (abundant_sigma hweird.1))).symm
    rcases hex with h2 | h22
    · rw [h2] at hadd
      have hmod := congrArg (· % 3) hadd
      rw [hks, hkn] at hmod
      simp [Nat.mul_mod, Nat.add_mod] at hmod
    · rw [h22] at hadd
      have hmod := congrArg (· % 3) hadd
      rw [hks, hkn] at hmod
      simp [Nat.mul_mod, Nat.add_mod] at hmod
  have hSn_mod5 : sigma 1 n % 5 ≠ 0 := by
    intro h5
    have h5n : 5 ∣ n := by
      refine ⟨9 * 5 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5, ?_⟩
      dsimp only [n, P4, P3, P2, P1, U]; ring
    rcases Nat.dvd_of_mod_eq_zero h5 with ⟨ks, hks⟩
    rcases h5n with ⟨kn, hkn⟩
    dsimp only [n, P4, P3, P2, P1, U] at hkn
    have hadd := (Nat.add_sub_of_le (Nat.le_of_lt (abundant_sigma hweird.1))).symm
    rcases hex with h2 | h22
    · rw [h2] at hadd
      have hmod := congrArg (· % 5) hadd
      rw [hks, hkn] at hmod
      simp [Nat.mul_mod, Nat.add_mod] at hmod
    · rw [h22] at hadd
      have hmod := congrArg (· % 5) hadd
      rw [hks, hkn] at hmod
      simp [Nat.mul_mod, Nat.add_mod] at hmod
  have hS4_mod3 : sigma 1 P4 % 3 ≠ 0 := fun h =>
    hSn_mod3 (Nat.dvd_iff_mod_eq_zero.mp (hS5 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hS4_mod5 : sigma 1 P4 % 5 ≠ 0 := fun h =>
    hSn_mod5 (Nat.dvd_iff_mod_eq_zero.mp (hS5 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hS3_mod3 : sigma 1 P3 % 3 ≠ 0 := fun h =>
    hS4_mod3 (Nat.dvd_iff_mod_eq_zero.mp (hS4 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hS3_mod5 : sigma 1 P3 % 5 ≠ 0 := fun h =>
    hS4_mod5 (Nat.dvd_iff_mod_eq_zero.mp (hS4 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hS2_mod3 : sigma 1 P2 % 3 ≠ 0 := fun h =>
    hS3_mod3 (Nat.dvd_iff_mod_eq_zero.mp (hS3 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hS2_mod5 : sigma 1 P2 % 5 ≠ 0 := fun h =>
    hS3_mod5 (Nat.dvd_iff_mod_eq_zero.mp (hS3 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hS1_mod3 : sigma 1 P1 % 3 ≠ 0 := fun h =>
    hS2_mod3 (Nat.dvd_iff_mod_eq_zero.mp (hS2 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hS1_mod5 : sigma 1 P1 % 5 ≠ 0 := fun h =>
    hS2_mod5 (Nat.dvd_iff_mod_eq_zero.mp (hS2 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hSU_mod3 : sigma 1 U % 3 ≠ 0 := fun h =>
    hS1_mod3 (Nat.dvd_iff_mod_eq_zero.mp (hS1 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hSU_mod5 : sigma 1 U % 5 ≠ 0 := fun h =>
    hS1_mod5 (Nat.dvd_iff_mod_eq_zero.mp (hS1 ▸ dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _))
  have hp5_1_pos : 0 < p5 - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 199) hp5_199)
  have hp4_1_pos : 0 < p4 - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 197) hp4_197)
  have hp3_1_pos : 0 < p3 - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 193) hp3_193)
  have hp2_1_pos : 0 < p2 - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 191) hp2_191)
  have hab_p4_C : 2 * P4 * (p4 + 1) < sigma 1 P4 * (p4 + 2) := by
    have hsn_ab := abundant_sigma hweird.1
    have hms := pred_mul_powerSum_lt hp5p.pos e5
    have hmul1 : (p5 - 1) * (2 * n) < (p5 - 1) * (sigma 1 P4 * powerSum p5 e5) := by
      rw [← hS5]
      exact (Nat.mul_lt_mul_left hp5_1_pos).mpr hsn_ab
    have hSP4_pos : 0 < sigma 1 P4 := by
      rw [hS5] at hsn_ab
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at hsn_ab; exact Nat.not_lt_zero _ hsn_ab
    have hmul2 : (p5 - 1) * (sigma 1 P4 * powerSum p5 e5) < sigma 1 P4 * (p5 * p5 ^ e5) := by
      calc (p5 - 1) * (sigma 1 P4 * powerSum p5 e5) = sigma 1 P4 * ((p5 - 1) * powerSum p5 e5) := by ring
        _ < sigma 1 P4 * (p5 * p5 ^ e5) := (Nat.mul_lt_mul_left hSP4_pos).mpr hms
    have hlt3 := hmul1.trans hmul2
    have hL1 : (p5 - 1) * (2 * n) = (2 * P4 * (p5 - 1)) * p5 ^ e5 := by dsimp only [n]; ring
    have hR1 : sigma 1 P4 * (p5 * p5 ^ e5) = (sigma 1 P4 * p5) * p5 ^ e5 := by ring
    rw [hL1, hR1] at hlt3
    have hlt4 : 2 * P4 * (p5 - 1) < sigma 1 P4 * p5 := Nat.lt_of_mul_lt_mul_right hlt3
    have hsub : p5 - 1 + 1 = p5 := Nat.sub_add_cancel hp5p.pos
    have hlt5 : 2 * P4 * (p5 - 1) < sigma 1 P4 * ((p5 - 1) + 1) := by simpa only [hsub] using hlt4
    have hle_s : p4 + 1 ≤ p5 - 1 := Nat.le_sub_of_add_le (Nat.add_assoc p4 1 1 ▸ hp45)
    exact ratio_mono (Nat.succ_pos p4) hle_s hlt5
  have hab_p4_tail : 2 * P3 * (p4 - 1) * (p4 + 1) < sigma 1 P3 * p4 * (p4 + 2) := by
    have hmr := pred_mul_powerSum_lt hp4p.pos e4
    have h1 : (p4 - 1) * (2 * P4 * (p4 + 1)) < (p4 - 1) * (sigma 1 P4 * (p4 + 2)) :=
      (Nat.mul_lt_mul_left hp4_1_pos).mpr hab_p4_C
    have hSP3_pos : 0 < sigma 1 P3 := by
      have := abundant_sigma hweird.1
      rw [hS5, hS4] at this
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul, zero_mul] at this; exact Nat.not_lt_zero _ this
    have h2 : (p4 - 1) * (sigma 1 P4 * (p4 + 2)) < sigma 1 P3 * (p4 * p4 ^ e4) * (p4 + 2) := by
      rw [hS4]
      calc (p4 - 1) * (sigma 1 P3 * powerSum p4 e4 * (p4 + 2))
          = sigma 1 P3 * ((p4 - 1) * powerSum p4 e4) * (p4 + 2) := by ring
        _ < sigma 1 P3 * (p4 * p4 ^ e4) * (p4 + 2) := by gcongr
    have hlt := h1.trans h2
    have hL : (p4 - 1) * (2 * P4 * (p4 + 1)) = (2 * P3 * (p4 - 1) * (p4 + 1)) * p4 ^ e4 := by
      dsimp only [P4]; ring
    have hR : sigma 1 P3 * (p4 * p4 ^ e4) * (p4 + 2) = (sigma 1 P3 * p4 * (p4 + 2)) * p4 ^ e4 := by ring
    rw [hL, hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hab_p3_tail : 2 * P2 * (p3 - 1) * (p3 + 1) * (p3 + 3) < sigma 1 P2 * p3 * (p3 + 2) * (p3 + 4) := by
    have h1 := ratio2_mono (by omega : 1 < p3 + 2) hp34 hab_p4_tail
    have hmr := pred_mul_powerSum_lt hp3p.pos e3
    have hSP2_pos : 0 < sigma 1 P2 := by
      have := abundant_sigma hweird.1
      rw [hS5, hS4, hS3] at this
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul, zero_mul, zero_mul] at this; exact Nat.not_lt_zero _ this
    have h2 : (p3 - 1) * (2 * P3 * (p3 + 1) * (p3 + 3)) <
        (p3 - 1) * (sigma 1 P3 * (p3 + 2) * (p3 + 4)) := by
      have h1' : 2 * P3 * (p3 + 1) * (p3 + 3) < sigma 1 P3 * (p3 + 2) * (p3 + 4) := by
        simpa [mul_assoc] using h1
      exact (Nat.mul_lt_mul_left hp3_1_pos).mpr h1'
    have h3 : (p3 - 1) * (sigma 1 P3 * (p3 + 2) * (p3 + 4)) <
        sigma 1 P2 * (p3 * p3 ^ e3) * (p3 + 2) * (p3 + 4) := by
      rw [hS3]
      calc (p3 - 1) * (sigma 1 P2 * powerSum p3 e3 * (p3 + 2) * (p3 + 4))
          = sigma 1 P2 * ((p3 - 1) * powerSum p3 e3) * (p3 + 2) * (p3 + 4) := by ring
        _ < sigma 1 P2 * (p3 * p3 ^ e3) * (p3 + 2) * (p3 + 4) := by gcongr
    have hlt := h2.trans h3
    have hL : (p3 - 1) * (2 * P3 * (p3 + 1) * (p3 + 3)) =
        (2 * P2 * (p3 - 1) * (p3 + 1) * (p3 + 3)) * p3 ^ e3 := by dsimp only [P3]; ring
    have hR : sigma 1 P2 * (p3 * p3 ^ e3) * (p3 + 2) * (p3 + 4) =
        (sigma 1 P2 * p3 * (p3 + 2) * (p3 + 4)) * p3 ^ e3 := by ring
    rw [hL, hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hab_p2_tail : 2 * P1 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5) <
      sigma 1 P1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6) := by
    have hcross : (p2 + 1) * (p2 + 3) * (p2 + 5) * (p3 * (p3 + 2) * (p3 + 4)) ≤
        (p3 - 1) * (p3 + 1) * (p3 + 3) * ((p2 + 2) * (p2 + 4) * (p2 + 6)) := by
      have c1 : (p2 + 1) * p3 ≤ (p3 - 1) * (p2 + 2) := by
        have hp3_1 : 1 ≤ p3 := by omega
        zify [hp3_1] at hp23 ⊢
        nlinarith only [hp23]
      have c2 : (p2 + 3) * (p3 + 2) ≤ (p3 + 1) * (p2 + 4) := by nlinarith only [hp23]
      have c3 : (p2 + 5) * (p3 + 4) ≤ (p3 + 3) * (p2 + 6) := by nlinarith only [hp23]
      calc (p2 + 1) * (p2 + 3) * (p2 + 5) * (p3 * (p3 + 2) * (p3 + 4))
          = ((p2 + 1) * p3) * ((p2 + 3) * (p3 + 2)) * ((p2 + 5) * (p3 + 4)) := by ring
        _ ≤ ((p3 - 1) * (p2 + 2)) * ((p3 + 1) * (p2 + 4)) * ((p3 + 3) * (p2 + 6)) := by gcongr
        _ = (p3 - 1) * (p3 + 1) * (p3 + 3) * ((p2 + 2) * (p2 + 4) * (p2 + 6)) := by ring
    have hden_pos : 0 < p3 * (p3 + 2) * (p3 + 4) := by positivity
    have hmul_p2 : 2 * P2 * (p2 + 1) * (p2 + 3) * (p2 + 5) * (p3 * (p3 + 2) * (p3 + 4)) <
        sigma 1 P2 * (p2 + 2) * (p2 + 4) * (p2 + 6) * (p3 * (p3 + 2) * (p3 + 4)) := by
      calc 2 * P2 * (p2 + 1) * (p2 + 3) * (p2 + 5) * (p3 * (p3 + 2) * (p3 + 4))
          = 2 * P2 * ((p2 + 1) * (p2 + 3) * (p2 + 5) * (p3 * (p3 + 2) * (p3 + 4))) := by ring
        _ ≤ 2 * P2 * ((p3 - 1) * (p3 + 1) * (p3 + 3) * ((p2 + 2) * (p2 + 4) * (p2 + 6))) :=
            Nat.mul_le_mul_left _ hcross
        _ = (2 * P2 * (p3 - 1) * (p3 + 1) * (p3 + 3)) * ((p2 + 2) * (p2 + 4) * (p2 + 6)) := by ring
        _ < (sigma 1 P2 * p3 * (p3 + 2) * (p3 + 4)) * ((p2 + 2) * (p2 + 4) * (p2 + 6)) :=
            Nat.mul_lt_mul_of_pos_right hab_p3_tail (by positivity)
        _ = sigma 1 P2 * (p2 + 2) * (p2 + 4) * (p2 + 6) * (p3 * (p3 + 2) * (p3 + 4)) := by ring
    have hstep_p2 : 2 * P2 * (p2 + 1) * (p2 + 3) * (p2 + 5) <
        sigma 1 P2 * (p2 + 2) * (p2 + 4) * (p2 + 6) := Nat.lt_of_mul_lt_mul_right hmul_p2
    have hmr := pred_mul_powerSum_lt hp2p.pos e2
    have hSP1_pos : 0 < sigma 1 P1 := by
      have := abundant_sigma hweird.1
      rw [hS5, hS4, hS3, hS2] at this
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul, zero_mul, zero_mul, zero_mul] at this; exact Nat.not_lt_zero _ this
    have h2 : (p2 - 1) * (2 * P2 * (p2 + 1) * (p2 + 3) * (p2 + 5)) <
        (p2 - 1) * (sigma 1 P2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) :=
      (Nat.mul_lt_mul_left hp2_1_pos).mpr hstep_p2
    have h3 : (p2 - 1) * (sigma 1 P2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) <
        sigma 1 P1 * (p2 * p2 ^ e2) * (p2 + 2) * (p2 + 4) * (p2 + 6) := by
      rw [hS2]
      calc (p2 - 1) * (sigma 1 P1 * powerSum p2 e2 * (p2 + 2) * (p2 + 4) * (p2 + 6))
          = sigma 1 P1 * ((p2 - 1) * powerSum p2 e2) * (p2 + 2) * (p2 + 4) * (p2 + 6) := by ring
        _ < sigma 1 P1 * (p2 * p2 ^ e2) * (p2 + 2) * (p2 + 4) * (p2 + 6) := by gcongr
    have hlt := h2.trans h3
    have hL : (p2 - 1) * (2 * P2 * (p2 + 1) * (p2 + 3) * (p2 + 5)) =
        (2 * P1 * (p2 - 1) * (p2 + 1) * (p2 + 3) * (p2 + 5)) * p2 ^ e2 := by dsimp only [P2]; ring
    have hR : sigma 1 P1 * (p2 * p2 ^ e2) * (p2 + 2) * (p2 + 4) * (p2 + 6) =
        (sigma 1 P1 * p2 * (p2 + 2) * (p2 + 4) * (p2 + 6)) * p2 ^ e2 := by ring
    rw [hL, hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hS1_eq : sigma 1 P1 = 13 * 31 * powerSum 11 b * powerSum p1 e1 := by rw [hS1, hSU]
  have hS2_eq : sigma 1 P2 = 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 := by
    rw [hS2, hS1_eq]
  have hS3_eq : sigma 1 P3 =
      13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 := by
    rw [hS3, hS2_eq]
  have hS4_eq : sigma 1 P4 =
      13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 * powerSum p4 e4 := by
    rw [hS4, hS3_eq]
  have hS4_big : 100 ≤ sigma 1 P4 := by
    rw [hS4_eq]
    exact Nat.le_mul_of_pos_right _ (powerSum_pos p4 e4) |>.trans'
      (Nat.le_mul_of_pos_right _ (powerSum_pos p3 e3) |>.trans'
        (Nat.le_mul_of_pos_right _ (powerSum_pos p2 e2) |>.trans'
          (Nat.le_mul_of_pos_right _ (powerSum_pos p1 e1) |>.trans'
            (Nat.le_mul_of_pos_right _ (powerSum_pos 11 b) |>.trans' (by decide)))))
  have hE_le : sigma 1 n - 2 * n ≤ sigma 1 P4 := by
    rcases hex with h2 | h22
    · rw [h2]; exact le_trans (by decide : 2 ≤ 100) hS4_big
    · rw [h22]; exact le_trans (by decide : 22 ≤ 100) hS4_big
  have hp41 : p4 % p1 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp4p).mp (Nat.dvd_of_mod_eq_zero h) with h1 | heq
    · subst h1; exact absurd hp1_ge (by decide)
    · clear hbound hweird hdef; omega
  have hp42 : p4 % p2 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp4p).mp (Nat.dvd_of_mod_eq_zero h) with h1 | heq
    · subst h1; exact absurd hp2_191 (by decide)
    · clear hbound hweird hdef; omega
  have hp43 : p4 % p3 ≠ 0 := fun h => by
    rcases (Nat.dvd_prime hp4p).mp (Nat.dvd_of_mod_eq_zero h) with h1 | heq
    · subst h1; exact absurd hp3_193 (by decide)
    · clear hbound hweird hdef; omega
  have hadm4 : adm11 p4 = true := adm11_of_prime hp4p (le_trans (by decide : 13 ≤ 197) hp4_197)
  have hadm5 : adm11 p5 = true := adm11_of_prime hp5p (le_trans (by decide : 13 ≤ 199) hp5_199)
  have heq' : 13 * 31 * powerSum 11 b * powerSum p1 e1 * powerSum p2 e2 * powerSum p3 e3 *
      powerSum p4 e4 * powerSum p5 e5 =
      2 * (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5) +
      (sigma 1 n - 2 * n) := by
    rw [← hS4_eq, ← hS5]
    exact (Nat.add_sub_of_le (Nat.le_of_lt (abundant_sigma hweird.1))).symm
  exact checkBexp_sound hb hp1_mem hp2_mem hp3_mem hp12 hp23 hp2_191 hp3_193 hp4_197 hP3_ge hp34 hp4_odd
    hadm4 hp41 hp42 hp43
    (hSU ▸ hSU_mod3) (hSU ▸ hSU_mod5)
    he1 (hS1_eq ▸ hP1_lt) (hS1_eq ▸ hS1_mod3) (hS1_eq ▸ hS1_mod5)
    he2 (hS2_eq ▸ hP2_lt) (hS2_eq ▸ hS2_mod3) (hS2_eq ▸ hS2_mod5) (hS1_eq ▸ hab_p2_tail)
    he3 (hS3_eq ▸ hP3_lt) (hS3_eq ▸ hS3_mod3) (hS3_eq ▸ hS3_mod5) (hS2_eq ▸ hab_p3_tail)
    he4 (hS4_eq ▸ hP4_lt) (hS4_eq ▸ hS4_mod3) (hS4_eq ▸ hS4_mod5)
    (hS4_eq ▸ hab_p4_C) (hS3_eq ▸ hab_p4_tail)
    (hS4_eq ▸ hS4_big) hex (hS4_eq ▸ hE_le)
    he5 hp45 hadm5 hbound heq' 20 2 hb le_rfl checkAll_ok

end OMA.Erdos470S262

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H4_R1_H1_R3_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1]
  intro hprem xs ys ⟨hxs, hys, hlen⟩ hpw hbound hweird hdef
  rcases xs with _ | ⟨⟨q3, e3⟩, _ | ⟨⟨q5, e5⟩, _ | ⟨⟨q11, b⟩, _ | ⟨x3, xs⟩⟩⟩⟩ <;>
    simp at hxs
  obtain ⟨⟨-, rfl, -, he3⟩, ⟨-, rfl, -, he5⟩, ⟨-, rfl, hb⟩⟩ := hxs
  subst he3; subst he5
  rcases ys with _ | ⟨⟨p1, e1⟩, _ | ⟨⟨p2, e2⟩, _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p4, e4⟩, _ | ⟨⟨p5, e5⟩, _ | ⟨y5, ys⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;>
    try omega
  · simp only [List.foldr_cons] at hys
    obtain ⟨hp1_ge, _, hp1p, hp1_odd, he1, hp12, _, hp2p, hp2_odd, he2,
      hp23, _, hp3p, hp3_odd, he3, hp34, _, hp4p, hp4_odd, he4, hp45, _, hp5p, hp5_odd, he5, -⟩ := hys
    by_cases hp1_195 : 195 ≤ p1
    · exact hprem [(3, 2), (5, 2), (11, b)] [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)]
        ⟨List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, hb, fun h => absurd h (by decide)⟩ List.Forall₂.nil)),
          by simp only [List.foldr_cons, List.foldr_nil]
             have h2_1 : 2 < p1 := lt_of_lt_of_le (by decide : 2 < 195) hp1_195
             have h2_2 : 2 < p2 := lt_of_lt_of_le h2_1 (le_trans (Nat.le_add_right p1 2) hp12)
             have h2_3 : 2 < p3 := lt_of_lt_of_le h2_2 (le_trans (Nat.le_add_right p2 2) hp23)
             have h2_4 : 2 < p4 := lt_of_lt_of_le h2_3 (le_trans (Nat.le_add_right p3 2) hp34)
             have h2_5 : 2 < p5 := lt_of_lt_of_le h2_4 (le_trans (Nat.le_add_right p4 2) hp45)
             exact ⟨hp1_195, h2_1, hp1p, hp1_odd, he1, hp12, h2_2, hp2p, hp2_odd, he2,
               hp23, h2_3, hp3p, hp3_odd, he3, hp34, h2_4, hp4p, hp4_odd, he4,
               hp45, h2_5, hp5p, hp5_odd, he5, trivial⟩,
          rfl⟩ hpw hbound hweird hdef
    have hp1_le : p1 ≤ 194 := Nat.lt_succ_iff.mp (Nat.lt_of_not_le hp1_195)
    have hn_eq : (([(3, 2), (5, 2), (11, b)] ++
          [(p1, e1), (p2, e2), (p3, e3), (p4, e4), (p5, e5)]).map
        fun x : ℕ × ℕ => x.1 ^ x.2).prod =
        9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4 * p5 ^ e5 := by
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, mul_one]
      ring
    rw [hn_eq] at hbound hweird hdef
    have hp1_o : p1 % 2 = 1 := Nat.odd_iff.mp hp1_odd
    have hp2_o : p2 % 2 = 1 := Nat.odd_iff.mp hp2_odd
    have hp3_o : p3 % 2 = 1 := Nat.odd_iff.mp hp3_odd
    have hp4_o : p4 % 2 = 1 := Nat.odd_iff.mp hp4_odd
    have h12 : p1 < p2 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp12
    have h23 : p2 < p3 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp23
    have h34 : p3 < p4 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp34
    have h45 : p4 < p5 := lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hp45
    have h13 : p1 < p3 := lt_trans h12 h23
    have h14 : p1 < p4 := lt_trans h13 h34
    have h15 : p1 < p5 := lt_trans h14 h45
    have h24 : p2 < p4 := lt_trans h23 h34
    have h25 : p2 < p5 := lt_trans h24 h45
    have h35 : p3 < p5 := lt_trans h34 h45
    have hp3 : (3 : ℕ).Prime := by decide
    have hp5 : (5 : ℕ).Prime := by decide
    have hp11 : (11 : ℕ).Prime := by decide
    have hp1_3 : p1 ≠ 3 := ne_of_gt (lt_of_lt_of_le (by decide : 3 < 181) hp1_ge)
    have hp1_5 : p1 ≠ 5 := ne_of_gt (lt_of_lt_of_le (by decide : 5 < 181) hp1_ge)
    have hp1_11 : p1 ≠ 11 := ne_of_gt (lt_of_lt_of_le (by decide : 11 < 181) hp1_ge)
    have hp2_3 : p2 ≠ 3 := ne_of_gt (lt_trans (by decide : 3 < 181) (lt_of_le_of_lt hp1_ge h12))
    have hp2_5 : p2 ≠ 5 := ne_of_gt (lt_trans (by decide : 5 < 181) (lt_of_le_of_lt hp1_ge h12))
    have hp2_11 : p2 ≠ 11 := ne_of_gt (lt_trans (by decide : 11 < 181) (lt_of_le_of_lt hp1_ge h12))
    have hp3_3 : p3 ≠ 3 := ne_of_gt (lt_trans (by decide : 3 < 181) (lt_of_le_of_lt hp1_ge h13))
    have hp3_5 : p3 ≠ 5 := ne_of_gt (lt_trans (by decide : 5 < 181) (lt_of_le_of_lt hp1_ge h13))
    have hp3_11 : p3 ≠ 11 := ne_of_gt (lt_trans (by decide : 11 < 181) (lt_of_le_of_lt hp1_ge h13))
    have hp4_3 : p4 ≠ 3 := ne_of_gt (lt_trans (by decide : 3 < 181) (lt_of_le_of_lt hp1_ge h14))
    have hp4_5 : p4 ≠ 5 := ne_of_gt (lt_trans (by decide : 5 < 181) (lt_of_le_of_lt hp1_ge h14))
    have hp4_11 : p4 ≠ 11 := ne_of_gt (lt_trans (by decide : 11 < 181) (lt_of_le_of_lt hp1_ge h14))
    have hp5_3 : p5 ≠ 3 := ne_of_gt (lt_trans (by decide : 3 < 181) (lt_of_le_of_lt hp1_ge h15))
    have hp5_5 : p5 ≠ 5 := ne_of_gt (lt_trans (by decide : 5 < 181) (lt_of_le_of_lt hp1_ge h15))
    have hp5_11 : p5 ≠ 11 := ne_of_gt (lt_trans (by decide : 11 < 181) (lt_of_le_of_lt hp1_ge h15))
    have hcopU : ∀ {q : ℕ}, q.Prime → q ≠ 3 → q ≠ 5 → q ≠ 11 → Nat.Coprime q (9 * 25 * 11 ^ b) :=
      fun hqp hq3 hq5 hq11 =>
        Erdos470S262.coprime_mul_of_primes
          (Erdos470S262.coprime_mul_of_primes
            (show Nat.Coprime _ (3 ^ 2) from Erdos470S262.coprime_pow_of_ne hqp hp3 hq3)
            (show Nat.Coprime _ (5 ^ 2) from Erdos470S262.coprime_pow_of_ne hqp hp5 hq5))
          (Erdos470S262.coprime_pow_of_ne hqp hp11 hq11)
    have hcopU_p1 : p1.Coprime (9 * 25 * 11 ^ b) := hcopU hp1p hp1_3 hp1_5 hp1_11
    have hcop1_p2 : p2.Coprime (9 * 25 * 11 ^ b * p1 ^ e1) :=
      Erdos470S262.coprime_mul_of_primes (hcopU hp2p hp2_3 hp2_5 hp2_11)
        (Erdos470S262.coprime_pow_of_ne hp2p hp1p (ne_of_gt h12))
    have hcop2_p3 : p3.Coprime (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2) :=
      Erdos470S262.coprime_mul_of_primes
        (Erdos470S262.coprime_mul_of_primes (hcopU hp3p hp3_3 hp3_5 hp3_11)
          (Erdos470S262.coprime_pow_of_ne hp3p hp1p (ne_of_gt h13)))
        (Erdos470S262.coprime_pow_of_ne hp3p hp2p (ne_of_gt h23))
    have hcop3_p4 : p4.Coprime (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3) :=
      Erdos470S262.coprime_mul_of_primes
        (Erdos470S262.coprime_mul_of_primes
          (Erdos470S262.coprime_mul_of_primes (hcopU hp4p hp4_3 hp4_5 hp4_11)
            (Erdos470S262.coprime_pow_of_ne hp4p hp1p (ne_of_gt h14)))
          (Erdos470S262.coprime_pow_of_ne hp4p hp2p (ne_of_gt h24)))
        (Erdos470S262.coprime_pow_of_ne hp4p hp3p (ne_of_gt h34))
    have hcop4_p5 : p5.Coprime (9 * 25 * 11 ^ b * p1 ^ e1 * p2 ^ e2 * p3 ^ e3 * p4 ^ e4) :=
      Erdos470S262.coprime_mul_of_primes
        (Erdos470S262.coprime_mul_of_primes
          (Erdos470S262.coprime_mul_of_primes
            (Erdos470S262.coprime_mul_of_primes (hcopU hp5p hp5_3 hp5_5 hp5_11)
              (Erdos470S262.coprime_pow_of_ne hp5p hp1p (ne_of_gt h15)))
            (Erdos470S262.coprime_pow_of_ne hp5p hp2p (ne_of_gt h25)))
          (Erdos470S262.coprime_pow_of_ne hp5p hp3p (ne_of_gt h35)))
        (Erdos470S262.coprime_pow_of_ne hp5p hp4p (ne_of_gt h45))
    exact Erdos470S262.solve_case hb he1 he2 he3 he4 he5 hp1_ge hp1_le hp12 hp23 hp34 hp45
      hp1p hp2p hp3p hp4p hp5p hp1_o hp2_o hp3_o hp4_o hbound hweird hdef
      hcopU_p1 hcop1_p2 hcop2_p3 hcop3_p4 hcop4_p5
