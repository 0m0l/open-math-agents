import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

/-!
Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1:
closes [(3,1,true),(5,3,false),(7,1,true),(37,1,false),(67,1,false)] 127 3 (10^21) ->
closes [(3,1,true),(5,2,false),(7,1,true),(37,1,false),(67,1,false)] 69 3 (10^21).
Abundancy kills b>=3, q<127 except (3,1,1,113) which is killed by HalfCover 18 + 3|sigma(5^3).
For b=2, HalfCover 18 leaves E in {2,14}, and kernel-verified checkB2 kills all (d,f,q,c,r,g).
-/

namespace OMA.Erdos470S212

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

private lemma powerSum_ratio_mono {p k e : ℕ} (_hp : 0 < p) (hke : k ≤ e) :
    powerSum p k * p ^ e ≤ powerSum p e * p ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hke
  clear hke
  rw [pow_add]
  have h : powerSum p k * p ^ m ≤ powerSum p (k + m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show k + (m + 1) = (k + m) + 1 by omega, powerSum, pow_succ]
      calc powerSum p k * (p ^ m * p) = p * (powerSum p k * p ^ m) := by ring
        _ ≤ p * powerSum p (k + m) := Nat.mul_le_mul_left p ih
        _ ≤ 1 + p * powerSum p (k + m) := Nat.le_add_left _ _
  calc powerSum p k * (p ^ k * p ^ m) = (powerSum p k * p ^ m) * p ^ k := by ring
    _ ≤ powerSum p (k + m) * p ^ k := Nat.mul_le_mul_right _ h

private lemma powerSum_pos (p e : ℕ) : 0 < powerSum p e := by
  induction e with
  | zero => simp [powerSum]
  | succ e ih => simp only [powerSum]; omega

private lemma powerSum_split (p k : ℕ) :
    powerSum p (k + 1) = p ^ (k + 1) + powerSum p k := by
  rw [powerSum_eq_sum, powerSum_eq_sum, Finset.sum_range_succ, add_comm]

private lemma pred_mul_powerSum_lt {p : ℕ} (hp : 0 < p) (e : ℕ) :
    (p - 1) * powerSum p e < p * p ^ e := by
  induction e with
  | zero => simp [powerSum]; omega
  | succ e ih =>
    rw [powerSum, mul_add, pow_succ]
    have h1 : (p - 1) * (p * powerSum p e) = p * ((p - 1) * powerSum p e) := by ring
    rw [h1]
    have h2 : p * ((p - 1) * powerSum p e) ≤ p * (p * p ^ e - 1) :=
      Nat.mul_le_mul_left p (by omega)
    have h3 : 1 ≤ p * p ^ e := Nat.mul_pos hp (pow_pos hp _)
    have hp1 : 1 ≤ p := hp
    zify [hp1, h3] at h2 ⊢
    nlinarith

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

private def holes18 : List ℕ := [2, 14, 17]

private def initDs357 : List ℕ :=
  [1, 3].flatMap fun a =>
    [1, 5, 25].flatMap fun b =>
      [1, 7].map fun c => a * b * c

private lemma baseCoverAndSmall :
    Covered (1301475 : ℕ).properDivisors 18 1261835 ∧ SmallCovered 1301475 18 holes18 := by
  have h : checkDivSet initDs357 [37, 67] 1301475 7 18 1261853 holes18 = true := by
    decide +kernel
  exact checkDivSet_sound h

private lemma baseHalfCover : HalfCover 18 1301475 :=
  ⟨1261835, by decide, baseCoverAndSmall.1⟩

private lemma res5 : Residues 1301475 5 7 :=
  checkResidues_sound (ds := [1, 3, 7]) (by decide)

private lemma res37 : Residues 1301475 37 54 :=
  checkResidues_sound (ds := [1, 3, 5, 7, 15, 21, 25]) (by decide +kernel)

private lemma res67 : Residues 1301475 67 84 :=
  checkResidues_sound (ds := [1, 3, 5, 7, 15, 21, 25, 35]) (by decide +kernel)

private lemma halfCover_base_pows {b d f : ℕ} (hb : 2 ≤ b) (hd : 1 ≤ d) (hf : 1 ≤ f) :
    HalfCover 18 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f) := by
  obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hb
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hd
  obtain ⟨f, rfl⟩ := Nat.exists_eq_add_of_le hf
  let m0 : ℕ := 1301475
  let m1 := m0 * 5 ^ b
  let m2 := m1 * 37 ^ d
  have hm0 : 0 < m0 := by decide
  have hm1 : 0 < m1 := Nat.mul_pos hm0 (pow_pos (by decide) _)
  have hm2 : 0 < m2 := Nat.mul_pos hm1 (pow_pos (by decide) _)
  have hd0 : m0 ∣ m0 := dvd_rfl
  have hd1 : m0 ∣ m1 := dvd_mul_right _ _
  have hd2 : m0 ∣ m2 := hd1.trans (dvd_mul_right _ _)
  have h1 := baseHalfCover.mul_base_pow hm0 (by decide) hd0 res5 (by decide) b
  have h2 := h1.mul_base_pow hm1 (by decide) hd1 res37 (by decide) d
  have h3 := h2.mul_base_pow hm2 (by decide) hd2 res67 (by decide) f
  have heq : m2 * 67 ^ f = 3 * 5 ^ (2 + b) * 7 * 37 ^ (1 + d) * 67 ^ (1 + f) := by
    dsimp [m2, m1, m0]
    simp only [pow_add, pow_one]
    ring
  exact heq ▸ h3

private lemma covered_complement {C T : ℕ} (hC : 0 < C) (hcov : Covered C.properDivisors 18 T)
    (hSC_lt : sigma 1 C < 2 * C) (hSC_ge : 2 * C ≤ sigma 1 C + 76) (hCT : C ≤ 2 * T) :
    Covered C.properDivisors 18 (C - 94) := by
  intro x hx1 hx2
  by_cases hxT : x ≤ T
  · exact hcov x hx1 hxT
  · have htot : ∑ d ∈ C.properDivisors, d = sigma 1 C - C := by
      have h1 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := C)
      rw [← sigma_one_apply] at h1
      omega
    have hy1 : 18 ≤ sigma 1 C - C - x := by omega
    have hy2 : sigma 1 C - C - x ≤ T := by omega
    obtain ⟨t, ht, hsum⟩ := hcov (sigma 1 C - C - x) hy1 hy2
    refine ⟨C.properDivisors \ t, Finset.sdiff_subset, ?_⟩
    have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
    omega

private lemma lastPrime_excess_le_17 {C s h : ℕ} (hCbig : 1000000000 ≤ C) (hs : 73 ≤ s)
    (hh : 1 ≤ h) (hs_prime : s.Prime) (hnsC : ¬ s ∣ C) (hCodd : C % 2 = 1)
    (hSC4 : 4 ∣ sigma 1 C) (hSCdef : sigma 1 C < 2 * C)
    (hcC : HalfCover 18 C)
    (hn_lt : C * s ^ h < 10 ^ 21)
    (hw : (C * s ^ h).Weird) (hdef : ∀ d ∈ (C * s ^ h).properDivisors, d.Deficient) :
    sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≤ 17 := by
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
    have hstep : 38 * s + 36 ≤ C := by omega
    have hCn : HalfCover 18 n := hcC.mul_new_pow (by omega) hs_prime.pos hnsC hstep h
    obtain ⟨T, hT, hcov⟩ := hCn
    have hs_dvd : s ∣ n := dvd_mul_of_dvd_right (dvd_pow_self s (by omega)) C
    have hex_le := excess_le_half_of_prime hw.1 hdef hs_prime (by omega) hs_dvd
    by_contra h18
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
    by_cases hgap : 78 ≤ 2 * C - sigma 1 C
    · have hs_lt : 78 * s < 2 * C := by
        have h1 : (2 * C - sigma 1 C) * s < sigma 1 C := by omega
        have h2 : 78 * s ≤ (2 * C - sigma 1 C) * s := Nat.mul_le_mul_right s hgap
        omega
      have hstep : 38 * s + 36 ≤ C := by omega
      have hCn : HalfCover 18 n := hcC.mul_new_pow (by omega) hs_prime.pos hnsC hstep 1
      obtain ⟨T, hT, hcov⟩ := hCn
      have hs_dvd : s ∣ n := by rw [hns]; exact dvd_mul_left s C
      have hex_le := excess_le_half_of_prime hw.1 hdef hs_prime (by omega) hs_dvd
      by_contra h18
      obtain ⟨t, ht, hsum⟩ := hcov (sigma 1 n - 2 * n) (by omega) (by omega)
      exact hw.2 (pp_of_sum hw.1 ⟨t, ht, hsum⟩)
    · have hgap_le : 2 * C ≤ sigma 1 C + 76 := by
        obtain ⟨k, hk⟩ := hSC4
        omega
      obtain ⟨T, hT, hcovT⟩ := hcC
      have hcovC := covered_complement (by omega) hcovT hSCdef hgap_le hT
      have hC_dvd : C ∣ n := by rw [hns]; exact dvd_mul_right C s
      have hCn_pos : 0 < n := by rw [hns]; exact Nat.mul_pos (by omega) hs_prime.pos
      have hC_prop : C.properDivisors ⊆ n.properDivisors := properDivisors_mono hC_dvd hCn_pos
      set S := sigma 1 C
      set E := sigma 1 n - 2 * n
      have hprod_le : (2 * C - S) * s ≤ 76 * s := Nat.mul_le_mul_right s (by omega)
      have hprod_ge : 2 * s ≤ (2 * C - S) * s := Nat.mul_le_mul_right s h2le
      have hE_ub : E ≤ 2 * C - 94 := by
        change sigma 1 n - 2 * n ≤ 2 * C - 94
        omega
      by_contra h18
      by_cases hE1 : E ≤ C - 94
      · obtain ⟨t, ht, hsum⟩ := hcovC E (by omega) hE1
        exact hw.2 (pp_of_sum hw.1 ⟨t, ht.trans hC_prop, hsum⟩)
      · by_cases hE2 : C + 18 ≤ E
        · obtain ⟨t, ht, hsum⟩ := hcovC (E - C) (by omega) (by omega)
          have hC_mem : C ∈ n.properDivisors := by
            rw [hns]
            exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right C s, lt_mul_of_one_lt_right (by omega) hs_prime.one_lt⟩
          have hC_not : C ∉ t := fun hm => (Nat.mem_properDivisors.mp (ht hm)).2.ne rfl
          refine hw.2 (pp_of_sum hw.1 ⟨insert C t, Finset.insert_subset_iff.mpr ⟨hC_mem, ht.trans hC_prop⟩, ?_⟩)
          rw [Finset.sum_insert hC_not, hsum]; omega
        · have hs_big : 1000 ≤ s := by omega
          have h2s : 2 * s ≤ C + 92 := by omega
          obtain ⟨t, ht, hsum⟩ := hcovC (E - s) (by omega) (by omega)
          have hs_mem : s ∈ n.properDivisors := by
            rw [hns]
            exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left s C, lt_mul_of_one_lt_left hs_prime.pos (by omega)⟩
          have hs_not : s ∉ t := fun hm => hnsC (Nat.mem_properDivisors.mp (ht hm)).1
          refine hw.2 (pp_of_sum hw.1 ⟨insert s t, Finset.insert_subset_iff.mpr ⟨hs_mem, ht.trans hC_prop⟩, ?_⟩)
          rw [Finset.sum_insert hs_not, hsum]; omega

private lemma excess_in_holes_of_halfCover {C s h : ℕ} (hCbig : 1000000000 ≤ C) (hs : 73 ≤ s)
    (hh : 1 ≤ h) (hs_prime : s.Prime) (hnsC : ¬ s ∣ C) (_hCodd : C % 2 = 1)
    (hSC4 : 4 ∣ sigma 1 C) (hSCdef : sigma 1 C < 2 * C)
    (hcC : HalfCover 18 C) (hsmC : SmallCovered C 18 holes18)
    (_h1301475 : 1301475 ∣ C)
    (hn_lt : C * s ^ h < 10 ^ 21)
    (hw : (C * s ^ h).Weird) (hdef : ∀ d ∈ (C * s ^ h).properDivisors, d.Deficient) :
    sigma 1 (C * s ^ h) - 2 * (C * s ^ h) = 2 ∨
      sigma 1 (C * s ^ h) - 2 * (C * s ^ h) = 14 := by
  have hle := lastPrime_excess_le_17 hCbig hs hh hs_prime hnsC _hCodd hSC4 hSCdef hcC hn_lt hw hdef
  have hcop : s.Coprime C := hs_prime.coprime_iff_not_dvd.mpr hnsC
  have hsn : sigma 1 (C * s ^ h) = sigma 1 C * powerSum s h := sigma_mul_pow hcop hs_prime
  have h2sig : 2 ∣ sigma 1 (C * s ^ h) := by
    rw [hsn]
    exact dvd_mul_of_dvd_left (dvd_trans (by decide : 2 ∣ 4) hSC4) _
  have hE_even : (sigma 1 (C * s ^ h) - 2 * (C * s ^ h)) % 2 = 0 := by
    obtain ⟨k, hk⟩ := h2sig
    rw [hk, ← Nat.mul_sub_left_distrib, Nat.mul_mod_right]
  by_contra hnot
  have h18 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) < 18 := Nat.lt_succ_of_le hle
  have hne2 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≠ 2 := fun h => hnot (Or.inl h)
  have hne14 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≠ 14 := fun h => hnot (Or.inr h)
  have hne17 : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ≠ 17 := fun h => by
    rw [h] at hE_even; simp at hE_even
  have hnot_mem : sigma 1 (C * s ^ h) - 2 * (C * s ^ h) ∉ holes18 := by
    intro hmem
    simp only [holes18, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with h2 | h14 | h17
    · exact hne2 h2
    · exact hne14 h14
    · exact hne17 h17
  have hCpos : 0 < C := Nat.lt_of_lt_of_le (by decide : 0 < 1000000000) hCbig
  have hsm_n : SmallCovered (C * s ^ h) 18 holes18 :=
    smallCovered_mono (dvd_mul_right C (s ^ h)) (Nat.mul_pos hCpos (pow_pos hs_prime.pos _)) hsmC
  obtain ⟨t, ht, hsum⟩ := hsm_n (sigma 1 (C * s ^ h) - 2 * (C * s ^ h)) h18 hnot_mem
  exact hw.2 (pp_of_sum hw.1 ⟨t, ht, hsum⟩)

private lemma ratio_mono {a b x y : ℕ} (hx : 0 < x) (hxy : x ≤ y)
    (h : 2 * b * y < a * (y + 1)) : 2 * b * x < a * (x + 1) := by
  have hcross : (y + 1) * x ≤ (x + 1) * y := by
    calc (y + 1) * x = x * y + x := by ring
      _ ≤ x * y + y := Nat.add_le_add_left hxy _
      _ = (x + 1) * y := by ring
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have hmul : 2 * b * x * y < a * (x + 1) * y := by
    calc 2 * b * x * y = (2 * b * y) * x := by ring
      _ < (a * (y + 1)) * x := Nat.mul_lt_mul_of_pos_right h hx
      _ = a * ((y + 1) * x) := by ring
      _ ≤ a * ((x + 1) * y) := Nat.mul_le_mul_left a hcross
      _ = a * (x + 1) * y := by ring
  exact Nat.lt_of_mul_lt_mul_right hmul

private def limit21 : ℕ := 10 ^ 21

private def qlist26 : List ℕ :=
  [71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197]

private lemma prime_q_in_qlist26 {q : ℕ} (hq71 : 71 ≤ q) (hq197 : q ≤ 197) (hp : q.Prime) :
    q ∈ qlist26 := by
  have hall : (List.range' 71 127).all (fun p => !decide p.Prime || qlist26.elem p) = true := by
    decide +kernel
  have hmem : q ∈ List.range' 71 127 := List.mem_range'.mpr ⟨q - 71, by omega, by omega⟩
  have h1 := List.all_eq_true.mp hall q hmem
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, List.elem_eq_mem,
    decide_eq_true_eq] at h1
  exact h1.resolve_left (fun hnp => hnp hp)

private def adm67 (p : ℕ) : Bool :=
  (p % 3 != 0) && (p % 5 != 0) && (p % 7 != 0) && (p % 11 != 0) && (p % 13 != 0) &&
  (p % 17 != 0) && (p % 19 != 0) && (p % 23 != 0) && (p % 29 != 0) && (p % 31 != 0) &&
  (p % 37 != 0) && (p % 41 != 0) && (p % 43 != 0) && (p % 47 != 0) && (p % 53 != 0) &&
  (p % 59 != 0) && (p % 61 != 0) && (p % 67 != 0)

private lemma adm67_prime {p : ℕ} (hp : p.Prime) (h67 : 67 < p) : adm67 p = true := by
  have hmod (k : ℕ) (hk : 2 ≤ k) (hkp : k < p) : p % k ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with h | h <;> omega
  simp only [adm67, Bool.and_eq_true, bne_iff_ne]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hmod 3 (by decide) (by omega), hmod 5 (by decide) (by omega)⟩,
    hmod 7 (by decide) (by omega)⟩, hmod 11 (by decide) (by omega)⟩,
    hmod 13 (by decide) (by omega)⟩, hmod 17 (by decide) (by omega)⟩,
    hmod 19 (by decide) (by omega)⟩, hmod 23 (by decide) (by omega)⟩,
    hmod 29 (by decide) (by omega)⟩, hmod 31 (by decide) (by omega)⟩,
    hmod 37 (by decide) (by omega)⟩, hmod 41 (by decide) (by omega)⟩,
    hmod 43 (by decide) (by omega)⟩, hmod 47 (by decide) (by omega)⟩,
    hmod 53 (by decide) (by omega)⟩, hmod 59 (by decide) (by omega)⟩,
    hmod 61 (by decide) (by omega)⟩, hmod 67 (by decide) (by omega)⟩

private def checkH1 (C SC r : ℕ) : Bool :=
  let A2 := 2 * C - SC
  ([2, 14] : List ℕ).all fun E =>
    ((SC - E) % A2 != 0) ||
      decide ((SC - E) / A2 ≤ r) ||
      decide (limit21 ≤ C * ((SC - E) / A2))

private lemma checkH1_sound {C SC r s E : ℕ} (hchk : checkH1 C SC r = true)
    (hE : E = 2 ∨ E = 14) (hSC_lt : SC < 2 * C) (hE_le : E ≤ SC)
    (hrs : r < s) (hsize : C * s < limit21)
    (heq : SC * (s + 1) = 2 * (C * s) + E) : False := by
  unfold checkH1 at hchk
  simp only [List.all_eq_true, Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hchk
  have hmem : E ∈ ([2, 14] : List ℕ) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hE
  have hbody := hchk E hmem
  have hA2_pos : 0 < 2 * C - SC := by omega
  have hmul : (2 * C - SC) * s = SC - E := by
    have h1 : (2 * C - SC) * s + SC * s = 2 * C * s := by
      rw [← add_mul, Nat.sub_add_cancel hSC_lt.le]
    have h2 : SC * (s + 1) = SC * s + SC := by ring
    zify [hSC_lt.le, hE_le] at h1 h2 heq ⊢
    linarith
  have hmod : (SC - E) % (2 * C - SC) = 0 := by rw [← hmul, Nat.mul_mod_right]
  have hdiv : (SC - E) / (2 * C - SC) = s := by rw [← hmul, Nat.mul_div_cancel_left _ hA2_pos]
  rcases hbody with (hne | hle) | hbig
  · exact hne hmod
  · rw [hdiv] at hle; omega
  · rw [hdiv] at hbig; omega

private def checkHge2Loop (C SC s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, h =>
    let psh := s ^ h
    if limit21 ≤ C * psh then true
    else
      let sig := SC * powerSum s h
      let rhs := 2 * (C * psh)
      decide (sig ≠ rhs + 2) && decide (sig ≠ rhs + 14) && checkHge2Loop C SC s fuel (h + 1)

private lemma checkHge2Loop_sound {C SC s h E : ℕ} (hh : 2 ≤ h) (hE : E = 2 ∨ E = 14)
    (hs1 : 1 ≤ s) (hsize : C * s ^ h < limit21)
    (heq : SC * powerSum s h = 2 * (C * s ^ h) + E) :
    ∀ fuel h0, h0 ≤ h → 2 ≤ h0 → checkHge2Loop C SC s fuel h0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hchk; simp [checkHge2Loop] at hchk
  | succ fuel ih =>
    intro h0 hle h2 hchk
    unfold checkHge2Loop at hchk
    have hnot_lim : ¬ limit21 ≤ C * s ^ h0 := by
      have h1 : s ^ h0 ≤ s ^ h := Nat.pow_le_pow_right hs1 hle
      have h2' : C * s ^ h0 ≤ C * s ^ h := Nat.mul_le_mul_left C h1
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
    by_cases heqh : h0 = h
    · subst heqh
      rcases hE with rfl | rfl
      · exact hchk.1.1 heq
      · exact hchk.1.2 heq
    · exact ih (h0 + 1) (by omega) (by omega) hchk.2

private def checkHge2 (C SC r : ℕ) : Bool :=
  let A2 := 2 * C - SC
  let s := SC / A2 + 1
  if SC % A2 == 0 then true
  else if s < r + 2 then true
  else if s % 2 == 0 then true
  else if limit21 ≤ C * s ^ 2 then true
  else checkHge2Loop C SC s 30 2

private lemma checkHge2_sound {C SC r s h E : ℕ} (hchk : checkHge2 C SC r = true)
    (hE : E = 2 ∨ E = 14) (hSC_lt : SC < 2 * C) (hSC_big : 15 ≤ SC)
    (hh : 2 ≤ h) (hrs : r + 2 ≤ s) (hs_odd : s % 2 = 1) (hr_big : 73 ≤ r)
    (hsize : C * s ^ h < limit21) (heq : SC * powerSum s h = 2 * (C * s ^ h) + E) : False := by
  set A2 := 2 * C - SC
  have hA2_pos : 0 < A2 := by omega
  have hsplit_eq : A2 * s ^ h + E = SC * powerSum s (h - 1) := by
    have hh1 : h - 1 + 1 = h := by omega
    have hps := powerSum_split s (h - 1)
    rw [hh1] at hps
    have h1 : SC * powerSum s h = SC * s ^ h + SC * powerSum s (h - 1) := by rw [hps]; ring
    have h2 : A2 * s ^ h + SC * s ^ h = 2 * (C * s ^ h) := by
      have := Nat.sub_add_cancel hSC_lt.le
      calc A2 * s ^ h + SC * s ^ h = (A2 + SC) * s ^ h := by ring
        _ = (2 * C) * s ^ h := by rw [this]
        _ = 2 * (C * s ^ h) := by ring
    omega
  have hSC_lt_A2s : SC < A2 * s := by
    have hh2 : h - 2 + 1 = h - 1 := by omega
    have hps2 := powerSum_split s (h - 2)
    rw [hh2] at hps2
    have hpos2 : 1 ≤ powerSum s (h - 2) := powerSum_pos s (h - 2)
    have hge_E : E < SC * powerSum s (h - 2) := by
      have : SC ≤ SC * powerSum s (h - 2) := Nat.le_mul_of_pos_right SC hpos2
      omega
    have hgt : SC * s ^ (h - 1) < A2 * s ^ h := by
      rw [hps2] at hsplit_eq
      have : SC * (s ^ (h - 1) + powerSum s (h - 2)) = SC * s ^ (h - 1) + SC * powerSum s (h - 2) := by ring
      omega
    have hpow : s ^ h = s * s ^ (h - 1) := by
      obtain ⟨k, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
      simp [pow_succ']
    rw [hpow] at hgt
    have hgt' : SC * s ^ (h - 1) < (A2 * s) * s ^ (h - 1) := by simpa [mul_assoc] using hgt
    exact Nat.lt_of_mul_lt_mul_right hgt'
  have hA2s1_lt_SC : A2 * (s - 1) < SC := by
    have hm := pred_mul_powerSum_lt (by omega : 0 < s) (h - 1)
    have hh1 : h - 1 + 1 = h := by omega
    have hpow : s * s ^ (h - 1) = s ^ h := by rw [← pow_succ', hh1]
    rw [hpow] at hm
    have hmul : (s - 1) * A2 * s ^ h < SC * s ^ h := by
      have h1 : (s - 1) * A2 * s ^ h ≤ (s - 1) * (A2 * s ^ h + E) := by
        have : (s - 1) * A2 * s ^ h = (s - 1) * (A2 * s ^ h) := by ring
        nlinarith
      have h2 : (s - 1) * (A2 * s ^ h + E) = SC * ((s - 1) * powerSum s (h - 1)) := by
        rw [hsplit_eq]; ring
      have h3 : SC * ((s - 1) * powerSum s (h - 1)) < SC * s ^ h :=
        (Nat.mul_lt_mul_left (by omega)).mpr hm
      exact lt_of_le_of_lt h1 (h2 ▸ h3)
    have hlt := Nat.lt_of_mul_lt_mul_right hmul
    nlinarith
  have hmod_ne : SC % A2 ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hz
    have hlt1 : A2 * (s - 1) < A2 * k := hk ▸ hA2s1_lt_SC
    have hlt2 : A2 * k < A2 * s := hk ▸ hSC_lt_A2s
    have hk1 : s - 1 < k := Nat.lt_of_mul_lt_mul_left hlt1
    have hk2 : k < s := Nat.lt_of_mul_lt_mul_left hlt2
    omega
  have hdiv_eq : SC / A2 + 1 = s := by
    have h1 : SC / A2 = s - 1 := by
      have hq := Nat.div_add_mod SC A2
      have hr := Nat.mod_lt SC hA2_pos
      have hle_s : ¬ s ≤ SC / A2 := fun hsle => by
        have hm1 : A2 * s ≤ A2 * (SC / A2) := Nat.mul_le_mul_left A2 hsle
        omega
      have hge_s : ¬ SC / A2 < s - 1 := fun hslt => by
        have hm2 : A2 * (SC / A2) ≤ A2 * (s - 2) := Nat.mul_le_mul_left A2 (by omega)
        have hlt2 : A2 * (SC / A2) + A2 ≤ A2 * (s - 1) := by nlinarith
        omega
      omega
    omega
  unfold checkHge2 at hchk
  dsimp only at hchk
  have hmod_f : (SC % (2 * C - SC) == 0) = false := beq_false_of_ne hmod_ne
  rw [if_neg (by simp [hmod_f]), show SC / (2 * C - SC) + 1 = s from hdiv_eq] at hchk
  have hnot_r : ¬ s < r + 2 := by omega
  have hnot_even : (s % 2 == 0) = false := beq_false_of_ne (by omega)
  have hnot_lim2 : ¬ limit21 ≤ C * s ^ 2 := by
    have h1 : s ^ 2 ≤ s ^ h := Nat.pow_le_pow_right (by omega) hh
    have h2 : C * s ^ 2 ≤ C * s ^ h := Nat.mul_le_mul_left C h1
    omega
  rw [if_neg hnot_r, if_neg (by simp [hnot_even]), if_neg hnot_lim2] at hchk
  exact checkHge2Loop_sound hh hE (by omega) hsize heq 30 2 hh le_rfl hchk

private def checkCNode (C SC r : ℕ) : Bool :=
  if 2 * C ≤ SC then true
  else if SC % 3 == 0 then true
  else if SC * (r + 2) ≤ 2 * C * (r + 1) then true
  else checkH1 C SC r && checkHge2 C SC r

private lemma checkCNode_sound {C SC r s h E : ℕ} (hchk : checkCNode C SC r = true)
    (hSC_lt : SC < 2 * C) (hSC_mod3 : SC % 3 ≠ 0) (hab_r : 2 * C * (r + 1) < SC * (r + 2))
    (hSC_big : 15 ≤ SC) (hE : E = 2 ∨ E = 14) (hE_le : E ≤ SC)
    (hh : 1 ≤ h) (hrs : r + 2 ≤ s) (hs_odd : s % 2 = 1) (hr_big : 73 ≤ r)
    (hsize : C * s ^ h < limit21) (heq : SC * powerSum s h = 2 * (C * s ^ h) + E) : False := by
  unfold checkCNode at hchk
  rw [if_neg (Nat.not_le.mpr hSC_lt)] at hchk
  have h3f : (SC % 3 == 0) = false := beq_false_of_ne hSC_mod3
  rw [if_neg (by simp [h3f]), if_neg (Nat.not_le.mpr hab_r), Bool.and_eq_true] at hchk
  by_cases hh1 : h = 1
  · subst hh1
    have heq1 : SC * (s + 1) = 2 * (C * s) + E := by
      simpa [powerSum, Nat.add_comm] using heq
    exact checkH1_sound hchk.1 hE hSC_lt hE_le (by omega) (by simpa using hsize) heq1
  · exact checkHge2_sound hchk.2 hE hSC_lt hSC_big (by omega) hrs hs_odd hr_big hsize heq

private def checkG (Pc Sc r : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, g =>
    let C := Pc * r ^ g
    if limit21 ≤ C * (r + 2) then true
    else checkCNode C (Sc * powerSum r g) r && checkG Pc Sc r fuel (g + 1)

private lemma checkG_sound {Pc Sc r g s h E : ℕ} (hg : 1 ≤ g)
    (hSC_lt : Sc * powerSum r g < 2 * (Pc * r ^ g)) (hSC_mod3 : (Sc * powerSum r g) % 3 ≠ 0)
    (hab_r : 2 * (Pc * r ^ g) * (r + 1) < Sc * powerSum r g * (r + 2))
    (hSC_big : 15 ≤ Sc * powerSum r g) (hE : E = 2 ∨ E = 14) (hE_le : E ≤ Sc * powerSum r g)
    (hh : 1 ≤ h) (hrs : r + 2 ≤ s) (hs_odd : s % 2 = 1) (hr_big : 73 ≤ r)
    (hsize : Pc * r ^ g * s ^ h < limit21)
    (heq : Sc * powerSum r g * powerSum s h = 2 * (Pc * r ^ g * s ^ h) + E) :
    ∀ fuel g0, g0 ≤ g → 1 ≤ g0 → checkG Pc Sc r fuel g0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ hchk; simp [checkG] at hchk
  | succ fuel ih =>
    intro g0 hle hg0 hchk
    unfold checkG at hchk
    have hnot_lim : ¬ limit21 ≤ Pc * r ^ g0 * (r + 2) := by
      have h1 : r ^ g0 ≤ r ^ g := Nat.pow_le_pow_right (by omega) hle
      have h2 : r + 2 ≤ s ^ h := (by omega : r + 2 ≤ s).trans (le_pow_of_pos (by omega) hh)
      have h3 : Pc * r ^ g0 * (r + 2) ≤ Pc * r ^ g * s ^ h :=
        Nat.mul_le_mul (Nat.mul_le_mul_left Pc h1) h2
      omega
    rw [if_neg hnot_lim, Bool.and_eq_true] at hchk
    by_cases heqg : g0 = g
    · subst heqg
      exact checkCNode_sound hchk.1 hSC_lt hSC_mod3 hab_r hSC_big hE hE_le hh hrs hs_odd hr_big hsize heq
    · exact ih (g0 + 1) (by omega) (by omega) hchk.2

private def checkRloop (Pc Sc q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, r =>
    if limit21 ≤ Pc * r * (r + 2) then true
    else if Sc * r * (r + 2) ≤ 2 * Pc * (r - 1) * (r + 1) then true
    else
      (if adm67 r && (r % q != 0) then checkG Pc Sc r 25 1 else true) &&
        checkRloop Pc Sc q fuel (r + 2)

private def rStart (Pc Sc q : ℕ) : ℕ :=
  let r0 := Sc / (2 * Pc - Sc) + 1
  let r1 := if r0 ≤ q + 2 then q + 2 else r0
  if r1 % 2 == 1 then r1 else r1 + 1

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

private lemma checkRloop_sound {Pc Sc q r g s h E : ℕ}
    (hq_gt : 71 ≤ q) (hqr : q + 2 ≤ r) (hr_odd : r % 2 = 1) (hq_odd : q % 2 = 1)
    (hadm : adm67 r = true) (hrq : r % q ≠ 0)
    (_hSc_lt : Sc < 2 * Pc) (hg : 1 ≤ g)
    (hSC_lt : Sc * powerSum r g < 2 * (Pc * r ^ g)) (hSC_mod3 : (Sc * powerSum r g) % 3 ≠ 0)
    (hab_r : 2 * (Pc * r ^ g) * (r + 1) < Sc * powerSum r g * (r + 2))
    (hab_r_tail : 2 * Pc * (r - 1) * (r + 1) < Sc * r * (r + 2))
    (hSC_big : 15 ≤ Sc * powerSum r g) (hE : E = 2 ∨ E = 14) (hE_le : E ≤ Sc * powerSum r g)
    (hh : 1 ≤ h) (hrs : r + 2 ≤ s) (hs_odd : s % 2 = 1)
    (hsize : Pc * r ^ g * s ^ h < limit21)
    (heq : Sc * powerSum r g * powerSum s h = 2 * (Pc * r ^ g * s ^ h) + E) :
    ∀ fuel r0, r0 ≤ r → (r - r0) % 2 = 0 → q + 2 ≤ r0 → checkRloop Pc Sc q fuel r0 = true → False := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hchk; simp [checkRloop] at hchk
  | succ fuel ih =>
    intro r0 hrle hmod hr0 hchk
    unfold checkRloop at hchk
    have hnot_lim : ¬ limit21 ≤ Pc * r0 * (r0 + 2) := by
      have h1 : r0 ≤ r ^ g := hrle.trans (le_pow_of_pos (by omega) hg)
      have h2 : r0 + 2 ≤ s ^ h := (by omega : r0 + 2 ≤ s).trans (le_pow_of_pos (by omega) hh)
      have h3 : Pc * r0 * (r0 + 2) ≤ Pc * r ^ g * s ^ h :=
        Nat.mul_le_mul (Nat.mul_le_mul_left Pc h1) h2
      omega
    have hnot_ab : ¬ Sc * r0 * (r0 + 2) ≤ 2 * Pc * (r0 - 1) * (r0 + 1) := by
      have h2 := ratio2_mono (by omega : 1 < r0) hrle hab_r_tail
      omega
    rw [if_neg hnot_lim, if_neg hnot_ab, Bool.and_eq_true] at hchk
    by_cases heqr : r0 = r
    · subst heqr
      have hbody := hchk.1
      have hcond : (adm67 r0 && (r0 % q != 0)) = true := by
        simp only [Bool.and_eq_true, bne_iff_ne]
        exact ⟨hadm, hrq⟩
      rw [if_pos hcond] at hbody
      exact checkG_sound hg hSC_lt hSC_mod3 hab_r hSC_big hE hE_le hh hrs hs_odd (by omega)
        hsize heq 25 1 hg le_rfl hbody
    · exact ih (r0 + 2) (by omega) (by omega) (by omega) hchk.2

private def checkCexp (Pf Sf q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, c =>
    let Pc := Pf * q ^ c
    if limit21 ≤ Pc * (q + 2) * (q + 4) then true
    else
      let Sc := Sf * powerSum q c
      (if Sc % 3 != 0 && 2 * Pc > Sc && Sc * (q + 2) * (q + 4) > 2 * Pc * (q + 1) * (q + 3) then
         checkRloop Pc Sc q 6000 (rStart Pc Sc q)
       else if 2 * Pc ≤ Sc then false
       else true) && checkCexp Pf Sf q fuel (c + 1)

private def checkFexp (Pd Sd q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, f =>
    let Pf := Pd * 67 ^ f
    if limit21 ≤ Pf * q * (q + 2) * (q + 4) then true
    else
      let Sf := Sd * powerSum 67 f
      (if Sf % 3 != 0 then checkCexp Pf Sf q 25 1 else true) && checkFexp Pd Sd q fuel (f + 1)

private def checkDexp (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d =>
    let Pd := 525 * 37 ^ d
    if limit21 ≤ Pd * 67 * q * (q + 2) * (q + 4) then true
    else
      let Sd := 992 * powerSum 37 d
      (if Sd % 3 != 0 then checkFexp Pd Sd q 25 1 else true) && checkDexp q fuel (d + 1)

private def checkB2 : Bool :=
  qlist26.all fun q => checkDexp q 25 1

private lemma checkB2_ok : checkB2 = true := by decide +kernel

private lemma checkDexp_sound {q r d f c g s h E : ℕ}
    (hq_gt : 71 ≤ q) (hqr : q + 2 ≤ r) (hr_odd : r % 2 = 1) (hq_odd : q % 2 = 1)
    (hadm : adm67 r = true) (hrq : r % q ≠ 0)
    (hd : 1 ≤ d) (hf : 1 ≤ f) (hc : 1 ≤ c) (hg : 1 ≤ g)
    (hSc_lt : 992 * powerSum 37 d * powerSum 67 f * powerSum q c <
      2 * (525 * 37 ^ d * 67 ^ f * q ^ c))
    (hSC_lt : 992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g <
      2 * (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g))
    (hSC_mod3 : (992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g) % 3 ≠ 0)
    (hab_r : 2 * (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) * (r + 1) <
      992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g * (r + 2))
    (hab_r_tail : 2 * (525 * 37 ^ d * 67 ^ f * q ^ c) * (r - 1) * (r + 1) <
      992 * powerSum 37 d * powerSum 67 f * powerSum q c * r * (r + 2))
    (hE : E = 2 ∨ E = 14)
    (hE_le : E ≤ 992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g)
    (hh : 1 ≤ h) (hrs : r + 2 ≤ s) (hs_odd : s % 2 = 1)
    (hsize : 525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h < limit21)
    (heq : 992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g * powerSum s h =
      2 * (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h) + E) :
    checkDexp q 25 1 = true → False := by
  intro hchk
  have hSd_mod3 : (992 * powerSum 37 d) % 3 ≠ 0 := by
    intro h3
    apply hSC_mod3
    rw [show 992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g =
      (992 * powerSum 37 d) * (powerSum 67 f * powerSum q c * powerSum r g) by ring]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3) _)
  have hSf_mod3 : (992 * powerSum 37 d * powerSum 67 f) % 3 ≠ 0 := by
    intro h3
    apply hSC_mod3
    rw [show 992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g =
      (992 * powerSum 37 d * powerSum 67 f) * (powerSum q c * powerSum r g) by ring]
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3) _)
  have hSc_mod3 : (992 * powerSum 37 d * powerSum 67 f * powerSum q c) % 3 ≠ 0 := by
    intro h3
    apply hSC_mod3
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3) _)
  have hstep_d : ∀ fuel d0, d0 ≤ d → 1 ≤ d0 → checkDexp q fuel d0 = true →
      checkFexp (525 * 37 ^ d) (992 * powerSum 37 d) q 25 1 = true := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; simp [checkDexp] at h
    | succ fuel ih =>
      intro d0 hle hd0 hchk'
      unfold checkDexp at hchk'
      have hnot_lim : ¬ limit21 ≤ 525 * 37 ^ d0 * 67 * q * (q + 2) * (q + 4) := by
        have h1 : 37 ^ d0 ≤ 37 ^ d := Nat.pow_le_pow_right (by decide) hle
        have h2 : 67 ≤ 67 ^ f := le_pow_of_pos (by decide) hf
        have h3 : q ≤ q ^ c := le_pow_of_pos (by omega) hc
        have h4 : q + 2 ≤ r ^ g := hqr.trans (le_pow_of_pos (by omega) hg)
        have h5 : q + 4 ≤ s ^ h := (by omega : q + 4 ≤ s).trans (le_pow_of_pos (by omega) hh)
        have h6 : 525 * 37 ^ d0 * 67 * q * (q + 2) * (q + 4) ≤
            525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 525 h1) h2) h3) h4) h5
        omega
      rw [if_neg hnot_lim, Bool.and_eq_true] at hchk'
      by_cases heqd : d0 = d
      · subst heqd
        have hbody := hchk'.1
        have h3t : ((992 * powerSum 37 d0) % 3 != 0) = true := bne_iff_ne.mpr hSd_mod3
        rwa [if_pos h3t] at hbody
      · exact ih (d0 + 1) (by omega) (by omega) hchk'.2
  have hF := hstep_d 25 1 hd le_rfl hchk
  have hstep_f : ∀ fuel f0, f0 ≤ f → 1 ≤ f0 →
      checkFexp (525 * 37 ^ d) (992 * powerSum 37 d) q fuel f0 = true →
      checkCexp (525 * 37 ^ d * 67 ^ f) (992 * powerSum 37 d * powerSum 67 f) q 25 1 = true := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; simp [checkFexp] at h
    | succ fuel ih =>
      intro f0 hle hf0 hchk'
      unfold checkFexp at hchk'
      have hnot_lim : ¬ limit21 ≤ 525 * 37 ^ d * 67 ^ f0 * q * (q + 2) * (q + 4) := by
        have h1 : 67 ^ f0 ≤ 67 ^ f := Nat.pow_le_pow_right (by decide) hle
        have h2 : q ≤ q ^ c := le_pow_of_pos (by omega) hc
        have h3 : q + 2 ≤ r ^ g := hqr.trans (le_pow_of_pos (by omega) hg)
        have h4 : q + 4 ≤ s ^ h := (by omega : q + 4 ≤ s).trans (le_pow_of_pos (by omega) hh)
        have h5 : 525 * 37 ^ d * 67 ^ f0 * q * (q + 2) * (q + 4) ≤
            525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left _ h1) h2) h3) h4
        omega
      rw [if_neg hnot_lim, Bool.and_eq_true] at hchk'
      by_cases heqf : f0 = f
      · subst heqf
        have hbody := hchk'.1
        have h3t : ((992 * powerSum 37 d * powerSum 67 f0) % 3 != 0) = true := bne_iff_ne.mpr hSf_mod3
        rwa [if_pos h3t] at hbody
      · exact ih (f0 + 1) (by omega) (by omega) hchk'.2
  have hC := hstep_f 25 1 hf le_rfl hF
  have hstep_c : ∀ fuel c0, c0 ≤ c → 1 ≤ c0 →
      checkCexp (525 * 37 ^ d * 67 ^ f) (992 * powerSum 37 d * powerSum 67 f) q fuel c0 = true →
      checkRloop (525 * 37 ^ d * 67 ^ f * q ^ c)
        (992 * powerSum 37 d * powerSum 67 f * powerSum q c) q 6000
        (rStart (525 * 37 ^ d * 67 ^ f * q ^ c) (992 * powerSum 37 d * powerSum 67 f * powerSum q c) q) = true := by
    intro fuel
    induction fuel with
    | zero => intro _ _ _ h; simp [checkCexp] at h
    | succ fuel ih =>
      intro c0 hle hc0 hchk'
      unfold checkCexp at hchk'
      have hnot_lim : ¬ limit21 ≤ 525 * 37 ^ d * 67 ^ f * q ^ c0 * (q + 2) * (q + 4) := by
        have h1 : q ^ c0 ≤ q ^ c := Nat.pow_le_pow_right (by omega) hle
        have h2 : q + 2 ≤ r ^ g := hqr.trans (le_pow_of_pos (by omega) hg)
        have h3 : q + 4 ≤ s ^ h := (by omega : q + 4 ≤ s).trans (le_pow_of_pos (by omega) hh)
        have h4 : 525 * 37 ^ d * 67 ^ f * q ^ c0 * (q + 2) * (q + 4) ≤
            525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h :=
          Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h1) h2) h3
        exact Nat.not_le.mpr (h4.trans_lt hsize)
      rw [if_neg hnot_lim, Bool.and_eq_true] at hchk'
      by_cases heqc : c0 = c
      · subst heqc
        have hbody := hchk'.1
        have hab_q_tail : 2 * (525 * 37 ^ d * 67 ^ f * q ^ c0) * (q + 1) * (q + 3) <
            (992 * powerSum 37 d * powerSum 67 f * powerSum q c0) * (q + 2) * (q + 4) := by
          have h1 : (2 * (525 * 37 ^ d * 67 ^ f * q ^ c0)) * (r - 1) * (r + 1) <
              (992 * powerSum 37 d * powerSum 67 f * powerSum q c0) * r * (r + 2) := by
            simpa [mul_assoc] using hab_r_tail
          have h2 := ratio2_mono (by omega : 1 < q + 2) hqr h1
          simpa [mul_assoc] using h2
        have hcond : (((992 * powerSum 37 d * powerSum 67 f * powerSum q c0) % 3 != 0) &&
            decide (2 * (525 * 37 ^ d * 67 ^ f * q ^ c0) >
              992 * powerSum 37 d * powerSum 67 f * powerSum q c0) &&
            decide ((992 * powerSum 37 d * powerSum 67 f * powerSum q c0) * (q + 2) * (q + 4) >
              2 * (525 * 37 ^ d * 67 ^ f * q ^ c0) * (q + 1) * (q + 3))) = true := by
          simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq]
          exact ⟨⟨hSc_mod3, hSc_lt⟩, hab_q_tail⟩
        simpa [hcond] using hbody
      · exact ih (c0 + 1) (by omega) (by omega) hchk'.2
  set Pc := 525 * 37 ^ d * 67 ^ f * q ^ c
  set Sc := 992 * powerSum 37 d * powerSum 67 f * powerSum q c
  have hR := hstep_c 25 1 hc le_rfl hC
  have hSc_r : Sc * (r + 1) < 2 * Pc * r := by
    have hm := powerSum_ratio_mono (by omega : 0 < r) hg
    have hps1 : powerSum r 1 = r + 1 := by simp [powerSum, Nat.add_comm]
    rw [hps1, pow_one] at hm
    have h1 : Sc * (r + 1) * r ^ g ≤ Sc * (powerSum r g * r) := by
      calc Sc * (r + 1) * r ^ g = Sc * ((r + 1) * r ^ g) := by ring
        _ ≤ Sc * (powerSum r g * r) := Nat.mul_le_mul_left Sc hm
    have h2 : Sc * (powerSum r g * r) < (2 * (Pc * r ^ g)) * r := by
      calc Sc * (powerSum r g * r) = (Sc * powerSum r g) * r := by ring
        _ < (2 * (Pc * r ^ g)) * r := Nat.mul_lt_mul_of_pos_right hSC_lt (by omega)
    have hlt := h1.trans_lt h2
    have hL : Sc * (r + 1) * r ^ g = (Sc * (r + 1)) * r ^ g := by ring
    have hR' : 2 * (Pc * r ^ g) * r = (2 * Pc * r) * r ^ g := by ring
    rw [hL, hR'] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hdiv_r : Sc / (2 * Pc - Sc) < r := by
    apply Nat.div_lt_of_lt_mul
    have h1 : (2 * Pc - Sc) * r + Sc * r = 2 * Pc * r := by
      rw [← add_mul, Nat.sub_add_cancel hSc_lt.le]
    zify [hSc_lt.le] at h1 hSc_r ⊢
    nlinarith
  have hdiv_le : Sc / (2 * Pc - Sc) + 1 ≤ r := hdiv_r
  have hrStart_bounds :
      q + 2 ≤ rStart Pc Sc q ∧ rStart Pc Sc q ≤ r ∧ (r - rStart Pc Sc q) % 2 = 0 := by
    set r0 := Sc / (2 * Pc - Sc) + 1
    set r1 := if r0 ≤ q + 2 then q + 2 else r0
    have hr1_ge : q + 2 ≤ r1 := by dsimp [r1]; split_ifs <;> omega
    have hr1_le : r1 ≤ r := by dsimp [r1]; split_ifs <;> omega
    change q + 2 ≤ (if r1 % 2 == 1 then r1 else r1 + 1) ∧
      (if r1 % 2 == 1 then r1 else r1 + 1) ≤ r ∧
      (r - (if r1 % 2 == 1 then r1 else r1 + 1)) % 2 = 0
    rcases Nat.mod_two_eq_zero_or_one r1 with hm | hm
    · have hfalse : (r1 % 2 == 1) = false := by simp [hm]
      rw [if_neg (by simp [hfalse])]
      refine ⟨by omega, ?_, by omega⟩
      have hne : r1 ≠ r := fun heq => by rw [heq, hr_odd] at hm; exact absurd hm (by decide)
      omega
    · have htrue : (r1 % 2 == 1) = true := by simp [hm]
      rw [if_pos htrue]
      exact ⟨hr1_ge, hr1_le, by omega⟩
  have hSC_big : 15 ≤ Sc * powerSum r g := by
    have hps37 : 1 ≤ powerSum 37 d := powerSum_pos 37 d
    have hps67 : 1 ≤ powerSum 67 f := powerSum_pos 67 f
    have hpsq : 1 ≤ powerSum q c := powerSum_pos q c
    have hpsr : 1 ≤ powerSum r g := powerSum_pos r g
    have h1 : 992 ≤ Sc := by
      dsimp only [Sc]
      exact Nat.le_mul_of_pos_right _ hpsq |>.trans'
        (Nat.le_mul_of_pos_right _ hps67 |>.trans' (Nat.le_mul_of_pos_right 992 hps37))
    exact (by omega : 15 ≤ 992).trans (h1.trans (Nat.le_mul_of_pos_right Sc hpsr))
  exact checkRloop_sound hq_gt hqr hr_odd hq_odd hadm hrq hSc_lt hg hSC_lt hSC_mod3 hab_r
    hab_r_tail hSC_big hE hE_le hh hrs hs_odd hsize heq 6000 (rStart Pc Sc q)
    hrStart_bounds.2.1 hrStart_bounds.2.2 hrStart_bounds.1 hR

private lemma ab_bnd_contra {b d f q c b0 d0 f0 qmax : ℕ}
    (hq0 : 0 < q) (hc : 1 ≤ c) (hb0 : b0 ≤ b) (hd0 : d0 ≤ d) (hf0 : f0 ≤ f) (hqm : q ≤ qmax)
    (hnum : 2 * (3 * 5 ^ b0 * 7 * 37 ^ d0 * 67 ^ f0 * qmax) ≤
      32 * powerSum 5 b0 * powerSum 37 d0 * powerSum 67 f0 * (qmax + 1))
    (hdef : 32 * powerSum 5 b * powerSum 37 d * powerSum 67 f * powerSum q c <
      2 * (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c)) : False := by
  have hm5 := powerSum_ratio_mono (by decide : 0 < 5) hb0
  have hm37 := powerSum_ratio_mono (by decide : 0 < 37) hd0
  have hm67 := powerSum_ratio_mono (by decide : 0 < 67) hf0
  have hmq := powerSum_ratio_mono hq0 hc
  have hpsq1 : powerSum q 1 = q + 1 := by simp [powerSum, Nat.add_comm]
  rw [hpsq1, pow_one] at hmq
  have hqm' : (qmax + 1) * q ≤ (q + 1) * qmax := by
    calc (qmax + 1) * q = qmax * q + q := by ring
      _ = q * qmax + q := by rw [Nat.mul_comm qmax q]
      _ ≤ q * qmax + qmax := Nat.add_le_add_left hqm _
      _ = (q + 1) * qmax := by ring
  have hlhs : 2 * (3 * 5 ^ b0 * 7 * 37 ^ d0 * 67 ^ f0 * qmax) * (5 ^ b * 37 ^ d * 67 ^ f * q ^ c * q) ≤
      (32 * powerSum 5 b0 * powerSum 37 d0 * powerSum 67 f0 * (qmax + 1)) *
        (5 ^ b * 37 ^ d * 67 ^ f * q ^ c * q) :=
    Nat.mul_le_mul_right _ hnum
  have hm_comb : (qmax + 1) * (q ^ c * q) ≤ powerSum q c * (qmax * q) := by
    calc (qmax + 1) * (q ^ c * q) = ((qmax + 1) * q) * q ^ c := by ring
      _ ≤ ((q + 1) * qmax) * q ^ c := Nat.mul_le_mul_right _ hqm'
      _ = ((q + 1) * q ^ c) * qmax := by ring
      _ ≤ (powerSum q c * q) * qmax := Nat.mul_le_mul_right _ hmq
      _ = powerSum q c * (qmax * q) := by ring
  have hLHS_eq : 2 * (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c) * (5 ^ b0 * 37 ^ d0 * 67 ^ f0 * qmax * q) =
      2 * (3 * 5 ^ b0 * 7 * 37 ^ d0 * 67 ^ f0 * qmax) * (5 ^ b * 37 ^ d * 67 ^ f * q ^ c * q) := by ring
  have hRHS_eq : (32 * powerSum 5 b * powerSum 37 d * powerSum 67 f * powerSum q c) *
        (5 ^ b0 * 37 ^ d0 * 67 ^ f0 * qmax * q) =
      32 * (powerSum 5 b * 5 ^ b0) * (powerSum 37 d * 37 ^ d0) *
        (powerSum 67 f * 67 ^ f0) * (powerSum q c * (qmax * q)) := by ring
  have hmid : (32 * powerSum 5 b0 * powerSum 37 d0 * powerSum 67 f0 * (qmax + 1)) *
        (5 ^ b * 37 ^ d * 67 ^ f * q ^ c * q) ≤
      32 * (powerSum 5 b * 5 ^ b0) * (powerSum 37 d * 37 ^ d0) *
        (powerSum 67 f * 67 ^ f0) * (powerSum q c * (qmax * q)) := by
    have h1 : (32 * powerSum 5 b0 * powerSum 37 d0 * powerSum 67 f0 * (qmax + 1)) *
          (5 ^ b * 37 ^ d * 67 ^ f * q ^ c * q) =
        32 * (powerSum 5 b0 * 5 ^ b) * (powerSum 37 d0 * 37 ^ d) *
          (powerSum 67 f0 * 67 ^ f) * ((qmax + 1) * (q ^ c * q)) := by ring
    rw [h1]
    gcongr
  have hmul_ab := hLHS_eq ▸ hRHS_eq ▸ (hlhs.trans hmid)
  have hqmax_pos : 0 < qmax := lt_of_lt_of_le hq0 hqm
  have hpos_mul : 0 < 5 ^ b0 * 37 ^ d0 * 67 ^ f0 * qmax * q := by positivity
  have h2A := Nat.le_of_mul_le_mul_right hmul_ab hpos_mul
  omega

private lemma case_b2 {d f q c r g s h : ℕ}
    (hd : 1 ≤ d) (hf : 1 ≤ f) (hc : 1 ≤ c) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hq_ge_71 : 71 ≤ q) (hqr2 : q + 2 ≤ r) (hrs2 : r + 2 ≤ s)
    (hqp : q.Prime) (hrp : r.Prime) (hsp : s.Prime)
    (hq_odd1 : q % 2 = 1) (hr_odd1 : r % 2 = 1) (hs_odd1 : s % 2 = 1)
    (hbound : 525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h < 10 ^ 21)
    (hweird : (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h).Weird)
    (hdef : ∀ d_1 ∈ (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h).properDivisors, d_1.Deficient)
    (hSU : sigma 1 (525 * 37 ^ d * 67 ^ f) = 992 * powerSum 37 d * powerSum 67 f)
    (hSA : sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c) =
      sigma 1 (525 * 37 ^ d * 67 ^ f) * powerSum q c)
    (hSC : sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) =
      sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c) * powerSum r g)
    (hSn : sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h) =
      sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) * powerSum s h)
    (hA_def : sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c) < 2 * (525 * 37 ^ d * 67 ^ f * q ^ c))
    (hC_def : sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) <
      2 * (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g))
    (hcopU_q : q.Coprime (525 * 37 ^ d * 67 ^ f))
    (hcopA_r : r.Coprime (525 * 37 ^ d * 67 ^ f * q ^ c))
    (hnsC : ¬ s ∣ 525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g)
    (hSC4 : 4 ∣ sigma 1 (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g))
    (hC_odd : (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) % 2 = 1)
    (hU_hc : HalfCover 18 (525 * 37 ^ d * 67 ^ f))
    (hC_sm : SmallCovered (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) 18 holes18)
    (h1301475_dvd_C : 1301475 ∣ 525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) : False := by
  let U : ℕ := 525 * 37 ^ d * 67 ^ f
  let A : ℕ := U * q ^ c
  let C : ℕ := A * r ^ g
  let n : ℕ := C * s ^ h
  have hU_pos : 0 < U := by dsimp only [U]; positivity
  have hA_pos : 0 < A := Nat.mul_pos hU_pos (pow_pos hqp.pos _)
  have hC_pos : 0 < C := Nat.mul_pos hA_pos (pow_pos hrp.pos _)
  have hU_ge : 1301475 ≤ U := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le hf
    have h1 : 525 * 37 ^ 1 * 67 ^ 1 ≤ 525 * 37 ^ (1 + d') * 67 ^ (1 + f') :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 525 (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 1 d')))
        (Nat.pow_le_pow_right (by decide) (Nat.le_add_right 1 f'))
    have h2 : 1301475 = 525 * 37 ^ 1 * 67 ^ 1 := by decide
    exact h2 ▸ h1
  have hr_ge_73 : 73 ≤ r := Nat.le_trans (Nat.add_le_add_right hq_ge_71 2) hqr2
  have hs_ge_75 : 75 ≤ s := Nat.le_trans (Nat.add_le_add_right hr_ge_73 2) hrs2
  have h_ab_qrs : 155925 * (q - 1) * (r - 1) * (s - 1) < 153698 * q * r * s := by
    have hsn_ab := abundant_sigma hweird.1
    have hm37 := pred_mul_powerSum_lt (by decide : 0 < 37) d
    have hm67 := pred_mul_powerSum_lt (by decide : 0 < 67) f
    have hmq := pred_mul_powerSum_lt hqp.pos c
    have hmr := pred_mul_powerSum_lt hrp.pos g
    have hms := pred_mul_powerSum_lt hsp.pos h
    have hq1_pos : 0 < q - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 71) hq_ge_71)
    have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 73) hr_ge_73)
    have hs1_pos : 0 < s - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 75) hs_ge_75)
    have hpos_m : 0 < 36 * 66 * (q - 1) * (r - 1) * (s - 1) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 36 * 66) hq1_pos) hr1_pos) hs1_pos
    have hmul_ab : (36 * 66 * (q - 1) * (r - 1) * (s - 1)) * (2 * n) <
        (36 * 66 * (q - 1) * (r - 1) * (s - 1)) * sigma 1 n :=
      (Nat.mul_lt_mul_left hpos_m).mpr hsn_ab
    have hsig_eq : sigma 1 n =
        992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g * powerSum s h := by
      dsimp only [n, C, A, U]
      rw [hSn, hSC, hSA, hSU]
    rw [hsig_eq] at hmul_ab
    have hupper : (36 * 66 * (q - 1) * (r - 1) * (s - 1)) *
        (992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g * powerSum s h) <
        992 * (37 * 37 ^ d) * (67 * 67 ^ f) * (q * q ^ c) * (r * r ^ g) * (s * s ^ h) := by
      calc (36 * 66 * (q - 1) * (r - 1) * (s - 1)) *
            (992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g * powerSum s h)
          = 992 * (36 * powerSum 37 d) * (66 * powerSum 67 f) *
              ((q - 1) * powerSum q c) * ((r - 1) * powerSum r g) * ((s - 1) * powerSum s h) := by ring
        _ < 992 * (37 * 37 ^ d) * (67 * 67 ^ f) * (q * q ^ c) * (r * r ^ g) * (s * s ^ h) := by gcongr
    have hlt2 := hmul_ab.trans hupper
    have hL : (36 * 66 * (q - 1) * (r - 1) * (s - 1)) * (2 * n) =
        (16 * (155925 * (q - 1) * (r - 1) * (s - 1))) * (37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h) := by
      dsimp only [n, C, A, U]; ring
    have hR : 992 * (37 * 37 ^ d) * (67 * 67 ^ f) * (q * q ^ c) * (r * r ^ g) * (s * s ^ h) =
        (16 * (153698 * q * r * s)) * (37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h) := by ring
    rw [hL, hR] at hlt2
    have hdiv := Nat.lt_of_mul_lt_mul_right hlt2
    exact Nat.lt_of_mul_lt_mul_left hdiv
  have hq_le_209 : q ≤ 209 := by
    by_contra hq_gt
    clear hbound hweird hdef hSU hSA hSC hSn hA_def hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm h1301475_dvd_C hU_pos hA_pos hC_pos hU_ge U A C n
    have hq211 : 211 ≤ q := by omega
    have h_base : 153698 * 211 * 213 * 215 ≤ 155925 * 210 * 212 * 214 := by decide
    have hq' : 210 * q ≤ 211 * (q - 1) := by omega
    have hr' : 212 * r ≤ 213 * (r - 1) := by omega
    have hs' : 214 * s ≤ 215 * (s - 1) := by omega
    have hmul : (210 * 212 * 214) * (153698 * q * r * s) ≤
        (210 * 212 * 214) * (155925 * (q - 1) * (r - 1) * (s - 1)) := by
      calc (210 * 212 * 214) * (153698 * q * r * s)
          = 153698 * (210 * q) * (212 * r) * (214 * s) := by ring
        _ ≤ 153698 * (211 * (q - 1)) * (213 * (r - 1)) * (215 * (s - 1)) := by gcongr
        _ = (153698 * 211 * 213 * 215) * ((q - 1) * (r - 1) * (s - 1)) := by ring
        _ ≤ (155925 * 210 * 212 * 214) * ((q - 1) * (r - 1) * (s - 1)) := Nat.mul_le_mul_right _ h_base
        _ = (210 * 212 * 214) * (155925 * (q - 1) * (r - 1) * (s - 1)) := by ring
    have h1 := Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 210 * 212 * 214)
    omega
  have hq_le : q ≤ 197 := by
    by_contra hq_gt
    clear hbound hweird hdef hSU hSA hSC hSn hA_def hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm h1301475_dvd_C hU_pos hA_pos hC_pos hU_ge U A C n
    have hq_eq : q = 199 := by
      by_contra hne
      have hmem : q ∈ List.range' 198 12 := List.mem_range'.mpr ⟨q - 198, by omega, by omega⟩
      have hall : (List.range' 198 12).all (fun x => !decide (x.Prime ∧ x ≠ 199)) = true := by
        decide +kernel
      have h1 := List.all_eq_true.mp hall q hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not] at h1
      exact hne (h1 hqp)
    have hr_211 : 211 ≤ r := by
      by_contra hr_lt
      have hmem : r ∈ List.range' 200 11 := List.mem_range'.mpr ⟨r - 200, by omega, by omega⟩
      have hall : (List.range' 200 11).all (fun x => !decide x.Prime) = true := by decide +kernel
      have h1 := List.all_eq_true.mp hall r hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      exact h1 hrp
    have hs_223 : 223 ≤ s := by
      by_contra hs_lt
      have hmem : s ∈ List.range' 212 11 := List.mem_range'.mpr ⟨s - 212, by omega, by omega⟩
      have hall : (List.range' 212 11).all (fun x => !decide x.Prime) = true := by decide +kernel
      have h1 := List.all_eq_true.mp hall s hmem
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      exact h1 hsp
    have h_base : 153698 * 199 * 211 * 223 ≤ 155925 * 198 * 210 * 222 := by decide
    have hq' : 198 * q ≤ 199 * (q - 1) := by omega
    have hr' : 210 * r ≤ 211 * (r - 1) := by omega
    have hs' : 222 * s ≤ 223 * (s - 1) := by omega
    have hmul : (198 * 210 * 222) * (153698 * q * r * s) ≤
        (198 * 210 * 222) * (155925 * (q - 1) * (r - 1) * (s - 1)) := by
      calc (198 * 210 * 222) * (153698 * q * r * s)
          = 153698 * (198 * q) * (210 * r) * (222 * s) := by ring
        _ ≤ 153698 * (199 * (q - 1)) * (211 * (r - 1)) * (223 * (s - 1)) := by gcongr
        _ = (153698 * 199 * 211 * 223) * ((q - 1) * (r - 1) * (s - 1)) := by ring
        _ ≤ (155925 * 198 * 210 * 222) * ((q - 1) * (r - 1) * (s - 1)) := Nat.mul_le_mul_right _ h_base
        _ = (198 * 210 * 222) * (155925 * (q - 1) * (r - 1) * (s - 1)) := by ring
    have h1 := Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 198 * 210 * 222)
    omega
  have hr_le : r ≤ 9957 := by
    by_contra hr_gt
    clear hbound hweird hdef hSU hSA hSC hSn hA_def hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm h1301475_dvd_C hU_pos hA_pos hC_pos hU_ge U A C n
    have hr9958 : 9958 ≤ r := by omega
    have h_base : 153698 * 71 * 9958 * 9960 ≤ 155925 * 70 * 9957 * 9959 := by decide
    have hq' : 70 * q ≤ 71 * (q - 1) := by omega
    have hr' : 9957 * r ≤ 9958 * (r - 1) := by omega
    have hs' : 9959 * s ≤ 9960 * (s - 1) := by omega
    have hmul : (70 * 9957 * 9959) * (153698 * q * r * s) ≤
        (70 * 9957 * 9959) * (155925 * (q - 1) * (r - 1) * (s - 1)) := by
      calc (70 * 9957 * 9959) * (153698 * q * r * s)
          = 153698 * (70 * q) * (9957 * r) * (9959 * s) := by ring
        _ ≤ 153698 * (71 * (q - 1)) * (9958 * (r - 1)) * (9960 * (s - 1)) := by gcongr
        _ = (153698 * 71 * 9958 * 9960) * ((q - 1) * (r - 1) * (s - 1)) := by ring
        _ ≤ (155925 * 70 * 9957 * 9959) * ((q - 1) * (r - 1) * (s - 1)) := Nat.mul_le_mul_right _ h_base
        _ = (70 * 9957 * 9959) * (155925 * (q - 1) * (r - 1) * (s - 1)) := by ring
    have h1 := Nat.le_of_mul_le_mul_left hmul (by decide : 0 < 70 * 9957 * 9959)
    omega
  have hnpU : ¬ q ∣ U := fun hq_dvd =>
    hqp.ne_one (Nat.eq_one_of_dvd_one (hcopU_q.symm ▸ Nat.dvd_gcd hq_dvd dvd_rfl))
  have hstep_q : (2 * 18 + 2) * q + 2 * 18 ≤ U :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 38 hq_le) 36)
      (le_trans (by decide : 38 * 197 + 36 ≤ 1301475) hU_ge)
  have hA_hc : HalfCover 18 A := hU_hc.mul_new_pow hU_pos hqp.pos hnpU hstep_q c
  have hA_ge : 1301475 * 71 ≤ A :=
    Nat.mul_le_mul hU_ge (hq_ge_71.trans (le_pow_of_pos hqp.pos hc))
  have hnpA : ¬ r ∣ A := fun hr_dvd =>
    hrp.ne_one (Nat.eq_one_of_dvd_one (hcopA_r.symm ▸ Nat.dvd_gcd hr_dvd dvd_rfl))
  have hstep_r : (2 * 18 + 2) * r + 2 * 18 ≤ A :=
    Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 38 hr_le) 36)
      (le_trans (by decide : 38 * 9957 + 36 ≤ 1301475 * 71) hA_ge)
  have hC_hc : HalfCover 18 C := hA_hc.mul_new_pow hA_pos hrp.pos hnpA hstep_r g
  have hC_big : 1000000000 ≤ C := by
    have h1 : 1301475 * 71 * 73 ≤ C :=
      Nat.mul_le_mul hA_ge (hr_ge_73.trans (le_pow_of_pos hrp.pos hg))
    exact le_trans (by decide : 1000000000 ≤ 1301475 * 71 * 73) h1
  have hs_ge_73 : 73 ≤ s := le_trans (by decide : 73 ≤ 75) hs_ge_75
  have hex := excess_in_holes_of_halfCover hC_big hs_ge_73 hh hsp hnsC hC_odd
    hSC4 hC_def hC_hc hC_sm h1301475_dvd_C hbound hweird hdef
  have hSC_mod3 : sigma 1 C % 3 ≠ 0 := by
    intro h3SC
    have h3sig : 3 ∣ sigma 1 n := by
      rw [hSn]
      exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h3SC) _
    have h3n : 3 ∣ n := by
      refine ⟨175 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h, ?_⟩
      dsimp only [n, C, A, U]; ring
    rcases h3sig with ⟨ks, hks⟩
    rcases h3n with ⟨kn, hkn⟩
    dsimp only [n, C, A, U] at hks hkn
    have hadd := (Nat.add_sub_of_le (Nat.le_of_lt (abundant_sigma hweird.1))).symm
    rcases hex with h2 | h14
    · rw [h2] at hadd
      have hmod := congrArg (· % 3) hadd
      rw [hks, hkn] at hmod
      simp [Nat.mul_mod, Nat.add_mod] at hmod
    · rw [h14] at hadd
      have hmod := congrArg (· % 3) hadd
      rw [hks, hkn] at hmod
      simp [Nat.mul_mod, Nat.add_mod] at hmod
  have hs1_pos : 0 < s - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 75) hs_ge_75)
  have hr1_pos : 0 < r - 1 := Nat.sub_pos_of_lt (lt_of_lt_of_le (by decide : 1 < 73) hr_ge_73)
  have hab_r_C : 2 * C * (r + 1) < sigma 1 C * (r + 2) := by
    have hsn_ab := abundant_sigma hweird.1
    have hms := pred_mul_powerSum_lt hsp.pos h
    have hmul1 : (s - 1) * (2 * n) < (s - 1) * (sigma 1 C * powerSum s h) := by
      rw [← hSn]
      exact (Nat.mul_lt_mul_left hs1_pos).mpr hsn_ab
    have hSA_pos : 0 < sigma 1 C := by
      have := abundant_sigma hweird.1
      rw [hSn] at this
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul] at this; exact Nat.not_lt_zero _ this
    have hmul2 : (s - 1) * (sigma 1 C * powerSum s h) < sigma 1 C * (s * s ^ h) := by
      calc (s - 1) * (sigma 1 C * powerSum s h) = sigma 1 C * ((s - 1) * powerSum s h) := by ring
        _ < sigma 1 C * (s * s ^ h) := (Nat.mul_lt_mul_left hSA_pos).mpr hms
    have hlt3 := hmul1.trans hmul2
    have hL1 : (s - 1) * (2 * n) = (2 * C * (s - 1)) * s ^ h := by dsimp only [n]; ring
    have hR1 : sigma 1 C * (s * s ^ h) = (sigma 1 C * s) * s ^ h := by ring
    rw [hL1, hR1] at hlt3
    have hlt4 : 2 * C * (s - 1) < sigma 1 C * s := Nat.lt_of_mul_lt_mul_right hlt3
    have hs_sub : s - 1 + 1 = s := Nat.sub_add_cancel hsp.pos
    have hlt5 : 2 * C * (s - 1) < sigma 1 C * ((s - 1) + 1) := by
      simpa only [hs_sub] using hlt4
    have hr1_le_s1 : r + 1 ≤ s - 1 := Nat.le_sub_of_add_le (Nat.add_assoc r 1 1 ▸ hrs2)
    exact ratio_mono (Nat.succ_pos r) hr1_le_s1 hlt5
  have hab_r_tail : 2 * A * (r - 1) * (r + 1) < sigma 1 A * r * (r + 2) := by
    have hmr := pred_mul_powerSum_lt hrp.pos g
    have h1 : (r - 1) * (2 * C * (r + 1)) < (r - 1) * (sigma 1 C * (r + 2)) :=
      (Nat.mul_lt_mul_left hr1_pos).mpr hab_r_C
    have hSA_pos : 0 < sigma 1 A := by
      have := abundant_sigma hweird.1
      rw [hSn, hSC] at this
      exact Nat.pos_of_ne_zero fun hz => by rw [hz, zero_mul, zero_mul] at this; exact Nat.not_lt_zero _ this
    have h2 : (r - 1) * (sigma 1 C * (r + 2)) < sigma 1 A * (r * r ^ g) * (r + 2) := by
      rw [hSC]
      calc (r - 1) * (sigma 1 A * powerSum r g * (r + 2))
          = sigma 1 A * ((r - 1) * powerSum r g) * (r + 2) := by ring
        _ < sigma 1 A * (r * r ^ g) * (r + 2) := by gcongr
    have hlt := h1.trans h2
    have hL : (r - 1) * (2 * C * (r + 1)) = (2 * A * (r - 1) * (r + 1)) * r ^ g := by
      dsimp only [C]; ring
    have hR : sigma 1 A * (r * r ^ g) * (r + 2) = (sigma 1 A * r * (r + 2)) * r ^ g := by ring
    rw [hL, hR] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hE_le : sigma 1 n - 2 * n ≤ sigma 1 C := by
    have hSC_ge992 : 992 ≤ sigma 1 C := by
      rw [hSC, hSA, hSU]
      exact Nat.le_mul_of_pos_right _ (powerSum_pos r g) |>.trans'
        (Nat.le_mul_of_pos_right _ (powerSum_pos q c) |>.trans'
          (Nat.le_mul_of_pos_right _ (powerSum_pos 67 f) |>.trans'
            (Nat.le_mul_of_pos_right 992 (powerSum_pos 37 d))))
    rcases hex with h2 | h14
    · rw [h2]; exact le_trans (by decide : 2 ≤ 992) hSC_ge992
    · rw [h14]; exact le_trans (by decide : 14 ≤ 992) hSC_ge992
  have hadm : adm67 r = true := adm67_prime hrp (lt_of_lt_of_le (by decide : 67 < 73) hr_ge_73)
  have hrq_mod : r % q ≠ 0 := by
    intro hz
    rcases (Nat.dvd_prime hrp).mp (Nat.dvd_of_mod_eq_zero hz) with hq1 | hqr'
    · subst hq1; exact absurd hq_ge_71 (by decide)
    · subst hqr'; exact Nat.not_le_of_lt (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hqr2
  have hq_mem : q ∈ qlist26 := prime_q_in_qlist26 hq_ge_71 hq_le hqp
  have hD_ok : checkDexp q 25 1 = true := List.all_eq_true.mp checkB2_ok q hq_mem
  have hSc_eq : sigma 1 A = 992 * powerSum 37 d * powerSum 67 f * powerSum q c := by
    rw [hSA, hSU]
  have hSC_eq : sigma 1 C =
      992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g := by
    rw [hSC, hSc_eq]
  have heq' : 992 * powerSum 37 d * powerSum 67 f * powerSum q c * powerSum r g * powerSum s h =
      2 * (525 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h) + (sigma 1 n - 2 * n) := by
    rw [← hSC_eq, ← hSn]
    exact (Nat.add_sub_of_le (Nat.le_of_lt (abundant_sigma hweird.1))).symm
  exact checkDexp_sound hq_ge_71 hqr2 hr_odd1 hq_odd1 hadm hrq_mod hd hf hc hg
    (hSc_eq ▸ hA_def) (hSC_eq ▸ hC_def) (hSC_eq ▸ hSC_mod3) (hSC_eq ▸ hab_r_C)
    (hSc_eq ▸ hab_r_tail) hex (hSC_eq ▸ hE_le) hh hrs2 hs_odd1 hbound heq' hD_ok

private lemma case_b3 {b d f q c r g s h : ℕ}
    (hb : 3 ≤ b) (hd : 1 ≤ d) (hf : 1 ≤ f) (hc : 1 ≤ c) (hg : 1 ≤ g) (hh : 1 ≤ h)
    (hq_lt : q ≤ 126) (hqr2 : q + 2 ≤ r) (hrs2 : r + 2 ≤ s)
    (hqp : q.Prime) (hrp : r.Prime) (hsp : s.Prime)
    (hbound : 3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h < 10 ^ 21)
    (hweird : (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h).Weird)
    (hdef : ∀ d_1 ∈ (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h).properDivisors,
      d_1.Deficient)
    (hSU : sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f) =
      32 * powerSum 5 b * powerSum 37 d * powerSum 67 f)
    (hSA : sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c) =
      sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f) * powerSum q c)
    (hSC : sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) =
      sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c) * powerSum r g)
    (hSn : sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g * s ^ h) =
      sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) * powerSum s h)
    (hA_def : sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c) <
      2 * (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c))
    (hC_def : sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) <
      2 * (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g))
    (hcopU_q : q.Coprime (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f))
    (hcopA_r : r.Coprime (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c))
    (hnsC : ¬ s ∣ 3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g)
    (hSC4 : 4 ∣ sigma 1 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g))
    (hC_odd : (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) % 2 = 1)
    (hU_hc : HalfCover 18 (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f))
    (hC_sm : SmallCovered (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) 18 holes18)
    (h1301475_dvd_C : 1301475 ∣ 3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c * r ^ g) : False := by
  have hA_def' : 32 * powerSum 5 b * powerSum 37 d * powerSum 67 f * powerSum q c <
      2 * (3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f * q ^ c) := by
    rw [← hSU, ← hSA]; exact hA_def
  have hq113 : q ≤ 113 := by
    by_contra hgt
    clear hbound hweird hdef hSU hSA hSC hSn hA_def hC_def hA_def' hU_hc hC_sm hcopU_q hcopA_r hnsC hSC4 hC_odd h1301475_dvd_C
    have hmem : q ∈ List.range' 114 13 := List.mem_range'.mpr ⟨q - 114, by omega, by omega⟩
    have hall : (List.range' 114 13).all (fun x => !decide x.Prime) = true := by decide +kernel
    have h1 := List.all_eq_true.mp hall q hmem
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact h1 hqp
  by_cases hb4 : 4 ≤ b
  · exact ab_bnd_contra hqp.pos hc hb4 hd hf hq113 (by decide) hA_def'
  · have hb_eq : b = 3 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hb4)) hb
    subst hb_eq
    by_cases hq109 : q ≤ 109
    · exact ab_bnd_contra hqp.pos hc le_rfl hd hf hq109 (by decide) hA_def'
    · by_cases hd2 : 2 ≤ d
      · exact ab_bnd_contra hqp.pos hc le_rfl hd2 hf hq113 (by decide) hA_def'
      · by_cases hf2 : 2 ≤ f
        · exact ab_bnd_contra hqp.pos hc le_rfl hd hf2 hq113 (by decide) hA_def'
        · have hd_eq : d = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hd2)) hd
          have hf_eq : f = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hf2)) hf
          have hq_eq : q = 113 := by
            by_contra hne
            clear hbound hweird hdef hSU hSA hSC hSn hA_def hC_def hA_def' hU_hc hC_sm hcopU_q hcopA_r hnsC hSC4 hC_odd h1301475_dvd_C
            have hmem : q ∈ List.range' 110 17 := List.mem_range'.mpr ⟨q - 110, by omega, by omega⟩
            have hall : (List.range' 110 17).all (fun x => !decide (x.Prime ∧ x ≠ 113)) = true := by
              decide +kernel
            have h1 := List.all_eq_true.mp hall q hmem
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and, not_not] at h1
            exact hne (h1 hqp)
          subst hd_eq; subst hf_eq; subst hq_eq
          have hU_val : 3 * 5 ^ 3 * 7 * 37 ^ 1 * 67 ^ 1 = 6507375 := by decide
          have hSU_val : sigma 1 6507375 = 12899328 := by
            rw [← hU_val, hSU]; dsimp [powerSum]
          rw [hU_val] at hbound hweird hdef hSA hSC hSn hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm h1301475_dvd_C
          have hr_le : r ≤ 1200000 := by
            by_contra hr_gt
            have h1 : 1200001 ≤ r := Nat.lt_of_not_le hr_gt
            have h2 : 6507375 * 113 * 1200001 * 1200001 ≤ 6507375 * 113 ^ c * r ^ g * s ^ h := by
              have hc1 : 113 ≤ 113 ^ c := le_pow_of_pos hqp.pos hc
              have hg1 : 1200001 ≤ r ^ g := h1.trans (le_pow_of_pos hrp.pos hg)
              have hh1 : 1200001 ≤ s ^ h :=
                (le_trans h1 (le_trans (Nat.le_add_right r 2) hrs2)).trans (le_pow_of_pos hsp.pos hh)
              exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ hc1) hg1) hh1
            have h3 : 10 ^ 21 ≤ 6507375 * 113 * 1200001 * 1200001 := by decide
            exact Nat.not_le_of_gt (h2.trans_lt hbound) h3
          have hnpU : ¬ 113 ∣ 6507375 := fun h113 =>
            absurd (Nat.eq_one_of_dvd_one (hcopU_q.symm ▸ Nat.dvd_gcd h113 dvd_rfl)) (by decide)
          have hA_hc : HalfCover 18 (6507375 * 113 ^ c) :=
            hU_hc.mul_new_pow (by decide) hqp.pos hnpU (by decide) c
          have hA_pos : 0 < 6507375 * 113 ^ c := by positivity
          have hA_ge : 6507375 * 113 ≤ 6507375 * 113 ^ c :=
            Nat.mul_le_mul_left _ (le_pow_of_pos hqp.pos hc)
          have hnpA : ¬ r ∣ 6507375 * 113 ^ c := fun hdvd =>
            hrp.ne_one (Nat.eq_one_of_dvd_one (hcopA_r.symm ▸ Nat.dvd_gcd hdvd dvd_rfl))
          have hr_ge_115 : 115 ≤ r := hqr2
          have hstep_r : (2 * 18 + 2) * r + 2 * 18 ≤ 6507375 * 113 ^ c :=
            Nat.le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left 38 hr_le) 36)
              (le_trans (by decide : 38 * 1200000 + 36 ≤ 6507375 * 113) hA_ge)
          have hC_hc : HalfCover 18 (6507375 * 113 ^ c * r ^ g) :=
            hA_hc.mul_new_pow hA_pos hrp.pos hnpA hstep_r g
          have hC_big : 1000000000 ≤ 6507375 * 113 ^ c * r ^ g := by
            have h2 : 6507375 * 113 * 115 ≤ 6507375 * 113 ^ c * r ^ g :=
              Nat.mul_le_mul hA_ge (hr_ge_115.trans (le_pow_of_pos hrp.pos hg))
            exact le_trans (by decide : 1000000000 ≤ 6507375 * 113 * 115) h2
          have hs_ge_73 : 73 ≤ s :=
            le_trans (by decide : 73 ≤ 115 + 2) (le_trans (Nat.add_le_add_right hr_ge_115 2) hrs2)
          have hex := excess_in_holes_of_halfCover hC_big hs_ge_73 hh hsp hnsC hC_odd
            hSC4 hC_def hC_hc hC_sm h1301475_dvd_C hbound hweird hdef
          have h3dvd_SU : 3 ∣ sigma 1 6507375 := by rw [hSU_val]; decide
          have h3dvd_sig : 3 ∣ sigma 1 (6507375 * 113 ^ c * r ^ g * s ^ h) := by
            rw [hSn, hSC, hSA]
            exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h3dvd_SU _) _) _
          have h3dvd_n : 3 ∣ 6507375 * 113 ^ c * r ^ g * s ^ h :=
            dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨2169125, by decide⟩ _) _) _
          have hab_n := abundant_sigma hweird.1
          clear hbound hweird hdef hSA hSC hSn hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm h1301475_dvd_C hSU hA_def hA_def'
          omega

end OMA.Erdos470S212

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1]
  intro hprem xs ys ⟨hxs, hys, hlen⟩ hpw hbound hweird hdef
  rcases xs with _ | ⟨⟨p3, e3⟩, _ | ⟨⟨p5, b⟩, _ | ⟨⟨p7, e7⟩, _ | ⟨⟨p37, d⟩, _ | ⟨⟨p67, f⟩, _ | ⟨x5, xs⟩⟩⟩⟩⟩⟩ <;>
    simp at hxs
  obtain ⟨⟨-, rfl, -, he3⟩, ⟨-, rfl, hb⟩, ⟨-, rfl, -, he7⟩, ⟨-, rfl, hd⟩, ⟨-, rfl, hf⟩⟩ := hxs
  subst he3; subst he7
  rcases ys with _ | ⟨⟨q, c⟩, _ | ⟨⟨r, g⟩, _ | ⟨⟨s, h⟩, _ | ⟨y3, ys⟩⟩⟩⟩ <;>
    simp only [List.length_cons, List.length_nil] at hlen <;>
    try omega
  · simp only [List.foldr_cons] at hys
    obtain ⟨hq69, _, hqp, hq_odd, hc, hqr2, _, hrp, hr_odd, hg, hrs2, _, hsp, hs_odd, hh, -⟩ := hys
    by_cases hprem_cond : 3 ≤ b ∧ 127 ≤ q
    · exact hprem [(3, 1), (5, b), (7, 1), (37, d), (67, f)] [(q, c), (r, g), (s, h)]
        ⟨List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, hprem_cond.1, fun h => absurd h (by decide)⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, le_rfl, fun _ => rfl⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, hd, fun h => absurd h (by decide)⟩
          (List.Forall₂.cons ⟨by norm_num, rfl, hf, fun h => absurd h (by decide)⟩ List.Forall₂.nil)))),
          by simp only [List.foldr_cons, List.foldr_nil]; exact ⟨hprem_cond.2, Nat.le_trans (by decide : 3 ≤ 127) hprem_cond.2, hqp, hq_odd, hc, hqr2, Nat.le_trans (by decide : 3 ≤ 127 + 2) (Nat.le_trans (Nat.add_le_add_right hprem_cond.2 2) hqr2), hrp, hr_odd, hg, hrs2, Nat.le_trans (by decide : 3 ≤ 129 + 2) (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hprem_cond.2 2) hqr2) 2) hrs2), hsp, hs_odd, hh, trivial⟩,
          rfl⟩ hpw hbound hweird hdef
    have hq_ge_71 : 71 ≤ q := by
      by_contra hlt
      have h69_70 : q = 69 ∨ q = 70 := by
        have hlt71 : q < 71 := Nat.lt_of_not_le hlt
        clear hpw hbound hweird hdef; omega
      rcases h69_70 with rfl | rfl <;> exact absurd hqp (by decide)
    have hq_odd1 : q % 2 = 1 := Nat.odd_iff.mp hq_odd
    have hr_odd1 : r % 2 = 1 := Nat.odd_iff.mp hr_odd
    have hs_odd1 : s % 2 = 1 := Nat.odd_iff.mp hs_odd
    have hqr : q < r := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hqr2
    have hrs : r < s := Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2)) hrs2
    have hqs : q < s := lt_trans hqr hrs
    have hr_ge_73 : 73 ≤ r := Nat.le_trans (Nat.add_le_add_right hq_ge_71 2) hqr2
    have hs_ge_75 : 75 ≤ s := Nat.le_trans (Nat.add_le_add_right hr_ge_73 2) hrs2
    have hq3 : q ≠ 3 := ne_of_gt (lt_of_lt_of_le (by decide : 3 < 71) hq_ge_71)
    have hq5 : q ≠ 5 := ne_of_gt (lt_of_lt_of_le (by decide : 5 < 71) hq_ge_71)
    have hq7 : q ≠ 7 := ne_of_gt (lt_of_lt_of_le (by decide : 7 < 71) hq_ge_71)
    have hq37 : q ≠ 37 := ne_of_gt (lt_of_lt_of_le (by decide : 37 < 71) hq_ge_71)
    have hq67 : q ≠ 67 := ne_of_gt (lt_of_lt_of_le (by decide : 67 < 71) hq_ge_71)
    have hr3 : r ≠ 3 := ne_of_gt (lt_of_lt_of_le (by decide : 3 < 73) hr_ge_73)
    have hr5 : r ≠ 5 := ne_of_gt (lt_of_lt_of_le (by decide : 5 < 73) hr_ge_73)
    have hr7 : r ≠ 7 := ne_of_gt (lt_of_lt_of_le (by decide : 7 < 73) hr_ge_73)
    have hr37 : r ≠ 37 := ne_of_gt (lt_of_lt_of_le (by decide : 37 < 73) hr_ge_73)
    have hr67 : r ≠ 67 := ne_of_gt (lt_of_lt_of_le (by decide : 67 < 73) hr_ge_73)
    have hs3 : s ≠ 3 := ne_of_gt (lt_of_lt_of_le (by decide : 3 < 75) hs_ge_75)
    have hs5 : s ≠ 5 := ne_of_gt (lt_of_lt_of_le (by decide : 5 < 75) hs_ge_75)
    have hs7 : s ≠ 7 := ne_of_gt (lt_of_lt_of_le (by decide : 7 < 75) hs_ge_75)
    have hs37 : s ≠ 37 := ne_of_gt (lt_of_lt_of_le (by decide : 37 < 75) hs_ge_75)
    have hs67 : s ≠ 67 := ne_of_gt (lt_of_lt_of_le (by decide : 67 < 75) hs_ge_75)
    have hqr_ne : r ≠ q := ne_of_gt hqr
    have hqs_ne : s ≠ q := ne_of_gt hqs
    have hrs_ne : s ≠ r := ne_of_gt hrs
    let U : ℕ := 3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f
    let A : ℕ := U * q ^ c
    let C : ℕ := A * r ^ g
    let n : ℕ := C * s ^ h
    have hn_eq : (([(3, 1), (5, b), (7, 1), (37, d), (67, f)] ++ [(q, c), (r, g), (s, h)]).map
        fun x : ℕ × ℕ => x.1 ^ x.2).prod = n := by
      dsimp only [n, C, A, U]
      simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, pow_one, mul_one]
      ring
    rw [hn_eq] at hbound hweird hdef
    have hp3 : (3 : ℕ).Prime := by decide
    have hp5 : (5 : ℕ).Prime := by decide
    have hp7 : (7 : ℕ).Prime := by decide
    have hp37 : (37 : ℕ).Prime := by decide
    have hp67 : (67 : ℕ).Prime := by decide
    have hSU : ArithmeticFunction.sigma 1 U =
        32 * Erdos470S212.powerSum 5 b * Erdos470S212.powerSum 37 d * Erdos470S212.powerSum 67 f := by
      dsimp only [U]
      have hcop5 : (5 : ℕ).Coprime 3 := by decide
      have hcop7 : (7 : ℕ).Coprime (3 * 5 ^ b) :=
        Erdos470S212.coprime_mul_of_primes (by decide) (Erdos470S212.coprime_pow_of_ne hp7 hp5 (by decide))
      have hcop37 : (37 : ℕ).Coprime (3 * 5 ^ b * 7) :=
        Erdos470S212.coprime_mul_of_primes
          (Erdos470S212.coprime_mul_of_primes (by decide) (Erdos470S212.coprime_pow_of_ne hp37 hp5 (by decide)))
          (by decide)
      have hcop67 : (67 : ℕ).Coprime (3 * 5 ^ b * 7 * 37 ^ d) :=
        Erdos470S212.coprime_mul_of_primes
          (Erdos470S212.coprime_mul_of_primes
            (Erdos470S212.coprime_mul_of_primes (by decide) (Erdos470S212.coprime_pow_of_ne hp67 hp5 (by decide)))
            (by decide))
          (Erdos470S212.coprime_pow_of_ne hp67 hp37 (by decide))
      rw [show 3 * 5 ^ b * 7 * 37 ^ d * 67 ^ f = ((3 * 5 ^ b * 7) * 37 ^ d) * 67 ^ f by rfl]
      rw [Erdos470S212.sigma_mul_pow hcop67 hp67, Erdos470S212.sigma_mul_pow hcop37 hp37,
        show 3 * 5 ^ b * 7 = (3 * 5 ^ b) * 7 by rfl,
        show (7 : ℕ) = 7 ^ 1 by rfl,
        Erdos470S212.sigma_mul_pow (by simpa using hcop7) hp7,
        Erdos470S212.sigma_mul_pow hcop5 hp5]
      have hsig3 : ArithmeticFunction.sigma 1 3 = 4 := by decide
      have hps7 : Erdos470S212.powerSum 7 1 = 8 := by decide
      rw [hsig3, hps7]
      ring
    have hcopU_q : q.Coprime U := by
      dsimp only [U]
      exact Erdos470S212.coprime_mul_of_primes (Erdos470S212.coprime_mul_of_primes
        (Erdos470S212.coprime_mul_of_primes (Erdos470S212.coprime_mul_of_primes
          ((Nat.coprime_primes hqp hp3).mpr hq3)
          (Erdos470S212.coprime_pow_of_ne hqp hp5 hq5))
          ((Nat.coprime_primes hqp hp7).mpr hq7))
        (Erdos470S212.coprime_pow_of_ne hqp hp37 hq37))
        (Erdos470S212.coprime_pow_of_ne hqp hp67 hq67)
    have hcopA_r : r.Coprime A := by
      dsimp only [A, U]
      exact Erdos470S212.coprime_mul_of_primes (Erdos470S212.coprime_mul_of_primes
        (Erdos470S212.coprime_mul_of_primes (Erdos470S212.coprime_mul_of_primes
          (Erdos470S212.coprime_mul_of_primes
            ((Nat.coprime_primes hrp hp3).mpr hr3)
            (Erdos470S212.coprime_pow_of_ne hrp hp5 hr5))
            ((Nat.coprime_primes hrp hp7).mpr hr7))
          (Erdos470S212.coprime_pow_of_ne hrp hp37 hr37))
          (Erdos470S212.coprime_pow_of_ne hrp hp67 hr67))
        (Erdos470S212.coprime_pow_of_ne hrp hqp hqr_ne)
    have hcopC_s : s.Coprime C := by
      dsimp only [C, A, U]
      exact Erdos470S212.coprime_mul_of_primes (Erdos470S212.coprime_mul_of_primes
        (Erdos470S212.coprime_mul_of_primes (Erdos470S212.coprime_mul_of_primes
          (Erdos470S212.coprime_mul_of_primes (Erdos470S212.coprime_mul_of_primes
            ((Nat.coprime_primes hsp hp3).mpr hs3)
            (Erdos470S212.coprime_pow_of_ne hsp hp5 hs5))
            ((Nat.coprime_primes hsp hp7).mpr hs7))
          (Erdos470S212.coprime_pow_of_ne hsp hp37 hs37))
          (Erdos470S212.coprime_pow_of_ne hsp hp67 hs67))
          (Erdos470S212.coprime_pow_of_ne hsp hqp hqs_ne))
        (Erdos470S212.coprime_pow_of_ne hsp hrp hrs_ne)
    have hSA : ArithmeticFunction.sigma 1 A = ArithmeticFunction.sigma 1 U * Erdos470S212.powerSum q c := by
      dsimp only [A]; exact Erdos470S212.sigma_mul_pow hcopU_q hqp
    have hSC : ArithmeticFunction.sigma 1 C = ArithmeticFunction.sigma 1 A * Erdos470S212.powerSum r g := by
      dsimp only [C]; exact Erdos470S212.sigma_mul_pow hcopA_r hrp
    have hSn : ArithmeticFunction.sigma 1 n = ArithmeticFunction.sigma 1 C * Erdos470S212.powerSum s h := by
      dsimp only [n]; exact Erdos470S212.sigma_mul_pow hcopC_s hsp
    have hU_pos : 0 < U := by
      dsimp only [U]
      positivity
    have hA_pos : 0 < A := Nat.mul_pos hU_pos (pow_pos hqp.pos _)
    have hC_pos : 0 < C := Nat.mul_pos hA_pos (pow_pos hrp.pos _)
    have hn_pos : 0 < n := Nat.mul_pos hC_pos (pow_pos hsp.pos _)
    have hA_dvd_n : A ∣ n := by
      dsimp only [n, C]; exact dvd_mul_of_dvd_left (dvd_mul_right A (r ^ g)) (s ^ h)
    have hC_dvd_n : C ∣ n := dvd_mul_right C (s ^ h)
    have hrg_gt : 1 < r ^ g := lt_of_lt_of_le hrp.one_lt (Erdos470S212.le_pow_of_pos hrp.pos hg)
    have hsh_gt : 1 < s ^ h := lt_of_lt_of_le hsp.one_lt (Erdos470S212.le_pow_of_pos hsp.pos hh)
    have hA_lt_n : A < n := by
      calc A < A * r ^ g := lt_mul_of_one_lt_right hA_pos hrg_gt
        _ < C * s ^ h := lt_mul_of_one_lt_right hC_pos hsh_gt
    have hC_lt_n : C < n := lt_mul_of_one_lt_right hC_pos hsh_gt
    have hA_def : ArithmeticFunction.sigma 1 A < 2 * A :=
      Erdos470S212.deficient_sigma (hdef A (Nat.mem_properDivisors.mpr ⟨hA_dvd_n, hA_lt_n⟩))
    have hC_def : ArithmeticFunction.sigma 1 C < 2 * C :=
      Erdos470S212.deficient_sigma (hdef C (Nat.mem_properDivisors.mpr ⟨hC_dvd_n, hC_lt_n⟩))
    have h1301475_dvd_U : 1301475 ∣ U := by
      obtain ⟨b', rfl⟩ := Nat.exists_eq_add_of_le hb
      obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le hd
      obtain ⟨f', rfl⟩ := Nat.exists_eq_add_of_le hf
      refine ⟨5 ^ b' * 37 ^ d' * 67 ^ f', ?_⟩
      dsimp only [U]
      simp only [pow_add, pow_one]
      ring
    have h1301475_dvd_C : 1301475 ∣ C :=
      h1301475_dvd_U.trans (dvd_trans (dvd_mul_right U (q ^ c)) (dvd_mul_right A (r ^ g)))
    have hU_ge : 1301475 ≤ U := Nat.le_of_dvd hU_pos h1301475_dvd_U
    have hSC4 : 4 ∣ ArithmeticFunction.sigma 1 C := by
      rw [hSC, hSA, hSU]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨8, by decide⟩ _) _) _) _) _
    have hC_odd : C % 2 = 1 := by
      dsimp only [C, A, U]
      have ho5 : (5 ^ b) % 2 = 1 := by simp [Nat.pow_mod]
      have ho37 : (37 ^ d) % 2 = 1 := by simp [Nat.pow_mod]
      have ho67 : (67 ^ f) % 2 = 1 := by simp [Nat.pow_mod]
      have hoq : (q ^ c) % 2 = 1 := by rw [Nat.pow_mod, hq_odd1]; simp
      have hor : (r ^ g) % 2 = 1 := by rw [Nat.pow_mod, hr_odd1]; simp
      simp [Nat.mul_mod, ho5, ho37, ho67, hoq, hor]
    have hnsC : ¬ s ∣ C := fun hdvd =>
      hsp.ne_one (Nat.eq_one_of_dvd_one (hcopC_s.symm ▸ Nat.dvd_gcd hdvd dvd_rfl))
    have hU_hc : Erdos470S212.HalfCover 18 U := Erdos470S212.halfCover_base_pows hb hd hf
    have hU_sm : Erdos470S212.SmallCovered U 18 Erdos470S212.holes18 :=
      Erdos470S212.smallCovered_mono h1301475_dvd_U hU_pos Erdos470S212.baseCoverAndSmall.2
    have hC_sm : Erdos470S212.SmallCovered C 18 Erdos470S212.holes18 :=
      Erdos470S212.smallCovered_mono h1301475_dvd_C hC_pos Erdos470S212.baseCoverAndSmall.2
    by_cases hb3 : 3 ≤ b
    · have hq126 : q ≤ 126 := Nat.lt_succ_iff.mp (Nat.lt_of_not_le fun h => hprem_cond ⟨hb3, h⟩)
      exact Erdos470S212.case_b3 hb3 hd hf hc hg hh hq126 hqr2 hrs2 hqp hrp hsp
        hbound hweird hdef hSU hSA hSC hSn hA_def hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm
        h1301475_dvd_C
    · have hb_eq : b = 2 := Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_not_le hb3)) hb
      subst hb_eq
      have hU_525 : U = 525 * 37 ^ d * 67 ^ f := by dsimp only [U]; ring
      dsimp only [n, C, A] at hbound hweird hdef hSA hSC hSn hA_def hC_def hcopA_r hnsC hSC4 hC_odd hC_sm h1301475_dvd_C
      rw [hU_525] at hbound hweird hdef hSU hSA hSC hSn hA_def hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm h1301475_dvd_C
      have hSU' : ArithmeticFunction.sigma 1 (525 * 37 ^ d * 67 ^ f) =
          992 * Erdos470S212.powerSum 37 d * Erdos470S212.powerSum 67 f := by
        rw [hSU]; dsimp [Erdos470S212.powerSum]
      exact Erdos470S212.case_b2 hd hf hc hg hh hq_ge_71 hqr2 hrs2 hqp hrp hsp hq_odd1 hr_odd1 hs_odd1
        hbound hweird hdef hSU' hSA hSC hSn hA_def hC_def hcopU_q hcopA_r hnsC hSC4 hC_odd hU_hc hC_sm
        h1301475_dvd_C
