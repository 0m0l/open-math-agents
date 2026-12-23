import OMAReductions.R_arxiv_2501_17383_R1

-- Step arxiv-2501.17383.R1.H2: hypothesis H2 of reduction arxiv-2501.17383.R1
-- Credit: @josephabickel
-- H2 := ∀ (K : Type) [Field K] [Infinite K] (s : ℕ), 2 ≤ s →
--     ∀ d : Fin s → ℕ, (∀ i, 1 ≤ d i) → (∃ i, 2 ≤ d i) →
--       ∀ Q : MvPolynomial (Parameter 2 s d) K, Q ≠ 0 →
--         ∃ (a : Parameter 2 s d → K) (f : Fin s → MvPolynomial (Fin 2) K),
--           MvPolynomial.eval a Q ≠ 0 ∧
--           (∀ i, (f i).IsHomogeneous (d i)) ∧
--           (∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z) ∧
--           WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f)))

namespace OMA_arxiv_2501_17383_R1_H2

open OMA.S_arxiv_2501_17383 OMA.R_arxiv_2501_17383_R1
open scoped Matrix

/-! ### Part 1: Exponent degree helpers & finite exponent sets -/

private lemma degree_eq_sum_univ {n : ℕ} (a : Exponent n) : a.degree = ∑ i : Fin n, a i :=
  Finsupp.sum_fintype a (fun _ k => k) (fun _ => rfl)

private lemma degree_add_eq {n : ℕ} (a b : Exponent n) : (a + b).degree = a.degree + b.degree := by
  rw [degree_eq_sum_univ, degree_eq_sum_univ, degree_eq_sum_univ, ← Finset.sum_add_distrib]
  rfl

private lemma degree_mono_le {n : ℕ} {a b : Exponent n} (h : a ≤ b) : a.degree ≤ b.degree := by
  rw [degree_eq_sum_univ, degree_eq_sum_univ]
  exact Finset.sum_le_sum fun i _ => h i

private lemma weight_one_eq_degree {n : ℕ} (a : Exponent n) : Finsupp.weight 1 a = a.degree := by
  rw [Finsupp.weight_apply]
  simp [Finsupp.degree, Finsupp.sum]
  rfl

private noncomputable def expsOfDegFinset (n t : ℕ) : Finset (Exponent n) :=
  ((Fintype.piFinset (fun _ : Fin n => Finset.range (t + 1))).image
    Finsupp.equivFunOnFinite.symm).filter (fun a => a.degree = t)

private lemma mem_expsOfDegFinset {n t : ℕ} {a : Exponent n} :
    a ∈ expsOfDegFinset n t ↔ a.degree = t := by
  unfold expsOfDegFinset
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun hdeg => ⟨?_, hdeg⟩⟩
  rw [Finset.mem_image]
  refine ⟨fun i => a i, ?_, by ext i; simp⟩
  rw [Fintype.mem_piFinset]
  intro i
  rw [Finset.mem_range]
  have hle : a i ≤ a.degree := by
    rw [degree_eq_sum_univ]
    exact Finset.single_le_sum (f := fun j : Fin n => a j) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  omega



/-! ### Part 2: Dickson's finite basis for any set of exponents -/

private lemma exists_finset_le_of_set {n : ℕ} (J : Set (Exponent n)) :
    ∃ G : Finset (Exponent n), (↑G : Set (Exponent n)) ⊆ J ∧ ∀ a ∈ J, ∃ b ∈ G, b ≤ a := by
  classical
  by_contra hnone
  push Not at hnone
  have hstep : ∀ G : Finset (Exponent n), (↑G : Set (Exponent n)) ⊆ J →
      ∃ a : Exponent n, a ∈ J ∧ ∀ b ∈ G, ¬ b ≤ a := hnone
  let nextStep (L : List (Exponent n)) : List (Exponent n) :=
    if h : (↑L.toFinset : Set (Exponent n)) ⊆ J then
      Classical.choose (hstep L.toFinset h) :: L
    else L
  let pref : ℕ → List (Exponent n) := fun k => nextStep^[k] []
  have hpref_sub : ∀ k, (↑(pref k).toFinset : Set (Exponent n)) ⊆ J := by
    intro k
    induction k with
    | zero => simp [pref]
    | succ k ih =>
      have hrew : pref (k + 1) = nextStep (pref k) := Function.iterate_succ_apply' nextStep k []
      rw [hrew]
      dsimp only [nextStep]
      rw [dif_pos ih]
      intro x hx
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · convert (Classical.choose_spec (hstep (pref k).toFinset ih)).1; simp
      · exact ih (by simpa using hx')
  let seq (k : ℕ) : Exponent n := Classical.choose (hstep (pref k).toFinset (hpref_sub k))
  have hseq_in_pref : ∀ i k, i < k → seq i ∈ pref k := by
    intro i k hik
    induction k with
    | zero => omega
    | succ k ih =>
      have hrew : pref (k + 1) = seq k :: pref k := by
        have h1 : pref (k + 1) = nextStep (pref k) := Function.iterate_succ_apply' nextStep k []
        rw [h1]; dsimp only [nextStep]; rw [dif_pos (hpref_sub k)]
      rw [hrew, List.mem_cons]
      by_cases h : i = k
      · left; rw [h]
      · right; exact ih (by omega)
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := Fin n →₀ ℕ)) seq
  have hnot := (Classical.choose_spec (hstep (pref j).toFinset (hpref_sub j))).2
    (seq i) (List.mem_toFinset.mpr (hseq_in_pref i j hij))
  exact hnot hle

/-! ### Part 3: Clearing denominators over `FractionRing R` -/

private lemma exists_common_denom {R : Type*} [CommRing R] [IsDomain R]
    (T : Finset (FractionRing R)) :
    ∃ D : R, D ≠ 0 ∧ ∀ x ∈ T, ∃ r : R, algebraMap R (FractionRing R) r =
      algebraMap R (FractionRing R) D * x := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | insert a s ha ih =>
    obtain ⟨D, hD, hDs⟩ := ih
    obtain ⟨⟨num, den⟩, hfrac⟩ := IsLocalization.surj (nonZeroDivisors R) a
    have hden_ne : (den : R) ≠ 0 := nonZeroDivisors.ne_zero den.2
    refine ⟨D * (den : R), mul_ne_zero hD hden_ne, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · refine ⟨D * num, ?_⟩
      rw [map_mul, map_mul, mul_assoc, mul_comm (algebraMap R (FractionRing R) (den : R)) x, hfrac]
    · obtain ⟨r, hr⟩ := hDs x hxs
      refine ⟨(den : R) * r, ?_⟩
      rw [map_mul, map_mul, hr]; ring

private lemma clear_denom_poly {R : Type*} [CommRing R] [IsDomain R] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin n) (FractionRing R)) :
    ∃ (D : R) (gR : Fin s → MvPolynomial (Fin n) R), D ≠ 0 ∧
      ∀ i : Fin s, MvPolynomial.map (algebraMap R (FractionRing R)) (gR i) =
        MvPolynomial.C (algebraMap R (FractionRing R) D) * g i := by
  classical
  let ι := algebraMap R (FractionRing R)
  let T : Finset (FractionRing R) :=
    Finset.univ.biUnion fun i => (g i).support.image fun α => (g i).coeff α
  obtain ⟨D, hD, hDT⟩ := exists_common_denom T
  have hlift : ∀ (i : Fin s) (α : Exponent n), ∃ r : R, ι r = ι D * (g i).coeff α := by
    intro i α
    by_cases hα : α ∈ (g i).support
    · exact hDT ((g i).coeff α) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_image.mpr ⟨α, hα, rfl⟩⟩)
    · refine ⟨0, ?_⟩
      rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, map_zero]
  let gR : Fin s → MvPolynomial (Fin n) R := fun i =>
    ∑ α ∈ (g i).support, MvPolynomial.monomial α (Classical.choose (hlift i α))
  refine ⟨D, gR, hD, fun i => ?_⟩
  ext α
  rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul]
  simp only [gR, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with hα
  · exact Classical.choose_spec (hlift i α)
  · rw [MvPolynomial.notMem_support_iff.mp hα, mul_zero, map_zero]

/-! ### Part 4: Homogeneous components & Macaulay matrix -/

private noncomputable def homPart {L : Type*} [CommRing L] {n : ℕ} (t : ℕ)
    (q : MvPolynomial (Fin n) L) : MvPolynomial (Fin n) L :=
  ∑ α ∈ q.support.filter (fun a => a.degree = t), MvPolynomial.monomial α (q.coeff α)

private lemma coeff_homPart {L : Type*} [CommRing L] {n : ℕ} (t : ℕ)
    (q : MvPolynomial (Fin n) L) (α : Exponent n) :
    (homPart t q).coeff α = if α.degree = t then q.coeff α else 0 := by
  classical
  unfold homPart
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hdeg : α.degree = t
  · rw [if_pos hdeg]
    by_cases hmem : α ∈ q.support
    · rw [if_pos (Finset.mem_filter.mpr ⟨hmem, hdeg⟩)]
    · rw [if_neg (fun h => hmem (Finset.mem_filter.mp h).1),
        MvPolynomial.notMem_support_iff.mp hmem]
  · rw [if_neg hdeg]
    simp [hdeg]

private lemma isHomogeneous_homPart {L : Type*} [CommRing L] {n : ℕ} (t : ℕ)
    (q : MvPolynomial (Fin n) L) : (homPart t q).IsHomogeneous t := by
  intro α hα
  rw [weight_one_eq_degree]
  by_contra hne
  rw [coeff_homPart, if_neg hne] at hα
  exact hα rfl

private lemma isHomogeneous_monomial_one {L : Type*} [CommRing L] {n : ℕ} {a : Exponent n} {D : ℕ}
    (ha : a.degree = D) : (MvPolynomial.monomial a (1 : L)).IsHomogeneous D := by
  intro α hα
  rw [weight_one_eq_degree]
  rw [MvPolynomial.coeff_monomial] at hα
  split_ifs at hα with h
  · rw [← h, ha]
  · exact absurd rfl hα

private lemma isHomogeneous_smul' {L : Type*} [CommRing L] {n : ℕ} {t : ℕ}
    {h : MvPolynomial (Fin n) L} (hh : h.IsHomogeneous t) (c : L) :
    (c • h).IsHomogeneous t := by
  intro α hα
  rw [MvPolynomial.coeff_smul, smul_eq_mul] at hα
  exact hh (right_ne_zero_of_mul hα)

private lemma homPart_eq_self_of_isHomogeneous {L : Type*} [CommRing L] {n : ℕ} {t : ℕ}
    {q : MvPolynomial (Fin n) L} (hq : q.IsHomogeneous t) : homPart t q = q := by
  ext α
  rw [coeff_homPart]
  split_ifs with hdeg
  · rfl
  · exact (hq.coeff_eq_zero hdeg).symm

private lemma homPart_add {L : Type*} [CommRing L] {n : ℕ} (t : ℕ)
    (p q : MvPolynomial (Fin n) L) : homPart t (p + q) = homPart t p + homPart t q := by
  ext α; simp only [MvPolynomial.coeff_add, coeff_homPart]; split_ifs <;> simp

private lemma homPart_sum {L : Type*} [CommRing L] {n : ℕ} {ι : Type*} (t : ℕ)
    (S : Finset ι) (F : ι → MvPolynomial (Fin n) L) :
    homPart t (∑ i ∈ S, F i) = ∑ i ∈ S, homPart t (F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => ext α; simp [coeff_homPart]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, homPart_add, ih]

private lemma homPart_mul_of_isHomogeneous {L : Type*} [CommRing L] {n : ℕ} (t D : ℕ)
    (q g : MvPolynomial (Fin n) L) (hg : g.IsHomogeneous D) :
    homPart t (q * g) = if D ≤ t then homPart (t - D) q * g else 0 := by
  classical
  ext α
  rw [coeff_homPart]
  by_cases hdeg : α.degree = t
  · rw [if_pos hdeg]
    split_ifs with hDt
    · rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
      refine Finset.sum_congr rfl fun xy hxy => ?_
      have hsum_xy : xy.1 + xy.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      by_cases hg0 : g.coeff xy.2 = 0
      · simp [hg0]
      · have hyD : xy.2.degree = D := by rw [← weight_one_eq_degree]; exact hg hg0
        have hxdeg : xy.1.degree = t - D := by
          have hsum : xy.1.degree + xy.2.degree = α.degree := by
            rw [← hsum_xy, degree_add_eq]
          omega
        rw [coeff_homPart, if_pos hxdeg]
    · rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun xy hxy => ?_
      have hsum_xy : xy.1 + xy.2 = α := Finset.HasAntidiagonal.mem_antidiagonal.mp hxy
      by_cases hg0 : g.coeff xy.2 = 0
      · simp [hg0]
      · have hyD : xy.2.degree = D := by rw [← weight_one_eq_degree]; exact hg hg0
        have hsum : xy.1.degree + xy.2.degree = α.degree := by
          rw [← hsum_xy, degree_add_eq]
        omega
  · rw [if_neg hdeg]
    split_ifs with hDt
    · have hhom : (homPart (t - D) q * g).IsHomogeneous t := by
        have h1 := (isHomogeneous_homPart (t - D) q).mul hg
        rwa [Nat.sub_add_cancel hDt] at h1
      exact (hhom.coeff_eq_zero hdeg).symm
    · simp

/-! ### Part 5: Dimension of homogeneous ideal component = number of initial exponents -/

private lemma mem_initialExponents_iff_exists_hom {L : Type} [Field L] {n s : ℕ}
    (m : MonomialOrder.{0, 0} (Fin n))
    (hm : ∀ a b : Exponent n, m.toSyn a < m.toSyn b ↔ degRevLexLT a b)
    {d : Fin s → ℕ} {g : Fin s → MvPolynomial (Fin n) L}
    (hg : ∀ i, (g i).IsHomogeneous (d i)) {t : ℕ} {b : Exponent n} (hb : b.degree = t) :
    b ∈ initialExponents (Ideal.span (Set.range g)) ↔
      ∃ h ∈ Ideal.span (Set.range g), h.IsHomogeneous t ∧ h ≠ 0 ∧ m.degree h = b := by
  classical
  constructor
  · intro hmem
    obtain ⟨h, hhI, hh0, hle⟩ := (mem_initialExponents_iff m hm _ b).mp hmem
    set b' := m.degree h
    have hb'_mem : b' ∈ h.support := m.degree_mem_support hh0
    set k := b'.degree
    have hk_le : k ≤ t := by
      have := degree_mono_le hle
      omega
    have hhk_I : homPart k h ∈ Ideal.span (Set.range g) := by
      obtain ⟨q, hq⟩ := (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin n) L)).mp hhI
      have hdecomp : homPart k h =
          ∑ i : Fin s, (if d i ≤ k then homPart (k - d i) (q i) else 0) * g i := by
        rw [← hq, homPart_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [homPart_mul_of_isHomogeneous k (d i) (q i) (g i) (hg i)]
        split_ifs <;> simp
      rw [hdecomp]
      exact (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin n) L)).mpr
        ⟨fun i => if d i ≤ k then homPart (k - d i) (q i) else 0, rfl⟩
    have hhk_lead : homPart k h ≠ 0 ∧ m.degree (homPart k h) = b' := by
      rw [← isLeading_iff m hm]
      refine ⟨?_, ?_⟩
      · rw [MvPolynomial.mem_support_iff, coeff_homPart, if_pos rfl]
        exact MvPolynomial.mem_support_iff.mp hb'_mem
      · intro c hc
        have hc_supp : c ∈ h.support := by
          rw [MvPolynomial.mem_support_iff] at hc ⊢
          rw [coeff_homPart] at hc
          split_ifs at hc with hd
          · exact hc
          · exact absurd rfl hc
        exact ((isLeading_iff m hm h b').mpr ⟨hh0, rfl⟩).2 c hc_supp
    let h' := MvPolynomial.monomial (b - b') (1 : L) * homPart k h
    have hh'_I : h' ∈ Ideal.span (Set.range g) := Ideal.mul_mem_left _ _ hhk_I
    have hsub_deg : (b - b').degree = t - k := by
      have hadd : (b - b') + b' = b := tsub_add_cancel_of_le hle
      have hdeg := degree_add_eq (b - b') b'
      rw [hadd, hb] at hdeg
      omega
    have hh'_hom : h'.IsHomogeneous t := by
      have hmon : (MvPolynomial.monomial (b - b') (1 : L)).IsHomogeneous (t - k) :=
        isHomogeneous_monomial_one hsub_deg
      have hmul := hmon.mul (isHomogeneous_homPart k h)
      rwa [Nat.sub_add_cancel hk_le] at hmul
    have hmon_ne : MvPolynomial.monomial (b - b') (1 : L) ≠ 0 :=
      MvPolynomial.monomial_eq_zero.not.mpr one_ne_zero
    have hh'_ne : h' ≠ 0 := mul_ne_zero hmon_ne hhk_lead.1
    have hh'_deg : m.degree h' = b := by
      have hdeg_mul := m.degree_mul hmon_ne hhk_lead.1
      rw [m.degree_monomial, if_neg one_ne_zero, hhk_lead.2, tsub_add_cancel_of_le hle] at hdeg_mul
      exact hdeg_mul
    exact ⟨h', hh'_I, hh'_hom, hh'_ne, hh'_deg⟩
  · rintro ⟨h, hhI, _, hh0, hdeg⟩
    exact (mem_initialExponents_iff m hm _ b).mpr ⟨h, hhI, hh0, hdeg.le⟩

open Classical in
private lemma finrank_eq_card_leading_exponents {L : Type} [Field L] {n t : ℕ}
    (m : MonomialOrder.{0, 0} (Fin n))
    (W : Submodule L (MvPolynomial (Fin n) L))
    (hW : ∀ h ∈ W, h.IsHomogeneous t) :
    Module.finrank L W =
      ((expsOfDegFinset n t).filter (fun b => ∃ h ∈ W, h ≠ 0 ∧ m.degree h = b)).card := by
  let S : Finset (Exponent n) :=
    (expsOfDegFinset n t).filter (fun b => ∃ h ∈ W, h ≠ 0 ∧ m.degree h = b)
  have hpick : ∀ b : S, ∃ h : W, (h : MvPolynomial (Fin n) L) ≠ 0 ∧ m.degree (h : MvPolynomial (Fin n) L) = b.1 := by
    intro b
    obtain ⟨h, hhW, hh0, hdeg⟩ := (Finset.mem_filter.mp b.2).2
    exact ⟨⟨h, hhW⟩, hh0, hdeg⟩
  let v : S → W := fun b => Classical.choose (hpick b)
  have hv_ne : ∀ b : S, (v b : MvPolynomial (Fin n) L) ≠ 0 :=
    fun b => (Classical.choose_spec (hpick b)).1
  have hv_deg : ∀ b : S, m.degree (v b : MvPolynomial (Fin n) L) = b.1 :=
    fun b => (Classical.choose_spec (hpick b)).2
  have hli : LinearIndependent L v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    by_contra hnot
    push Not at hnot
    let supp := Finset.univ.filter (fun b : S => c b ≠ 0)
    have hne : supp.Nonempty := by
      obtain ⟨b0, hb0⟩ := hnot
      exact ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_univ b0, hb0⟩⟩
    obtain ⟨bmax, hbmax_mem, hbmax⟩ :=
      Finset.exists_max_image supp (fun b : S => m.toSyn b.1) hne
    have hcoeff0 : ((∑ b : S, c b • v b : W) : MvPolynomial (Fin n) L).coeff bmax.1 = 0 := by
      rw [hc]; simp
    rw [Submodule.coe_sum, MvPolynomial.coeff_sum] at hcoeff0
    have hsum_single : ∑ b : S, (c b • (v b : MvPolynomial (Fin n) L)).coeff bmax.1 =
        c bmax * (v bmax : MvPolynomial (Fin n) L).coeff bmax.1 := by
      rw [Finset.sum_eq_single bmax]
      · simp
      · intro b _ hne_b
        simp only [MvPolynomial.coeff_smul, smul_eq_mul]
        by_cases hcb : c b = 0
        · simp [hcb]
        · have hb_supp : b ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩
          have hle := hbmax b hb_supp
          have hlt : m.toSyn b.1 < m.toSyn bmax.1 :=
            lt_of_le_of_ne hle fun heq => hne_b (Subtype.ext (m.toSyn.injective heq))
          have hnot_mem : bmax.1 ∉ (v b : MvPolynomial (Fin n) L).support := by
            intro hmem
            have hle' := m.le_degree hmem
            rw [hv_deg b] at hle'
            exact not_lt.mpr hle' hlt
          rw [MvPolynomial.notMem_support_iff.mp hnot_mem, mul_zero]
      · intro h; exact absurd (Finset.mem_univ bmax) h
    simp only [Submodule.coe_smul] at hcoeff0
    rw [hsum_single] at hcoeff0
    have hc_ne : c bmax ≠ 0 := (Finset.mem_filter.mp hbmax_mem).2
    have hlead_ne : (v bmax : MvPolynomial (Fin n) L).coeff bmax.1 ≠ 0 := by
      rw [← hv_deg bmax]
      exact MvPolynomial.mem_support_iff.mp (m.degree_mem_support (hv_ne bmax))
    exact mul_ne_zero hc_ne hlead_ne hcoeff0
  have hspan : ⊤ ≤ Submodule.span L (Set.range v) := by
    intro w _
    by_contra hw_not
    let bad : Set m.syn := {s | ∃ u : W, u ∉ Submodule.span L (Set.range v) ∧
      m.toSyn (m.degree (u : MvPolynomial (Fin n) L)) = s}
    have hbad_ne : bad.Nonempty := ⟨_, w, hw_not, rfl⟩
    let smin := m.wellFoundedLT_syn.wf.min bad hbad_ne
    obtain ⟨u, hu_not, hu_deg⟩ := m.wellFoundedLT_syn.wf.min_mem bad hbad_ne
    have hu_ne : (u : MvPolynomial (Fin n) L) ≠ 0 := by
      intro h0
      apply hu_not
      have : u = 0 := Subtype.ext h0
      rw [this]; exact Submodule.zero_mem _
    set b := m.degree (u : MvPolynomial (Fin n) L)
    have hb_deg : b.degree = t := degree_degree_of_isHomogeneous m (hW u.1 u.2) hu_ne
    have hb_S : b ∈ S :=
      Finset.mem_filter.mpr ⟨mem_expsOfDegFinset.mpr hb_deg, u.1, u.2, hu_ne, rfl⟩
    let bS : S := ⟨b, hb_S⟩
    let lam : L := (u : MvPolynomial (Fin n) L).coeff b / (v bS : MvPolynomial (Fin n) L).coeff b
    let u' : W := u - lam • v bS
    have hu'_not : u' ∉ Submodule.span L (Set.range v) := by
      intro hmem
      apply hu_not
      have hv_mem : lam • v bS ∈ Submodule.span L (Set.range v) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨bS, rfl⟩)
      have heq : u = u' + lam • v bS := by simp [u']
      rw [heq]; exact Submodule.add_mem _ hmem hv_mem
    have hu'_ne : (u' : MvPolynomial (Fin n) L) ≠ 0 := by
      intro h0; apply hu'_not
      have : u' = 0 := Subtype.ext h0
      rw [this]; exact Submodule.zero_mem _
    have hvb_coeff : (v bS : MvPolynomial (Fin n) L).coeff b ≠ 0 := by
      have := hv_deg bS
      change m.degree (v bS : MvPolynomial (Fin n) L) = b at this
      rw [← this]
      exact MvPolynomial.mem_support_iff.mp (m.degree_mem_support (hv_ne bS))
    have hu'_lt : m.toSyn (m.degree (u' : MvPolynomial (Fin n) L)) < smin := by
      have hsmin_eq : smin = m.toSyn b := hu_deg.symm
      rw [hsmin_eq]
      have hmem_supp : m.degree (u' : MvPolynomial (Fin n) L) ∈ (u' : MvPolynomial (Fin n) L).support :=
        m.degree_mem_support hu'_ne
      have hne_b : m.degree (u' : MvPolynomial (Fin n) L) ≠ b := by
        intro heq
        have hzero : (u' : MvPolynomial (Fin n) L).coeff b = 0 := by
          simp only [u', Submodule.coe_sub, Submodule.coe_smul, MvPolynomial.coeff_sub,
            MvPolynomial.coeff_smul, smul_eq_mul, lam]
          rw [div_mul_cancel₀ _ hvb_coeff, sub_self]
        rw [← heq] at hzero
        exact MvPolynomial.mem_support_iff.mp hmem_supp hzero
      have hle_b : m.toSyn (m.degree (u' : MvPolynomial (Fin n) L)) ≤ m.toSyn b := by
        set d' := m.degree (u' : MvPolynomial (Fin n) L)
        have hcoeff_ne : (u' : MvPolynomial (Fin n) L).coeff d' ≠ 0 :=
          MvPolynomial.mem_support_iff.mp hmem_supp
        simp only [u', Submodule.coe_sub, Submodule.coe_smul, MvPolynomial.coeff_sub,
          MvPolynomial.coeff_smul, smul_eq_mul] at hcoeff_ne
        by_cases h1 : (u : MvPolynomial (Fin n) L).coeff d' ≠ 0
        · exact m.le_degree (MvPolynomial.mem_support_iff.mpr h1)
        · push Not at h1
          rw [h1, zero_sub, neg_ne_zero] at hcoeff_ne
          have h2 : (v bS : MvPolynomial (Fin n) L).coeff d' ≠ 0 :=
            right_ne_zero_of_mul hcoeff_ne
          have hle' := m.le_degree (MvPolynomial.mem_support_iff.mpr h2)
          rwa [hv_deg bS] at hle'
      exact lt_of_le_of_ne hle_b (fun h => hne_b (m.toSyn.injective h))
    exact m.wellFoundedLT_syn.wf.not_lt_min bad ⟨u', hu'_not, rfl⟩ hu'_lt
  let B : Module.Basis S L W := Module.Basis.mk hli hspan
  rw [Module.finrank_eq_card_basis B, Fintype.card_coe]

/-! ### Part 6: Specialization cannot increase matrix rank -/

private lemma exists_submatrix_cols_eq_rank {K : Type*} [Field K] {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] (A : Matrix I J K) :
    ∃ c : Fin A.rank → J, (A.submatrix id c).rank = A.rank := by
  classical
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent K (Set.range A.col)
  have hfin_span : Module.finrank K (Submodule.span K t) = A.rank := by
    rw [ht_span, Matrix.rank_eq_finrank_span_cols]
  have hfin_t : t.Finite := by
    have : Module.Finite K (I → K) := inferInstance
    exact LinearIndependent.finite ht_li
  let tFin := hfin_t.toFinset
  have hcard : tFin.card = A.rank := by
    have hli' : LinearIndependent K (fun x : tFin => (x.1 : I → K)) := by
      refine ht_li.comp (fun (x : tFin) => (⟨x.1, hfin_t.mem_toFinset.mp x.2⟩ : t)) ?_
      intro a b h
      exact Subtype.ext (congrArg (fun z : t => z.1) h)
    have hspan' : Submodule.span K (Set.range fun x : tFin => (x.1 : I → K)) = Submodule.span K t := by
      congr 1; ext x; simp [tFin]
    have hfr := finrank_span_eq_card hli'
    rw [hspan', hfin_span, Fintype.card_coe] at hfr
    exact hfr.symm
  let e : Fin A.rank ≃ tFin := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  have hcol : ∀ k : Fin A.rank, ∃ j : J, A.col j = (e k).1 := by
    intro k
    exact ht_sub (hfin_t.mem_toFinset.mp (e k).2)
  let c : Fin A.rank → J := fun k => Classical.choose (hcol k)
  refine ⟨c, ?_⟩
  rw [Matrix.rank_eq_finrank_span_cols]
  have hrange : Set.range (A.submatrix id c).col = t := by
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      have hceq : (A.submatrix id c).col k = A.col (c k) := by ext i; rfl
      rw [hceq, Classical.choose_spec (hcol k)]
      exact hfin_t.mem_toFinset.mp (e k).2
    · intro hx
      let k := e.symm ⟨x, hfin_t.mem_toFinset.mpr hx⟩
      refine ⟨k, ?_⟩
      have hceq : (A.submatrix id c).col k = A.col (c k) := by ext i; rfl
      rw [hceq, Classical.choose_spec (hcol k)]
      simp [k]
  rw [hrange, hfin_span]

private lemma det_ne_zero_of_rank_eq_card {K : Type*} [Field K] {r : ℕ}
    (C : Matrix (Fin r) (Fin r) K) (hr : C.rank = r) : C.det ≠ 0 := by
  have hsurj : Function.Surjective C.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [← Matrix.rank, hr, Module.finrank_fin_fun]
  have hbij : Function.Bijective C.mulVecLin :=
    ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩
  let e : (Fin r → K) ≃ₗ[K] (Fin r → K) := LinearEquiv.ofBijective C.mulVecLin hbij
  let D : Matrix (Fin r) (Fin r) K := LinearMap.toMatrix' e.symm.toLinearMap
  have hCD : D * C = 1 := by
    apply Matrix.toLin'.injective
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec]
    have hD : D.mulVec = e.symm := by
      ext u i
      have := Matrix.toLin'_toMatrix' (e.symm.toLinearMap)
      exact congrFun (LinearMap.congr_fun this u) i
    rw [hD]
    exact e.symm_apply_apply v
  exact Matrix.det_ne_zero_of_left_inverse hCD

private lemma rank_map_le_of_injective {R K F : Type*} [CommRing R] [Field K] [Field F]
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (φ : R →+* K) (ι : R →+* F) (hι : Function.Injective ι) (M : Matrix I J R) :
    (M.map φ).rank ≤ (M.map ι).rank := by
  classical
  set A := M.map φ
  set r := A.rank
  obtain ⟨c, hc⟩ := exists_submatrix_cols_eq_rank A
  set B := (A.submatrix id c)ᵀ
  have hBr : B.rank = r := by rw [Matrix.rank_transpose, hc]
  obtain ⟨row', hrow'⟩ := exists_submatrix_cols_eq_rank B
  let row : Fin r → I := fun k => row' (k.cast hBr.symm)
  let C_K : Matrix (Fin r) (Fin r) K := A.submatrix row c
  have hC_rank : C_K.rank = r := by
    have h1 : (B.submatrix id row').rank = r := by rw [hrow', hBr]
    have h2 : ((B.submatrix id row')ᵀ).rank = r := by rwa [Matrix.rank_transpose]
    have h3 : C_K = ((B.submatrix id row')ᵀ).submatrix (fun k : Fin r => k.cast hBr.symm) id := by
      ext i j; rfl
    rw [h3]
    let e1 : Fin r ≃ Fin B.rank := finCongr hBr.symm
    have h4 := Matrix.rank_submatrix ((B.submatrix id row')ᵀ) e1 (Equiv.refl (Fin r))
    exact h4.trans h2
  have hdetK : C_K.det ≠ 0 := det_ne_zero_of_rank_eq_card C_K hC_rank
  let C_R : Matrix (Fin r) (Fin r) R := M.submatrix row c
  have hCK_map : φ.mapMatrix C_R = C_K := by ext i j; rfl
  have hdetR : C_R.det ≠ 0 := by
    intro h0
    apply hdetK
    rw [← hCK_map, ← φ.map_det, h0, map_zero]
  have hdetF : (ι.mapMatrix C_R).det ≠ 0 := by
    rw [← ι.map_det]
    intro h0
    exact hdetR (hι (h0.trans (map_zero ι).symm))
  have hCF_rank : (C_R.map ι).rank = r := by
    have hdetF' : (C_R.map ι).det ≠ 0 := hdetF
    have := Matrix.rank_of_det_ne_zero hdetF'
    simpa using this
  have hsub_eq : (M.map ι).submatrix row c = C_R.map ι := by ext i j; rfl
  calc r = (C_R.map ι).rank := hCF_rank.symm
    _ = ((M.map ι).submatrix row c).rank := by rw [hsub_eq]
    _ ≤ (M.map ι).rank := Matrix.rank_submatrix_le (M.map ι) row c

/-! ### Part 7: Connecting homogeneous ideal component to Macaulay matrix rank -/

private abbrev RowIdx (n t : ℕ) := {β : Exponent n // β.degree = t}
private abbrev ColIdx (n s : ℕ) (d : Fin s → ℕ) (t : ℕ) :=
  Σ i : Fin s, { _α : {a : Exponent n // a.degree = t - d i} // d i ≤ t}

private noncomputable def macaulayMat {R : Type*} [CommRing R] {n s : ℕ} {d : Fin s → ℕ}
    (g : Fin s → MvPolynomial (Fin n) R) (t : ℕ) :
    Matrix (RowIdx n t) (ColIdx n s d t) R :=
  fun β ⟨i, ⟨α, _⟩⟩ => (MvPolynomial.monomial α.1 1 * g i).coeff β.1

private def homIdealSubmodule {L : Type} [Field L] {n s : ℕ}
    (g : Fin s → MvPolynomial (Fin n) L) (t : ℕ) :
    Submodule L (MvPolynomial (Fin n) L) where
  carrier := {h | h ∈ Ideal.span (Set.range g) ∧ h.IsHomogeneous t}
  add_mem' ha hb := ⟨Ideal.add_mem _ ha.1 hb.1, ha.2.add hb.2⟩
  zero_mem' := ⟨Ideal.zero_mem _, MvPolynomial.isHomogeneous_zero _ _ _⟩
  smul_mem' c _ ha :=
    ⟨by rw [MvPolynomial.smul_eq_C_mul]; exact Ideal.mul_mem_left _ (MvPolynomial.C c) ha.1,
     isHomogeneous_smul' ha.2 c⟩

private lemma finrank_homIdeal_eq_macaulayRank {L : Type} [Field L] {n s : ℕ} {d : Fin s → ℕ}
    (g : Fin s → MvPolynomial (Fin n) L) (hg : ∀ i, (g i).IsHomogeneous (d i)) (t : ℕ) :
    let _ : Fintype (RowIdx n t) := Fintype.ofFinset (expsOfDegFinset n t) (fun _ => mem_expsOfDegFinset)
    let _ : ∀ i : Fin s, Fintype {a : Exponent n // a.degree = t - d i} :=
      fun i => Fintype.ofFinset (expsOfDegFinset n (t - d i)) (fun _ => mem_expsOfDegFinset)
    Module.finrank L (homIdealSubmodule g t) = (macaulayMat (d := d) g t).rank := by
  classical
  intro _ _
  let W := homIdealSubmodule g t
  let φ : W →ₗ[L] (RowIdx n t → L) :=
    { toFun := fun h β => (h : MvPolynomial (Fin n) L).coeff β.1
      map_add' := fun x y => by ext β; simp
      map_smul' := fun c x => by ext β; simp }
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    ext α
    by_cases hdeg : α.degree = t
    · exact congrFun hxy ⟨α, hdeg⟩
    · rw [x.2.2.coeff_eq_zero hdeg, y.2.2.coeff_eq_zero hdeg]
  have hφ_range : LinearMap.range φ = Submodule.span L (Set.range (macaulayMat (d := d) g t).col) := by
    apply le_antisymm
    · rintro v ⟨⟨h, hhI, hhHom⟩, rfl⟩
      obtain ⟨q, hq⟩ := (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin n) L)).mp hhI
      have hdecomp : h = ∑ i : Fin s, (if d i ≤ t then homPart (t - d i) (q i) * g i else 0) := by
        rw [← homPart_eq_self_of_isHomogeneous hhHom, ← hq, homPart_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [homPart_mul_of_isHomogeneous t (d i) (q i) (g i) (hg i)]
      have hvec : φ ⟨h, hhI, hhHom⟩ = ∑ i : Fin s,
          (if hdi : d i ≤ t then
            ∑ α : {a : Exponent n // a.degree = t - d i},
              ((q i).coeff α.1) • (macaulayMat (d := d) g t).col ⟨i, ⟨α, hdi⟩⟩
          else 0) := by
        ext β
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply]
        rw [hdecomp, MvPolynomial.coeff_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with hdi
        · have hhp : homPart (t - d i) (q i) =
              ∑ α : {a : Exponent n // a.degree = t - d i},
                ((q i).coeff α.1) • MvPolynomial.monomial α.1 (1 : L) := by
            ext γ
            rw [coeff_homPart, MvPolynomial.coeff_sum]
            simp only [MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul]
            by_cases hdeg : γ.degree = t - d i
            · rw [if_pos hdeg, Finset.sum_eq_single ⟨γ, hdeg⟩]
              · simp
              · intro α _ hne
                have : α.1 ≠ γ := fun h => hne (Subtype.ext h)
                simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            · rw [if_neg hdeg]
              refine (Finset.sum_eq_zero fun α _ => ?_).symm
              have : α.1 ≠ γ := fun h => hdeg (h ▸ α.2)
              simp [this]
          rw [hhp, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [smul_mul_assoc, MvPolynomial.coeff_smul, Pi.smul_apply]
          rfl
        · simp
      rw [hvec]
      refine Submodule.sum_mem _ fun i _ => ?_
      split_ifs with hdi
      · refine Submodule.sum_mem _ fun α _ => ?_
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, ⟨α, hdi⟩⟩, rfl⟩)
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro v ⟨⟨i, ⟨α, hdi⟩⟩, rfl⟩
      let h := MvPolynomial.monomial α.1 (1 : L) * g i
      have hhI : h ∈ Ideal.span (Set.range g) :=
        Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      have hhHom : h.IsHomogeneous t := by
        have hmon : (MvPolynomial.monomial α.1 (1 : L)).IsHomogeneous (t - d i) :=
          isHomogeneous_monomial_one α.2
        have hmul := hmon.mul (hg i)
        rwa [Nat.sub_add_cancel hdi] at hmul
      exact ⟨⟨h, hhI, hhHom⟩, by ext β; rfl⟩
  rw [Matrix.rank_eq_finrank_span_cols, ← hφ_range]
  exact (LinearEquiv.ofInjective φ hφ_inj).finrank_eq

/-! ### Part 8: Universal Witness Construction & Main Theorem (`H1`) -/

private lemma exists_witness_poly {K : Type} [Field K] {n s : ℕ} {d : Fin s → ℕ}
    (m : MonomialOrder.{0, 0} (Fin n))
    (hm : ∀ a b : Exponent n, m.toSyn a < m.toSyn b ↔ degRevLexLT a b)
    (fUnivR : Fin s → MvPolynomial (Fin n) (MvPolynomial (Parameter n s d) K))
    (G : Finset (Exponent n))
    (hGJ : (↑G : Set (Exponent n)) ⊆
      initialExponents (Ideal.span (Set.range fun i =>
        MvPolynomial.map (algebraMap (MvPolynomial (Parameter n s d) K)
          (FractionRing (MvPolynomial (Parameter n s d) K))) (fUnivR i)))) :
    ∃ P : MvPolynomial (Parameter n s d) K, P ≠ 0 ∧
      ∀ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, MvPolynomial.map (MvPolynomial.eval a) (fUnivR i) = f i) →
        ∀ b ∈ G, b ∈ initialExponents (Ideal.span (Set.range f)) := by
  classical
  let R := MvPolynomial (Parameter n s d) K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hι : Function.Injective ι := IsFractionRing.injective R F
  let fUniv : Fin s → MvPolynomial (Fin n) F := fun i => MvPolynomial.map ι (fUnivR i)
  let IUniv : Ideal (MvPolynomial (Fin n) F) := Ideal.span (Set.range fUniv)
  have hsingle : ∀ b ∈ initialExponents IUniv, ∃ c : R, c ≠ 0 ∧
      ∀ (a : Parameter n s d → K) (f : Fin s → MvPolynomial (Fin n) K),
        MvPolynomial.eval a c ≠ 0 →
        (∀ i, MvPolynomial.map (MvPolynomial.eval a) (fUnivR i) = f i) →
        b ∈ initialExponents (Ideal.span (Set.range f)) := by
    intro b hbI
    obtain ⟨h, hhI, hh0, hle⟩ := (mem_initialExponents_iff m hm IUniv b).mp hbI
    set b' := m.degree h
    obtain ⟨g, hg⟩ := (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin n) F)).mp hhI
    obtain ⟨D, gR, hD, hgR⟩ := clear_denom_poly g
    let hR : MvPolynomial (Fin n) R := ∑ i : Fin s, gR i * fUnivR i
    have hmap : MvPolynomial.map ι hR = MvPolynomial.C (ι D) * h := by
      have h1 : MvPolynomial.map ι hR = ∑ i : Fin s, MvPolynomial.map ι (gR i) * fUniv i := by
        simp only [hR, map_sum, map_mul, fUniv]
      rw [h1]
      have h2 : ∑ i : Fin s, MvPolynomial.map ι (gR i) * fUniv i =
          ∑ i : Fin s, (MvPolynomial.C (ι D) * g i) * fUniv i := by
        refine Finset.sum_congr rfl fun i _ => by rw [hgR i]
      rw [h2]
      have h3 : ∑ i : Fin s, (MvPolynomial.C (ι D) * g i) * fUniv i =
          MvPolynomial.C (ι D) * ∑ i : Fin s, g i * fUniv i := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [h3, hg]
    have hc_ne : hR.coeff b' ≠ 0 := by
      have hcoeff_F : ι (hR.coeff b') = ι D * h.coeff b' := by
        rw [← MvPolynomial.coeff_map, hmap, MvPolynomial.coeff_C_mul]
      have hD_F : ι D ≠ 0 := fun h0 => hD (hι (h0.trans (map_zero ι).symm))
      have hh_b' : h.coeff b' ≠ 0 := MvPolynomial.mem_support_iff.mp (m.degree_mem_support hh0)
      intro h0
      rw [h0, map_zero] at hcoeff_F
      exact mul_ne_zero hD_F hh_b' hcoeff_F.symm
    have hsupp : ∀ c ∈ hR.support, c = b' ∨ degRevLexLT c b' := by
      intro c hc
      have hcoeff_F : ι (hR.coeff c) = ι D * h.coeff c := by
        rw [← MvPolynomial.coeff_map, hmap, MvPolynomial.coeff_C_mul]
      have hc_ne' : hR.coeff c ≠ 0 := MvPolynomial.mem_support_iff.mp hc
      have hc_supp : c ∈ h.support := by
        rw [MvPolynomial.mem_support_iff]
        intro h0
        rw [h0, mul_zero] at hcoeff_F
        exact hc_ne' (hι (hcoeff_F.trans (map_zero ι).symm))
      exact ((isLeading_iff m hm h b').mpr ⟨hh0, rfl⟩).2 c hc_supp
    refine ⟨hR.coeff b', hc_ne, fun a f hca hmap_f => ?_⟩
    let φ : R →+* K := MvPolynomial.eval a
    let h_a : MvPolynomial (Fin n) K := MvPolynomial.map φ hR
    have h_a_I : h_a ∈ Ideal.span (Set.range f) := by
      have hdecomp : h_a = ∑ i : Fin s, MvPolynomial.map φ (gR i) * f i := by
        simp only [h_a, hR, map_sum, map_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        change MvPolynomial.map φ (gR i) * MvPolynomial.map (MvPolynomial.eval a) (fUnivR i) = _
        rw [hmap_f i]
      rw [hdecomp]
      exact (Ideal.mem_span_range_iff_exists_fun (R := MvPolynomial (Fin n) K)).mpr
        ⟨fun i => MvPolynomial.map φ (gR i), rfl⟩
    have hb'_supp : b' ∈ h_a.support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_map]
      exact hca
    have hmax_a : ∀ c ∈ h_a.support, c = b' ∨ degRevLexLT c b' := by
      intro c hc
      have hcR : c ∈ hR.support := by
        rw [MvPolynomial.mem_support_iff] at hc ⊢
        rw [MvPolynomial.coeff_map] at hc
        intro h0; rw [h0, map_zero] at hc; exact hc rfl
      exact hsupp c hcR
    exact ⟨h_a, h_a_I, b', hb'_supp, hmax_a, hle⟩
  induction G using Finset.induction_on with
  | empty =>
    exact ⟨1, one_ne_zero, fun _ _ _ _ _ hb => absurd hb (Finset.notMem_empty _)⟩
  | insert b s hb ih =>
    have hGJ_s : (↑s : Set (Exponent n)) ⊆ initialExponents IUniv :=
      fun x hx => hGJ (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    obtain ⟨P_s, hPs_ne, hPs⟩ := ih hGJ_s
    obtain ⟨c_b, hcb_ne, hcb⟩ := hsingle b (hGJ (Finset.mem_coe.mpr (Finset.mem_insert_self b s)))
    refine ⟨c_b * P_s, mul_ne_zero hcb_ne hPs_ne, fun a f hPa hmap_f x hx => ?_⟩
    rw [map_mul] at hPa
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact hcb a f (left_ne_zero_of_mul hPa) hmap_f
    · exact hPs a f (right_ne_zero_of_mul hPa) hmap_f x hxs


/-! ### Part 9: Two-variable monomial specialization & WRL of the generic initial ideal -/

private noncomputable def exp2 (a b : ℕ) : Exponent 2 :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma exp2_zero (a b : ℕ) : exp2 a b 0 = a := by simp [exp2]
private lemma exp2_one (a b : ℕ) : exp2 a b 1 = b := by simp [exp2]

private lemma exp2_degree (a b : ℕ) : (exp2 a b).degree = a + b := by
  rw [degree_eq_sum_univ, Fin.sum_univ_two]
  simp [exp2]

private lemma exp2_add (a b c d : ℕ) : exp2 a b + exp2 c d = exp2 (a + c) (b + d) := by
  ext i; fin_cases i <;> simp [exp2]

private lemma eq_exp2 (α : Exponent 2) : α = exp2 (α 0) (α 1) := by
  ext i; fin_cases i <;> simp [exp2]

private lemma degRevLexLT_fin2_iff {α β : Exponent 2} (hdeg : α.degree = β.degree) :
    degRevLexLT α β ↔ β 1 < α 1 := by
  unfold degRevLexLT
  simp only [hdeg, lt_self_iff_false, false_or, true_and]
  constructor
  · rintro ⟨i, hi, htail⟩
    fin_cases i
    · have h1 := htail 1 (by decide)
      rw [degree_eq_sum_univ, degree_eq_sum_univ, Fin.sum_univ_two, Fin.sum_univ_two] at hdeg
      dsimp at hi h1 hdeg
      omega
    · exact hi
  · intro h1
    refine ⟨1, h1, fun j hj => absurd hj (not_lt.mpr (Fin.le_last j))⟩

private noncomputable def equivExpsOfDegTwo (m : ℕ) :
    Fin (m + 1) ≃ {a : Exponent 2 // a.degree = m} where
  toFun k := ⟨exp2 (m - k.1) k.1, by rw [exp2_degree]; omega⟩
  invFun a := ⟨a.1 1, by
    have h := a.2
    rw [degree_eq_sum_univ, Fin.sum_univ_two] at h
    omega⟩
  left_inv k := by ext; simp [exp2]
  right_inv a := by
    apply Subtype.ext
    ext i
    have h := a.2
    rw [degree_eq_sum_univ, Fin.sum_univ_two] at h
    fin_cases i
    · simp [exp2]; omega
    · simp [exp2]

private lemma exists_prefix_interval :
    ∀ {s : ℕ} (w : Fin s → ℕ) {k : ℕ}, k < ∑ i : Fin s, w i →
      ∃ i : Fin s,
        (∑ j ∈ Finset.univ.filter (· < i), w j) ≤ k ∧
        k < (∑ j ∈ Finset.univ.filter (· < i), w j) + w i := by
  intro s
  induction s with
  | zero => intro w k hk; simp at hk
  | succ s ih =>
    intro w k hk
    rw [Fin.sum_univ_castSucc] at hk
    by_cases hlt : k < ∑ i : Fin s, w i.castSucc
    · obtain ⟨i, hi1, hi2⟩ := ih (fun j => w j.castSucc) hlt
      refine ⟨i.castSucc, ?_, ?_⟩
      · have hsum_eq : ∑ j ∈ Finset.univ.filter (· < i.castSucc), w j =
            ∑ j ∈ Finset.univ.filter (· < i), w j.castSucc := by
          have himg : Finset.univ.filter (· < i.castSucc) =
              (Finset.univ.filter (· < i)).image Fin.castSucc := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx
              have hxlt : x.1 < s := by
                have h1 : x.1 < i.1 := hx
                have h2 : i.1 < s := i.2
                omega
              refine ⟨⟨x.1, hxlt⟩, hx, ?_⟩
              ext; rfl
            · rintro ⟨y, hy, rfl⟩; exact hy
          rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        rw [hsum_eq]; exact hi1
      · have hsum_eq : ∑ j ∈ Finset.univ.filter (· < i.castSucc), w j =
            ∑ j ∈ Finset.univ.filter (· < i), w j.castSucc := by
          have himg : Finset.univ.filter (· < i.castSucc) =
              (Finset.univ.filter (· < i)).image Fin.castSucc := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx
              have hxlt : x.1 < s := by
                have h1 : x.1 < i.1 := hx
                have h2 : i.1 < s := i.2
                omega
              refine ⟨⟨x.1, hxlt⟩, hx, ?_⟩
              ext; rfl
            · rintro ⟨y, hy, rfl⟩; exact hy
          rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        rw [hsum_eq]; exact hi2
    · refine ⟨Fin.last s, ?_, ?_⟩
      · have hsum_eq : ∑ j ∈ Finset.univ.filter (· < Fin.last s), w j =
            ∑ j : Fin s, w j.castSucc := by
          have himg : Finset.univ.filter (· < Fin.last s) =
              Finset.univ.image Fin.castSucc := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx
              refine ⟨⟨x.1, hx⟩, by ext; rfl⟩
            · rintro ⟨y, rfl⟩; exact y.2
          rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        rw [hsum_eq]; omega
      · have hsum_eq : ∑ j ∈ Finset.univ.filter (· < Fin.last s), w j =
            ∑ j : Fin s, w j.castSucc := by
          have himg : Finset.univ.filter (· < Fin.last s) =
              Finset.univ.image Fin.castSucc := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · intro hx
              refine ⟨⟨x.1, hx⟩, by ext; rfl⟩
            · rintro ⟨y, rfl⟩; exact y.2
          rw [himg, Finset.sum_image (fun _ _ _ _ h => Fin.castSucc_inj.mp h)]
        rw [hsum_eq]; exact hk

private lemma wrl_generic_fin2 {K : Type} [Field K] {s : ℕ} (d : Fin s → ℕ) :
    let R := MvPolynomial (Parameter 2 s d) K
    let F := FractionRing R
    let ι : R →+* F := algebraMap R F
    let _ : ∀ i : Fin s, Fintype {a : Exponent 2 // a.degree = d i} :=
      fun i => Fintype.ofFinset (expsOfDegFinset 2 (d i)) (fun _ => mem_expsOfDegFinset)
    let fUnivR : Fin s → MvPolynomial (Fin 2) R := fun i =>
      ∑ α : {a : Exponent 2 // a.degree = d i},
        MvPolynomial.monomial α.1 (MvPolynomial.X (⟨i, α⟩ : Parameter 2 s d))
    let fUniv : Fin s → MvPolynomial (Fin 2) F := fun i => MvPolynomial.map ι (fUnivR i)
    WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range fUniv))) := by
  classical
  intro R F ι _ fUnivR fUniv
  have hι : Function.Injective ι := IsFractionRing.injective R F
  obtain ⟨m, hm⟩ := exists_monomialOrder 2
  have hfUnivR_coeff : ∀ (i : Fin s) (β : Exponent 2),
      (fUnivR i).coeff β =
        if h : β.degree = d i then MvPolynomial.X (⟨i, ⟨β, h⟩⟩ : Parameter 2 s d) else 0 := by
    intro i β
    simp only [fUnivR, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hdeg : β.degree = d i
    · rw [dif_pos hdeg, Finset.sum_eq_single ⟨β, hdeg⟩]
      · simp
      · intro α _ hne
        have : α.1 ≠ β := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hdeg]
      refine Finset.sum_eq_zero fun α _ => ?_
      have : α.1 ≠ β := fun h => hdeg (h ▸ α.2)
      simp [this]
  have hfUniv_hom : ∀ i : Fin s, (fUniv i).IsHomogeneous (d i) := by
    intro i β hβ
    rw [weight_one_eq_degree]
    by_contra hne
    rw [MvPolynomial.coeff_map, hfUnivR_coeff, dif_neg hne, map_zero] at hβ
    exact hβ rfl
  let IUniv : Ideal (MvPolynomial (Fin 2) F) := Ideal.span (Set.range fUniv)
  let J : Set (Exponent 2) := initialExponents IUniv
  -- For EVERY degree t, J_t = {exp2 (t - k) k | k < r_t}
  have hdeg_slice : ∀ t : ℕ,
      let r := min (t + 1) (∑ i : Fin s, if d i ≤ t then t - d i + 1 else 0)
      ∀ β : Exponent 2, β.degree = t → (β ∈ J ↔ β 1 < r) := by
    intro t r
    let _ : Fintype (RowIdx 2 t) :=
      Fintype.ofFinset (expsOfDegFinset 2 t) (fun _ => mem_expsOfDegFinset)
    let _ : ∀ i : Fin s, Fintype {a : Exponent 2 // a.degree = t - d i} :=
      fun i => Fintype.ofFinset (expsOfDegFinset 2 (t - d i)) (fun _ => mem_expsOfDegFinset)
    let w : Fin s → ℕ := fun i => if d i ≤ t then t - d i + 1 else 0
    have hr_le_t1 : r ≤ t + 1 := min_le_left _ _
    have hr_le_sum : r ≤ ∑ i : Fin s, w i := min_le_right _ _
    -- Step A: (macaulayMat fUniv t).rank ≤ r
    have hrank_ub : (macaulayMat (d := d) fUniv t).rank ≤ r := by
      refine le_min ?_ ?_
      · have h1 := Matrix.rank_le_card_height (macaulayMat (d := d) fUniv t)
        have hcard : Fintype.card (RowIdx 2 t) = t + 1 := by
          rw [← Fintype.card_fin (t + 1)]
          exact Fintype.card_congr (equivExpsOfDegTwo t).symm
        omega
      · have h1 : (macaulayMat (d := d) fUniv t).rank ≤ Fintype.card (ColIdx 2 s d t) := by
          rw [← Matrix.rank_transpose]
          exact Matrix.rank_le_card_height (macaulayMat (d := d) fUniv t)ᵀ
        have hcard : Fintype.card (ColIdx 2 s d t) = ∑ i : Fin s, w i := by
          rw [Fintype.card_sigma]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w]
          by_cases hdi : d i ≤ t
          · rw [if_pos hdi]
            have heq : Fintype.card { _α : {a : Exponent 2 // a.degree = t - d i} // d i ≤ t } =
                Fintype.card {a : Exponent 2 // a.degree = t - d i} :=
              Fintype.card_congr
                { toFun := fun x => x.1
                  invFun := fun y => ⟨y, hdi⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [heq, ← Fintype.card_fin (t - d i + 1)]
            exact Fintype.card_congr (equivExpsOfDegTwo (t - d i)).symm
          · rw [if_neg hdi]
            exact Fintype.card_eq_zero_iff.mpr ⟨fun x => hdi x.2⟩
        exact h1.trans hcard.le
    -- Step B: Construct pure-monomial specialization f_t over K whose top-r-row Macaulay matrix has rank r
    let B : Fin s → ℕ := fun i => ∑ j ∈ Finset.univ.filter (· < i), w j
    let f_t : Fin s → MvPolynomial (Fin 2) K := fun i =>
      if d i ≤ t then
        if B i ≤ d i then MvPolynomial.monomial (exp2 (d i - B i) (B i)) (1 : K)
        else MvPolynomial.monomial (exp2 0 (d i)) (1 : K)
      else 0
    have hft_hom : ∀ i : Fin s, (f_t i).IsHomogeneous (d i) := by
      intro i
      dsimp only [f_t]
      split_ifs with hdi hBi
      · exact isHomogeneous_monomial_one (by rw [exp2_degree]; omega)
      · exact isHomogeneous_monomial_one (by rw [exp2_degree]; omega)
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    let a_t : Parameter 2 s d → K := fun z => (f_t z.1).coeff z.2.val
    let φ_t : R →+* K := MvPolynomial.eval a_t
    have hmap_ft : ∀ i : Fin s, MvPolynomial.map φ_t (fUnivR i) = f_t i := by
      intro i
      ext β
      rw [MvPolynomial.coeff_map, hfUnivR_coeff]
      split_ifs with hdeg
      · change (MvPolynomial.eval a_t) (MvPolynomial.X ⟨i, ⟨β, hdeg⟩⟩) = (f_t i).coeff β
        rw [MvPolynomial.eval_X]
      · rw [map_zero, (hft_hom i).coeff_eq_zero hdeg]
    let topEmb : Fin r → RowIdx 2 t := fun k => ⟨exp2 (t - k.1) k.1, by rw [exp2_degree]; omega⟩
    let M_top_R : Matrix (Fin r) (ColIdx 2 s d t) R :=
      (macaulayMat (d := d) fUnivR t).submatrix topEmb id
    have hM_top_K : M_top_R.map φ_t = (macaulayMat (d := d) f_t t).submatrix topEmb id := by
      ext k ⟨i, ⟨α, hdi⟩⟩
      simp only [Matrix.map_apply, M_top_R, Matrix.submatrix_apply, macaulayMat, id_eq]
      rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one, hmap_ft]
    have hM_top_F : M_top_R.map ι = (macaulayMat (d := d) fUniv t).submatrix topEmb id := by
      ext k ⟨i, ⟨α, hdi⟩⟩
      simp only [Matrix.map_apply, M_top_R, Matrix.submatrix_apply, macaulayMat, id_eq]
      rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one]
    -- Every standard basis vector Pi.single k 1 is a column of M_top_K
    have hcol_hit : ∀ k : Fin r, ∃ col : ColIdx 2 s d t,
        ((macaulayMat (d := d) f_t t).submatrix topEmb id).col col = Pi.single k (1 : K) := by
      intro k
      have hk_sum : k.1 < ∑ i : Fin s, w i := lt_of_lt_of_le k.2 hr_le_sum
      obtain ⟨i, hi1, hi2⟩ := exists_prefix_interval w hk_sum
      have hdi : d i ≤ t := by
        by_contra hgt
        have hwi0 : w i = 0 := if_neg hgt
        omega
      have hwi : w i = t - d i + 1 := if_pos hdi
      have hBi_eq : B i = ∑ j ∈ Finset.univ.filter (· < i), w j := rfl
      have hkt : k.1 < t + 1 := lt_of_lt_of_le k.2 hr_le_t1
      by_cases hBi : B i ≤ d i
      · let u := k.1 - B i
        have hu_le : u ≤ t - d i := by omega
        let α : {a : Exponent 2 // a.degree = t - d i} :=
          ⟨exp2 (t - d i - u) u, by rw [exp2_degree]; omega⟩
        refine ⟨⟨i, ⟨α, hdi⟩⟩, ?_⟩
        ext j
        simp only [Matrix.col_apply, Matrix.submatrix_apply, macaulayMat, id_eq, f_t,
          if_pos hdi, if_pos hBi, MvPolynomial.monomial_mul, one_mul, α, exp2_add, topEmb]
        have hadd : exp2 (t - d i - u + (d i - B i)) (u + B i) = exp2 (t - k.1) k.1 := by
          have h1 : t - d i - u + (d i - B i) = t - k.1 := by omega
          have h2 : u + B i = k.1 := by omega
          rw [h1, h2]
        rw [hadd, MvPolynomial.coeff_monomial, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : exp2 (t - k.1) k.1 ≠ exp2 (t - j.1) j.1 := by
            intro heq
            have h1 := congrArg (fun x : Exponent 2 => x 1) heq
            simp only [exp2_one] at h1
            exact hjk (Fin.ext h1.symm)
          rw [if_neg hne, if_neg hjk]
      · let u := k.1 - d i
        have hdi_lt : d i < B i := by omega
        have hk_le_t : k.1 ≤ t := by omega
        let α : {a : Exponent 2 // a.degree = t - d i} :=
          ⟨exp2 (t - k.1) u, by rw [exp2_degree]; omega⟩
        refine ⟨⟨i, ⟨α, hdi⟩⟩, ?_⟩
        ext j
        simp only [Matrix.col_apply, Matrix.submatrix_apply, macaulayMat, id_eq, f_t,
          if_pos hdi, if_neg hBi, MvPolynomial.monomial_mul, one_mul, α, exp2_add, topEmb]
        have hadd : exp2 (t - k.1 + 0) (u + d i) = exp2 (t - k.1) k.1 := by
          have h1 : t - k.1 + 0 = t - k.1 := by omega
          have h2 : u + d i = k.1 := by omega
          rw [h1, h2]
        rw [hadd, MvPolynomial.coeff_monomial, Pi.single_apply]
        by_cases hjk : j = k
        · subst hjk; simp
        · have hne : exp2 (t - k.1) k.1 ≠ exp2 (t - j.1) j.1 := by
            intro heq
            have h1 := congrArg (fun x : Exponent 2 => x 1) heq
            simp only [exp2_one] at h1
            exact hjk (Fin.ext h1.symm)
          rw [if_neg hne, if_neg hjk]
    have hrank_top_K : ((macaulayMat (d := d) f_t t).submatrix topEmb id).rank = r := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have htop : Submodule.span K (Set.range ((macaulayMat (d := d) f_t t).submatrix topEmb id).col) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have hv : v = ∑ k : Fin r, v k • Pi.single k (1 : K) := by
          ext j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
          rw [Finset.sum_eq_single j]
          · simp
          · intro k _ hne; simp [hne.symm]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [hv]
        refine Submodule.sum_mem _ fun k _ => ?_
        obtain ⟨col, hcol⟩ := hcol_hit k
        rw [← hcol]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨col, rfl⟩)
      rw [htop, finrank_top, Module.finrank_fin_fun]
    have hrank_top_F : ((macaulayMat (d := d) fUniv t).submatrix topEmb id).rank = r := by
      have hle1 : r ≤ ((macaulayMat (d := d) fUniv t).submatrix topEmb id).rank :=
        calc r = ((macaulayMat (d := d) f_t t).submatrix topEmb id).rank := hrank_top_K.symm
          _ = (M_top_R.map φ_t).rank := by rw [hM_top_K]
          _ ≤ (M_top_R.map ι).rank := rank_map_le_of_injective φ_t ι hι M_top_R
          _ = ((macaulayMat (d := d) fUniv t).submatrix topEmb id).rank := by rw [hM_top_F]
      have hle2 : ((macaulayMat (d := d) fUniv t).submatrix topEmb id).rank ≤ r := by
        have := Matrix.rank_le_card_height ((macaulayMat (d := d) fUniv t).submatrix topEmb id)
        simpa using this
      omega
    -- Step C: Projection proj : (IUniv)_t → (Fin r → F) is surjective
    let proj : homIdealSubmodule fUniv t →ₗ[F] (Fin r → F) :=
      { toFun := fun h k => (h : MvPolynomial (Fin 2) F).coeff (topEmb k).1
        map_add' := fun x y => by ext k; simp
        map_smul' := fun c x => by ext k; simp }
    have hproj_surj : Function.Surjective proj := by
      rw [← LinearMap.range_eq_top]
      refine Submodule.eq_top_of_finrank_eq ?_
      have hsub : Submodule.span F
          (Set.range ((macaulayMat (d := d) fUniv t).submatrix topEmb id).col) ≤
          LinearMap.range proj := by
        rw [Submodule.span_le]
        rintro v ⟨⟨i, ⟨α, hdi⟩⟩, rfl⟩
        let h := MvPolynomial.monomial α.1 (1 : F) * fUniv i
        have hhI : h ∈ Ideal.span (Set.range fUniv) :=
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
        have hhHom : h.IsHomogeneous t := by
          have hmon : (MvPolynomial.monomial α.1 (1 : F)).IsHomogeneous (t - d i) :=
            isHomogeneous_monomial_one α.2
          have hmul := hmon.mul (hfUniv_hom i)
          rwa [Nat.sub_add_cancel hdi] at hmul
        exact ⟨⟨h, hhI, hhHom⟩, by ext k; rfl⟩
      have hle1 : r ≤ Module.finrank F (LinearMap.range proj) :=
        calc r = ((macaulayMat (d := d) fUniv t).submatrix topEmb id).rank := hrank_top_F.symm
          _ = Module.finrank F (Submodule.span F
              (Set.range ((macaulayMat (d := d) fUniv t).submatrix topEmb id).col)) :=
            Matrix.rank_eq_finrank_span_cols _
          _ ≤ Module.finrank F (LinearMap.range proj) := Submodule.finrank_mono hsub
      have hle2 : Module.finrank F (LinearMap.range proj) ≤ r := by
        have := Submodule.finrank_le (LinearMap.range proj)
        rwa [Module.finrank_fin_fun] at this
      rw [Module.finrank_fin_fun]
      omega
    -- Step D: For every k < r, exp2 (t - k) k ∈ J
    let TopFin : Finset (Exponent 2) := Finset.univ.image (fun k : Fin r => (topEmb k).1)
    let S_J : Finset (Exponent 2) := (expsOfDegFinset 2 t).filter (fun b => b ∈ J)
    have hTop_sub : TopFin ⊆ S_J := by
      intro β hβ
      rcases Finset.mem_image.mp hβ with ⟨k, _, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨mem_expsOfDegFinset.mpr (topEmb k).2, ?_⟩
      obtain ⟨⟨h, hhI, hhHom⟩, hproj⟩ := hproj_surj (Pi.single k (1 : F))
      have hcoeff_k : h.coeff (topEmb k).1 = 1 := by
        have := congrFun hproj k
        simpa [proj] using this
      have hk_supp : (topEmb k).1 ∈ h.support := by
        rw [MvPolynomial.mem_support_iff, hcoeff_k]; exact one_ne_zero
      have hmax : ∀ c ∈ h.support, c = (topEmb k).1 ∨ degRevLexLT c (topEmb k).1 := by
        intro c hc
        have hcdeg : c.degree = t := by
          rw [← weight_one_eq_degree]; exact hhHom (MvPolynomial.mem_support_iff.mp hc)
        have hlt_or : c 1 = k.1 ∨ k.1 < c 1 ∨ c 1 < k.1 := by omega
        rcases hlt_or with h1 | h1 | h1
        · left
          have h0 : c 0 = t - k.1 := by
            rw [degree_eq_sum_univ, Fin.sum_univ_two] at hcdeg
            omega
          conv_lhs => rw [eq_exp2 c]
          rw [h0, h1]
        · right
          exact (degRevLexLT_fin2_iff (hcdeg.trans (topEmb k).2.symm)).mpr (by simpa [topEmb, exp2] using h1)
        · exfalso
          let j : Fin r := ⟨c 1, lt_trans h1 k.2⟩
          have hj1 : j.1 = c 1 := rfl
          have hc_eq : c = (topEmb j).1 := by
            have h0 : c 0 = t - j.1 := by
              rw [degree_eq_sum_univ, Fin.sum_univ_two] at hcdeg
              omega
            conv_lhs => rw [eq_exp2 c]
            rw [h0, ← hj1]
          have hcj : h.coeff (topEmb j).1 = 0 := by
            have := congrFun hproj j
            have hne : j ≠ k := fun heq => by
              have : j.1 = k.1 := congrArg Fin.val heq
              omega
            simpa [proj, Pi.single_apply, hne] using this
          rw [← hc_eq] at hcj
          exact MvPolynomial.mem_support_iff.mp hc hcj
      exact ⟨h, hhI, (topEmb k).1, hk_supp, hmax, le_rfl⟩
    have hTop_card : TopFin.card = r := by
      rw [Finset.card_image_of_injective]
      · simp
      · intro a b hab
        have h1 := congrArg (fun x : Exponent 2 => x 1) hab
        simp only [topEmb, exp2_one] at h1
        exact Fin.ext h1
    have hSJ_card : S_J.card ≤ r := by
      have h1 := finrank_eq_card_leading_exponents m (homIdealSubmodule fUniv t) (fun _ h => h.2)
      have h2 := finrank_homIdeal_eq_macaulayRank fUniv hfUniv_hom t
      have hfeq : S_J = (expsOfDegFinset 2 t).filter
          (fun b => ∃ h ∈ homIdealSubmodule fUniv t, h ≠ 0 ∧ m.degree h = b) := by
        ext b
        simp only [S_J, Finset.mem_filter]
        constructor
        · intro ⟨hbdeg, hbmem⟩
          refine ⟨hbdeg, ?_⟩
          obtain ⟨h, hhI, hhHom, hh0, hdeg⟩ :=
            (mem_initialExponents_iff_exists_hom m hm hfUniv_hom (mem_expsOfDegFinset.mp hbdeg)).mp hbmem
          exact ⟨h, ⟨hhI, hhHom⟩, hh0, hdeg⟩
        · intro ⟨hbdeg, h, ⟨hhI, hhHom⟩, hh0, hdeg⟩
          exact ⟨hbdeg, (mem_initialExponents_iff_exists_hom m hm hfUniv_hom (mem_expsOfDegFinset.mp hbdeg)).mpr
            ⟨h, hhI, hhHom, hh0, hdeg⟩⟩
      rw [hfeq, ← h1, h2]
      exact hrank_ub
    have hSeq : TopFin = S_J := Finset.eq_of_subset_of_card_le hTop_sub (by omega)
    intro β hβdeg
    constructor
    · intro hβJ
      have hmem : β ∈ TopFin := by
        rw [hSeq]; exact Finset.mem_filter.mpr ⟨mem_expsOfDegFinset.mpr hβdeg, hβJ⟩
      rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
      simp only [topEmb, exp2_one]; exact k.2
    · intro hlt
      have hβeq : β = (topEmb ⟨β 1, hlt⟩).1 := by
        have h0 : β 0 = t - β 1 := by
          rw [degree_eq_sum_univ, Fin.sum_univ_two] at hβdeg
          omega
        conv_lhs => rw [eq_exp2 β]
        rw [h0]
      have hmem : β ∈ S_J := by
        rw [← hSeq, hβeq]
        exact Finset.mem_image.mpr ⟨⟨β 1, hlt⟩, Finset.mem_univ _, rfl⟩
      exact (Finset.mem_filter.mp hmem).2
  -- Conclude WeaklyReverseLexicographic J immediately from hdeg_slice!
  intro a ha _ b hab hlt
  have h1 : b 1 < a 1 := (degRevLexLT_fin2_iff hab).mp hlt
  have ha_lt := (hdeg_slice a.degree a rfl).mp ha
  exact (hdeg_slice a.degree b hab.symm).mpr (lt_trans h1 ha_lt)

private lemma H1_const_fin2 {K : Type} [Field K] {s : ℕ} (d : Fin s → ℕ) :
    ∃ P : MvPolynomial (Parameter 2 s d) K, P ≠ 0 ∧
      ∀ (a : Parameter 2 s d → K) (f : Fin s → MvPolynomial (Fin 2) K),
        MvPolynomial.eval a P ≠ 0 →
        (∀ i, (f i).IsHomogeneous (d i)) →
        (∀ z : Parameter 2 s d, (f z.1).coeff z.2.val = a z) →
        WeaklyReverseLexicographic (initialExponents (Ideal.span (Set.range f))) := by
  classical
  let R := MvPolynomial (Parameter 2 s d) K
  let F := FractionRing R
  let ι : R →+* F := algebraMap R F
  have hι : Function.Injective ι := IsFractionRing.injective R F
  obtain ⟨m, hm⟩ := exists_monomialOrder 2
  let _ : ∀ i : Fin s, Fintype {a : Exponent 2 // a.degree = d i} :=
    fun i => Fintype.ofFinset (expsOfDegFinset 2 (d i)) (fun _ => mem_expsOfDegFinset)
  let fUnivR : Fin s → MvPolynomial (Fin 2) R := fun i =>
    ∑ α : {a : Exponent 2 // a.degree = d i},
      MvPolynomial.monomial α.1 (MvPolynomial.X (⟨i, α⟩ : Parameter 2 s d))
  let fUniv : Fin s → MvPolynomial (Fin 2) F := fun i => MvPolynomial.map ι (fUnivR i)
  have hfUnivR_coeff : ∀ (i : Fin s) (β : Exponent 2),
      (fUnivR i).coeff β =
        if h : β.degree = d i then MvPolynomial.X (⟨i, ⟨β, h⟩⟩ : Parameter 2 s d) else 0 := by
    intro i β
    simp only [fUnivR, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hdeg : β.degree = d i
    · rw [dif_pos hdeg, Finset.sum_eq_single ⟨β, hdeg⟩]
      · simp
      · intro α _ hne
        have : α.1 ≠ β := fun h => hne (Subtype.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [dif_neg hdeg]
      refine Finset.sum_eq_zero fun α _ => ?_
      have : α.1 ≠ β := fun h => hdeg (h ▸ α.2)
      simp [this]
  have hfUniv_hom : ∀ i : Fin s, (fUniv i).IsHomogeneous (d i) := by
    intro i β hβ
    rw [weight_one_eq_degree]
    by_contra hne
    rw [MvPolynomial.coeff_map, hfUnivR_coeff, dif_neg hne, map_zero] at hβ
    exact hβ rfl
  let IUniv : Ideal (MvPolynomial (Fin 2) F) := Ideal.span (Set.range fUniv)
  let J : Set (Exponent 2) := initialExponents IUniv
  have hwrlJ : WeaklyReverseLexicographic J := wrl_generic_fin2 d
  obtain ⟨G, hGJ, hGcov⟩ := exists_finset_le_of_set J
  obtain ⟨P, hP_ne, hP_G⟩ := exists_witness_poly m hm fUnivR G hGJ
  refine ⟨P, hP_ne, ?_⟩
  intro a f hPa hf_hom hf_coeff
  let φ : R →+* K := MvPolynomial.eval a
  have hmap_f : ∀ i : Fin s, MvPolynomial.map φ (fUnivR i) = f i := by
    intro i
    ext β
    rw [MvPolynomial.coeff_map, hfUnivR_coeff]
    split_ifs with hdeg
    · change (MvPolynomial.eval a) (MvPolynomial.X ⟨i, ⟨β, hdeg⟩⟩) = (f i).coeff β
      rw [MvPolynomial.eval_X]
      exact (hf_coeff ⟨i, ⟨β, hdeg⟩⟩).symm
    · rw [map_zero, (hf_hom i).coeff_eq_zero hdeg]
  have hsub : J ⊆ initialExponents (Ideal.span (Set.range f)) := by
    intro x hxJ
    obtain ⟨b, hbG, hbx⟩ := hGcov x hxJ
    exact initialExponents_upward _ (hP_G a f hPa hmap_f b hbG) hbx
  have heq : initialExponents (Ideal.span (Set.range f)) = J := by
    ext μ
    refine ⟨fun hμ => ?_, fun hμ => hsub hμ⟩
    set t := μ.degree
    let _ : Fintype (RowIdx 2 t) :=
      Fintype.ofFinset (expsOfDegFinset 2 t) (fun _ => mem_expsOfDegFinset)
    let _ : ∀ i : Fin s, Fintype {a : Exponent 2 // a.degree = t - d i} :=
      fun i => Fintype.ofFinset (expsOfDegFinset 2 (t - d i)) (fun _ => mem_expsOfDegFinset)
    let S_a : Finset (Exponent 2) :=
      (expsOfDegFinset 2 t).filter (fun b => b ∈ initialExponents (Ideal.span (Set.range f)))
    let S_J : Finset (Exponent 2) :=
      (expsOfDegFinset 2 t).filter (fun b => b ∈ J)
    have hS_sub : S_J ⊆ S_a := fun b hb => by
      rw [Finset.mem_filter] at hb ⊢
      exact ⟨hb.1, hsub hb.2⟩
    have hSa_card : S_a.card = (macaulayMat (d := d) f t).rank := by
      have h1 := finrank_eq_card_leading_exponents m (homIdealSubmodule f t) (fun _ h => h.2)
      have h2 := finrank_homIdeal_eq_macaulayRank f hf_hom t
      have hfeq : S_a = (expsOfDegFinset 2 t).filter
          (fun b => ∃ h ∈ homIdealSubmodule f t, h ≠ 0 ∧ m.degree h = b) := by
        ext b
        simp only [S_a, Finset.mem_filter]
        constructor
        · intro ⟨hbdeg, hbmem⟩
          refine ⟨hbdeg, ?_⟩
          obtain ⟨h, hhI, hhHom, hh0, hdeg⟩ :=
            (mem_initialExponents_iff_exists_hom m hm hf_hom (mem_expsOfDegFinset.mp hbdeg)).mp hbmem
          exact ⟨h, ⟨hhI, hhHom⟩, hh0, hdeg⟩
        · intro ⟨hbdeg, h, ⟨hhI, hhHom⟩, hh0, hdeg⟩
          exact ⟨hbdeg, (mem_initialExponents_iff_exists_hom m hm hf_hom (mem_expsOfDegFinset.mp hbdeg)).mpr
            ⟨h, hhI, hhHom, hh0, hdeg⟩⟩
      rw [hfeq, ← h1]
      exact h2
    have hSJ_card : S_J.card = (macaulayMat (d := d) fUniv t).rank := by
      have h1 := finrank_eq_card_leading_exponents m (homIdealSubmodule fUniv t) (fun _ h => h.2)
      have h2 := finrank_homIdeal_eq_macaulayRank fUniv hfUniv_hom t
      have hfeq : S_J = (expsOfDegFinset 2 t).filter
          (fun b => ∃ h ∈ homIdealSubmodule fUniv t, h ≠ 0 ∧ m.degree h = b) := by
        ext b
        simp only [S_J, Finset.mem_filter]
        constructor
        · intro ⟨hbdeg, hbmem⟩
          refine ⟨hbdeg, ?_⟩
          obtain ⟨h, hhI, hhHom, hh0, hdeg⟩ :=
            (mem_initialExponents_iff_exists_hom m hm hfUniv_hom (mem_expsOfDegFinset.mp hbdeg)).mp hbmem
          exact ⟨h, ⟨hhI, hhHom⟩, hh0, hdeg⟩
        · intro ⟨hbdeg, h, ⟨hhI, hhHom⟩, hh0, hdeg⟩
          exact ⟨hbdeg, (mem_initialExponents_iff_exists_hom m hm hfUniv_hom (mem_expsOfDegFinset.mp hbdeg)).mpr
            ⟨h, hhI, hhHom, hh0, hdeg⟩⟩
      rw [hfeq, ← h1]
      exact h2
    have hmat_a : (macaulayMat (d := d) fUnivR t).map φ = macaulayMat (d := d) f t := by
      ext β ⟨i, ⟨α, hdi⟩⟩
      simp only [Matrix.map_apply, macaulayMat]
      rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one, hmap_f]
    have hmat_F : (macaulayMat (d := d) fUnivR t).map ι = macaulayMat (d := d) fUniv t := by
      ext β ⟨i, ⟨α, hdi⟩⟩
      simp only [Matrix.map_apply, macaulayMat]
      rw [← MvPolynomial.coeff_map, map_mul, MvPolynomial.map_monomial, map_one]
    have hrank_le : S_a.card ≤ S_J.card := by
      rw [hSa_card, hSJ_card, ← hmat_a, ← hmat_F]
      exact rank_map_le_of_injective φ ι hι (macaulayMat (d := d) fUnivR t)
    have hSeq : S_J = S_a := Finset.eq_of_subset_of_card_le hS_sub hrank_le
    have hμ_in : μ ∈ S_a := Finset.mem_filter.mpr ⟨mem_expsOfDegFinset.mpr rfl, hμ⟩
    rw [← hSeq] at hμ_in
    exact (Finset.mem_filter.mp hμ_in).2
  rw [heq]
  exact hwrlJ

theorem H2_proved : OMA.R_arxiv_2501_17383_R1.H2 := by
  intro K _ _ s _ d _ _
  exact dense_of_exists d (H1_const_fin2 d)

end OMA_arxiv_2501_17383_R1_H2

theorem OMA.solution : OMA.R_arxiv_2501_17383_R1.H2 :=
  OMA_arxiv_2501_17383_R1_H2.H2_proved
