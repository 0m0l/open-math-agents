import OMAReductions.R_mo_511288_R1

-- Step mo-511288.R1.H1: hypothesis H1 of reduction mo-511288.R1
-- Credit: @Stewasev

namespace OMA.P_mo_511288_R1_H1

open MvPolynomial OMA.S_mo_511288

private noncomputable def delta5 : MvPolynomial (Fin 5) ℤ :=
  ∏ i : Fin 5, ∏ j ∈ Finset.univ.filter (fun j : Fin 5 => i < j), (X i - X j)

private noncomputable def powerSum5 (k : ℕ) : MvPolynomial (Fin 5) ℤ :=
  ∑ i : Fin 5, X i ^ k

private def deltaCoeff (e : Fin 5 → ℕ) : ℤ :=
  if e 0 < 5 ∧ e 1 < 5 ∧ e 2 < 5 ∧ e 3 < 5 ∧ e 4 < 5 then
    (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, ((e j : ℤ) - (e i : ℤ))) / 288
  else 0

private lemma deltaCoeff_perm (σ : Equiv.Perm (Fin 5)) :
    deltaCoeff (fun i => (σ i).val) = (Equiv.Perm.sign σ : ℤ) := by
  have hlt : (σ 0).val < 5 ∧ (σ 1).val < 5 ∧ (σ 2).val < 5 ∧ (σ 3).val < 5 ∧ (σ 4).val < 5 :=
    ⟨(σ 0).2, (σ 1).2, (σ 2).2, (σ 3).2, (σ 4).2⟩
  unfold deltaCoeff
  rw [if_pos hlt]
  have hdet1 : (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, (((σ j).val : ℤ) - ((σ i).val : ℤ))) =
      (Matrix.vandermonde (fun i : Fin 5 => ((σ i).val : ℤ))).det := by
    rw [Matrix.det_vandermonde]
  have hsub : Matrix.vandermonde (fun i : Fin 5 => ((σ i).val : ℤ)) =
      (Matrix.vandermonde (fun i : Fin 5 => (i.val : ℤ))).submatrix σ id := by
    ext i j; simp [Matrix.vandermonde]
  have hdet2 : (Matrix.vandermonde (fun i : Fin 5 => (i.val : ℤ))).det = 288 := by
    rw [Matrix.det_vandermonde]; decide
  rw [hdet1, hsub, Matrix.det_permute, hdet2]
  have h288 : (288 : ℤ) ≠ 0 := by decide
  exact Int.mul_ediv_cancel _ h288

private lemma delta5_eq_det :
    delta5 = (Matrix.vandermonde (fun i : Fin 5 => (X i : MvPolynomial (Fin 5) ℤ))).det := by
  rw [Matrix.det_vandermonde]
  unfold delta5
  have hfilter : ∀ i : Fin 5, Finset.univ.filter (fun j : Fin 5 => i < j) = Finset.Ioi i := by
    intro i; ext j; simp
  simp_rw [hfilter]
  have hneg : ∀ i : Fin 5,
      ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin 5) ℤ) - X j) =
      (-1 : MvPolynomial (Fin 5) ℤ) ^ (Finset.Ioi i).card *
        ∏ j ∈ Finset.Ioi i, (X j - X i) := by
    intro i
    calc ∏ j ∈ Finset.Ioi i, ((X i : MvPolynomial (Fin 5) ℤ) - X j)
        = ∏ j ∈ Finset.Ioi i, ((-1 : MvPolynomial (Fin 5) ℤ) * (X j - X i)) := by
          refine Finset.prod_congr rfl fun j _ => ?_; ring
      _ = (-1 : MvPolynomial (Fin 5) ℤ) ^ (Finset.Ioi i).card *
          ∏ j ∈ Finset.Ioi i, (X j - X i) := by
          rw [Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hneg, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hsum : (∑ i : Fin 5, (Finset.Ioi i).card) = 10 := by decide
  rw [hsum]
  norm_num

private lemma prod_monomial_one (s : Finset (Fin 5)) (g : Fin 5 → Fin 5 →₀ ℕ) :
    (∏ i ∈ s, monomial (g i) (1 : ℤ)) = monomial (∑ i ∈ s, g i) (1 : ℤ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, MvPolynomial.monomial_mul, one_mul, Finset.sum_insert ha]

private lemma prod_X_pow_eq_monomial (f : Fin 5 → ℕ) :
    (∏ i : Fin 5, (X i : MvPolynomial (Fin 5) ℤ) ^ f i) =
    monomial (Finsupp.equivFunOnFinite.symm f) (1 : ℤ) := by
  have h1 : ∀ i : Fin 5, (X i : MvPolynomial (Fin 5) ℤ) ^ f i =
      monomial (Finsupp.single i (f i)) (1 : ℤ) := by
    intro i; rw [MvPolynomial.X_pow_eq_monomial]
  simp_rw [h1]
  rw [prod_monomial_one]
  have hsum : (∑ i : Fin 5, Finsupp.single i (f i)) = Finsupp.equivFunOnFinite.symm f := by
    ext j; simp [Finsupp.finsetSum_apply, Finsupp.single_apply]
  rw [hsum]

private lemma coeff_delta5 (e : Fin 5 → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm e) delta5 = deltaCoeff e := by
  rw [delta5_eq_det, ← Matrix.det_transpose, Matrix.det_apply]
  have hterm : ∀ σ : Equiv.Perm (Fin 5),
      ∏ i : Fin 5, (Matrix.vandermonde (fun i : Fin 5 => (X i : MvPolynomial (Fin 5) ℤ))).transpose (σ i) i =
      monomial (Finsupp.equivFunOnFinite.symm (fun i => (σ i).val)) (1 : ℤ) := by
    intro σ
    simpa [Matrix.transpose_apply, Matrix.vandermonde] using prod_X_pow_eq_monomial (fun i => (σ i).val)
  simp_rw [hterm]
  rw [MvPolynomial.coeff_sum]
  simp_rw [Units.smul_def, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, zsmul_eq_mul, mul_ite, mul_one, mul_zero]
  have hinj : ∀ σ : Equiv.Perm (Fin 5),
      (Finsupp.equivFunOnFinite.symm (fun i => (σ i).val) = Finsupp.equivFunOnFinite.symm e) ↔
      (fun i => (σ i).val) = e := fun σ => Equiv.apply_eq_iff_eq _
  simp_rw [hinj]
  by_cases hvalid :
      e 0 < 5 ∧ e 1 < 5 ∧ e 2 < 5 ∧ e 3 < 5 ∧ e 4 < 5 ∧
      e 0 ≠ e 1 ∧ e 0 ≠ e 2 ∧ e 0 ≠ e 3 ∧ e 0 ≠ e 4 ∧
      e 1 ≠ e 2 ∧ e 1 ≠ e 3 ∧ e 1 ≠ e 4 ∧
      e 2 ≠ e 3 ∧ e 2 ≠ e 4 ∧ e 3 ≠ e 4
  · rcases hvalid with ⟨h0, h1, h2, h3, h4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    have hlt : ∀ i : Fin 5, e i < 5 := fun i => by fin_cases i <;> assumption
    let f : Fin 5 → Fin 5 := fun i => ⟨e i, hlt i⟩
    have hfinj : Function.Injective f := by
      intro a b hab
      have hval : e a = e b := congrArg Fin.val hab
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd hval (by assumption) | exact absurd hval.symm (by assumption)
    let σ₀ : Equiv.Perm (Fin 5) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hσ₀ : (fun i => (σ₀ i).val) = e := by ext i; rfl
    rw [Finset.sum_eq_single σ₀]
    · rw [if_pos hσ₀, ← hσ₀, deltaCoeff_perm]; simp
    · intro τ _ hne
      rw [if_neg]
      intro hτ
      apply hne
      ext i
      have : (τ i).val = (σ₀ i).val := by rw [congrFun hτ i, ← congrFun hσ₀ i]
      exact this
    · intro h; exact absurd (Finset.mem_univ σ₀) h
  · have hdc : deltaCoeff e = 0 := by
      unfold deltaCoeff
      by_cases hlt : e 0 < 5 ∧ e 1 < 5 ∧ e 2 < 5 ∧ e 3 < 5 ∧ e 4 < 5
      · rw [if_pos hlt]
        have hdup : ∃ i : Fin 5, ∃ j ∈ Finset.Ioi i, e i = e j := by
          by_contra hno
          push Not at hno
          apply hvalid
          refine ⟨hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1, hlt.2.2.2.2,
            hno 0 1 (by decide), hno 0 2 (by decide), hno 0 3 (by decide), hno 0 4 (by decide),
            hno 1 2 (by decide), hno 1 3 (by decide), hno 1 4 (by decide),
            hno 2 3 (by decide), hno 2 4 (by decide), hno 3 4 (by decide)⟩
        rcases hdup with ⟨i, j, hj, hij⟩
        have hzero : (∏ i : Fin 5, ∏ j ∈ Finset.Ioi i, ((e j : ℤ) - (e i : ℤ))) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          refine Finset.prod_eq_zero hj ?_
          omega
        rw [hzero]; rfl
      · rw [if_neg hlt]
    rw [hdc]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]
    intro heq
    apply hvalid
    subst heq
    refine ⟨(σ 0).2, (σ 1).2, (σ 2).2, (σ 3).2, (σ 4).2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals exact fun h => absurd (σ.injective (Fin.ext h)) (by decide)

private def applyPowerSum (g : (Fin 5 → ℕ) → ℤ) (k : ℕ) (e : Fin 5 → ℕ) : ℤ :=
  ∑ i : Fin 5, if k ≤ e i then g (Function.update e i (e i - k)) else 0

private def applyPowerSums (g : (Fin 5 → ℕ) → ℤ) : List ℕ → (Fin 5 → ℕ) → ℤ
  | [], e => g e
  | k :: ks, e => applyPowerSums (applyPowerSum g k) ks e

private lemma coeff_mul_X_pow_fin5 (f : MvPolynomial (Fin 5) ℤ) (i : Fin 5) (k : ℕ) (e : Fin 5 → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm e) (f * X i ^ k) =
    if k ≤ e i then coeff (Finsupp.equivFunOnFinite.symm (Function.update e i (e i - k))) f else 0 := by
  rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul_monomial']
  have hle : Finsupp.single i k ≤ Finsupp.equivFunOnFinite.symm e ↔ k ≤ e i := by
    constructor
    · intro h
      have := h i
      simpa [Finsupp.single_eq_same] using this
    · intro h j
      by_cases hij : j = i
      · subst hij; simpa [Finsupp.single_eq_same] using h
      · simp [Ne.symm hij]
  by_cases hk : k ≤ e i
  · rw [if_pos (hle.mpr hk), if_pos hk, mul_one]
    congr 1
    ext j
    by_cases hij : j = i
    · subst hij; simp [Finsupp.single_eq_same]
    · simp [Ne.symm hij, Function.update_of_ne hij]
  · rw [if_neg (mt hle.mp hk), if_neg hk]

private lemma coeff_mul_powerSum5 (f : MvPolynomial (Fin 5) ℤ) (k : ℕ) (e : Fin 5 → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm e) (f * powerSum5 k) =
    applyPowerSum (fun e' => coeff (Finsupp.equivFunOnFinite.symm e') f) k e := by
  unfold powerSum5 applyPowerSum
  rw [Finset.mul_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => coeff_mul_X_pow_fin5 f i k e

private lemma coeff_mul_powerSums5 (ks : List ℕ) (f : MvPolynomial (Fin 5) ℤ) (e : Fin 5 → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm e) (f * (ks.map powerSum5).prod) =
    applyPowerSums (fun e' => coeff (Finsupp.equivFunOnFinite.symm e') f) ks e := by
  induction ks generalizing f e with
  | nil => simp [applyPowerSums]
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, ← mul_assoc, applyPowerSums]
    rw [ih (f * powerSum5 k) e]
    congr 1
    ext e'
    exact coeff_mul_powerSum5 f k e'

private lemma chi_eq_applyPowerSums (p q : Nat.Partition 5) :
    chi p q = applyPowerSums deltaCoeff (q.parts.sort (· ≥ ·))
      (fun i : Fin 5 => row p i.val + (4 - i.val)) := by
  unfold chi
  have hq : (q.parts.map powerSum5).prod = ((q.parts.sort (· ≥ ·)).map powerSum5).prod := by
    have hsort : ((q.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = q.parts := q.parts.sort_eq (· ≥ ·)
    generalize q.parts.sort (· ≥ ·) = l at hsort ⊢
    rw [← hsort]
    rfl
  change coeff (Finsupp.equivFunOnFinite.symm (fun i : Fin 5 => row p i.val + (4 - i.val)))
      (delta5 * (q.parts.map powerSum5).prod) = _
  rw [hq, coeff_mul_powerSums5]
  congr 1
  ext e'
  exact coeff_delta5 e'

private def rowL (l : List ℕ) (i : ℕ) : ℕ := l[i]?.getD 0
private def colL (l : List ℕ) (j : ℕ) : ℕ := (l.filter (fun r => decide (j < r))).length
private def hookCountL (l : List ℕ) (t : ℕ) : ℕ :=
  ∑ i ∈ Finset.range 5, ((Finset.range (rowL l i)).filter fun j =>
    t ∣ (rowL l i - (j + 1)) + (colL l j - (i + 1)) + 1).card

private def detectedL (lp lq : List ℕ) : Bool :=
  ([1, 2, 3, 4, 5] : List ℕ).any (fun t =>
    decide (t * hookCountL lp t < (lq.filter (fun k => decide (t ∣ k))).sum)) ||
  (([0, 1, 2, 3, 4] : List ℕ).all (fun i => decide (rowL lp i = colL lp i)) &&
    decide (Odd (5 - lq.length)))

private def allParts5 : List (List ℕ) :=
  [[5], [4, 1], [3, 2], [3, 1, 1], [2, 2, 1], [2, 1, 1, 1], [1, 1, 1, 1, 1]]

private lemma all_detected_zero :
    allParts5.all (fun lp =>
      allParts5.all (fun lq =>
        !detectedL lp lq ||
        decide (applyPowerSums deltaCoeff lq (fun i : Fin 5 => rowL lp i.val + (4 - i.val)) = 0))) = true := by
  decide

private lemma sorted_parts_mem_allParts5 (p : Nat.Partition 5) :
    p.parts.sort (· ≥ ·) ∈ allParts5 := by
  set l := p.parts.sort (· ≥ ·)
  have hsum : l.sum = 5 := by
    have := p.parts_sum
    have hsort : ((l : List ℕ) : Multiset ℕ) = p.parts := p.parts.sort_eq (· ≥ ·)
    rwa [← hsort, Multiset.sum_coe] at this
  have hpos : ∀ x ∈ l, 0 < x := by
    intro x hx
    have : x ∈ p.parts := (Multiset.mem_sort (· ≥ ·)).mp hx
    exact p.parts_pos this
  have hsort : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  unfold allParts5
  match l, hsum, hpos, hsort with
  | [], hsum, _, _ => simp at hsum
  | [a], hsum, _, _ =>
    simp at hsum; subst hsum; simp
  | [a, b], hsum, hpos, hsort =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hab : b ≤ a := by simpa using hsort
    have : (a = 4 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | [a, b, c], hsum, hpos, hsort =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hc := hpos c (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsort
    have : (a = 3 ∧ b = 1 ∧ c = 1) ∨ (a = 2 ∧ b = 2 ∧ c = 1) := by omega
    rcases this with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp
  | [a, b, c, d], hsum, hpos, hsort =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hc := hpos c (by simp)
    have hd := hpos d (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsort
    have : a = 2 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl⟩; simp
  | [a, b, c, d, e], hsum, hpos, _ =>
    simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hc := hpos c (by simp)
    have hd := hpos d (by simp)
    have he := hpos e (by simp)
    have : a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 ∧ e = 1 := by omega
    rcases this with ⟨rfl, rfl, rfl, rfl, rfl⟩; simp
  | a :: b :: c :: d :: e :: f :: rest, hsum, hpos, _ =>
    simp only [List.sum_cons] at hsum
    have ha := hpos a (by simp)
    have hb := hpos b (by simp)
    have hc := hpos c (by simp)
    have hd := hpos d (by simp)
    have he := hpos e (by simp)
    have hf := hpos f (by simp)
    omega

private lemma row_eq_rowL (p : Nat.Partition 5) (i : ℕ) :
    row p i = rowL (p.parts.sort (· ≥ ·)) i := rfl

private lemma col_eq_colL (p : Nat.Partition 5) (j : ℕ) :
    col p j = colL (p.parts.sort (· ≥ ·)) j := by
  unfold col colL
  have hsort : ((p.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = p.parts := p.parts.sort_eq (· ≥ ·)
  generalize p.parts.sort (· ≥ ·) = l at hsort ⊢
  rw [← hsort, Multiset.filter_coe, Multiset.coe_card]

private lemma hookCount_eq_hookCountL (p : Nat.Partition 5) (t : ℕ) :
    hookCount p t = hookCountL (p.parts.sort (· ≥ ·)) t := by
  unfold hookCount hookCountL
  simp_rw [row_eq_rowL, col_eq_colL]

private lemma detected_imp_detectedL (p q : Nat.Partition 5) (h : detected p q) :
    detectedL (p.parts.sort (· ≥ ·)) (q.parts.sort (· ≥ ·)) = true := by
  unfold detectedL
  rcases h with ⟨t, htpos, hlt⟩ | ⟨hsym, hodd⟩
  · rw [Bool.or_eq_true]
    left
    have htle : t ≤ 5 := by
      by_contra hgt
      push Not at hgt
      have hfilt : q.parts.filter (fun k => t ∣ k) = 0 := by
        rw [Multiset.filter_eq_nil]
        intro k hk hdiv
        have hkpos : 0 < k := q.parts_pos hk
        have hkle : k ≤ 5 := by
          have := Multiset.le_sum_of_mem hk
          have := q.parts_sum
          omega
        have := Nat.le_of_dvd hkpos hdiv
        omega
      rw [hfilt, Multiset.sum_zero] at hlt
      exact Nat.not_lt_zero _ hlt
    rw [List.any_eq_true]
    refine ⟨t, by simp; omega, ?_⟩
    rw [decide_eq_true_eq, ← hookCount_eq_hookCountL]
    have hqsum : ((q.parts.sort (· ≥ ·)).filter (fun k => decide (t ∣ k))).sum =
        (q.parts.filter (fun k => t ∣ k)).sum := by
      have hsort : ((q.parts.sort (· ≥ ·) : List ℕ) : Multiset ℕ) = q.parts := q.parts.sort_eq (· ≥ ·)
      generalize q.parts.sort (· ≥ ·) = l at hsort ⊢
      rw [← hsort, Multiset.filter_coe, Multiset.sum_coe]
    rwa [hqsum]
  · rw [Bool.or_eq_true]
    right
    rw [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨?_, ?_⟩
    · intro i hi
      have hilt : i < 5 := by simp at hi; omega
      rw [decide_eq_true_eq, ← row_eq_rowL, ← col_eq_colL]
      exact hsym ⟨i, hilt⟩
    · have hlen : (q.parts.sort (· ≥ ·)).length = q.parts.card := Multiset.length_sort _
      rwa [hlen]

end OMA.P_mo_511288_R1_H1

theorem OMA.solution : OMA.R_mo_511288_R1.H1 := by
  intro p q hd
  rw [OMA.P_mo_511288_R1_H1.chi_eq_applyPowerSums]
  have hp := OMA.P_mo_511288_R1_H1.sorted_parts_mem_allParts5 p
  have hq := OMA.P_mo_511288_R1_H1.sorted_parts_mem_allParts5 q
  have hdet := OMA.P_mo_511288_R1_H1.detected_imp_detectedL p q hd
  have hall := OMA.P_mo_511288_R1_H1.all_detected_zero
  rw [List.all_eq_true] at hall
  have hallp := hall _ hp
  rw [List.all_eq_true] at hallp
  have hallpq := hallp _ hq
  rw [hdet] at hallpq
  simpa [OMA.P_mo_511288_R1_H1.row_eq_rowL] using hallpq
